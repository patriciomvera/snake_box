import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3694bf42fcccfa33e5a1f680c28d0a582920a39a1e68099dd0858ad80878218086c1df31041dd30ec1dc30e01db0534ace05401152cd073f1cb07321cc489c67c99db266827c09d48ae07ec20007501d21e601d01d00133158013504285eb04200fd071824906f81bc06ec17e03d40f2 else 0x6919a3b68902a242982a70a982a508a4256095425442381e7079912b44981e3448d122057018c062d088062908541fd07d047811d42e011a42b90ad6961a4368e1a2268199f867849d82764dc927909da37d0fc137d8f993efc9a636b09b336bc9a53d849b036acf62306cbf83408bf1) else (if page < 3 then 0x67f59e547acddd36fcdbe3454d1b4600d1a45fcd1945f93123018c0d4458c05302d11544512ed6a41a8b6995a3c6895a0a67f19e447a8a0027f89fc27e89c126e09c326e48c023188bf45e48c522f9177497d1761d4875a1d4510e1d60750443475748d110c4421172441110345bd16e else 0x413d05341290504b190544b25368415d2ca4da53b36af5abc6ae9ab06a51a8f69a5a5f692da0e67a127e3eb0fab3f2dab96abda9369a1a0d49a0f8f3e30f8b3e24f6d4990f683db126349993176ae1aae69fda676924ed43b44ecd4e4123b48f52f36ab5a916a31a7e6999a4868f5a0b)) else (if page < 6 then (if page < 5 then 0x364cd9736517795f20ced336ccdd5e997b054a97ab54a17a85e9cbe12f64bde2f74b262ca0b2952ad4a95dc14a75ca4a025b8d6fe5b816fc261498c26296c85b9088c22088805b296cb54855205b1951e5b0d51d1c1c5e2527d492559150f54301a4057415e539148b411d0484139049 else 0x622588754c9531632d8c754b98c563118b243dd4f3621588362094f161f587c52c94b162894ae626189740c904040cd06941b506541c506b41c906841b17f83ed4fba3ee57055c2d7e35c0d70e5f9170460e970a5f8983b3cfcf483d097f93784de35e597c75e3d78e5f717925f1178d) else (if page < 7 then 0x65b131f4c7131d5f3d7d6639d7ce5f557d463959654c2d2f94bd979f5e798c15e758c062fd2e84b012bf4af52bc4aed730646d8ef64bd8f164d92695bcd6ec63816f25bc592d637925949192435ae16b762e98b964618b862d18da62c58b063591b446a91af46b989f55d188c55c988a else 0xb9425d064c120505d86f61c1873651587161d194661d997461c9875651d94965d58786529976661140d502940950214074fc13eb4fa93e964e13bc610d93260f984264c584464d196a4ec53ae4eb53aa4eb13ab64a538c4e2d91e647592065713634d8135b4d7935d5f9d7ee5fad7ed))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xe8c3a20eb83a10e7c3980e543940e4c3900e2c3780da43580ea83450cc831d0c143a9000504561e907c508d4114fcd3bf4ed93924e2536f4ce132a4c613084bd12cb4a3927a499d25648f9205460513544610c13f38fa43ba0e093714d1c3134c0e2d20a2f27188c71eb875c18245b0 else 0x597d525548951a544150752b54a25281495522948d4e1cc4c44d13154c4cb442d1d0c042fcb4542f92ee4bbd1311eb126044bc60842f460748e123548d88b934308b23e748b7342cf5b1d2cbfe1d0c74916bcb033e885ab3b94edb2bf4af616801e107541ca07201bd04040f16c503a7) else (if page < 11 then 0x2f7d03058093e307f8ed04f513e527f4dda3b3c9d75098c1161a531b279910266017ba63457b96341966659178362a595a629d74165616d664c18cd64b1690647169164658a4582191a5ba57cc5b9984b5ba17cb60e56e75f258385e698295ac97995d9d666614176360bd669602975a else 0x6bfdafe6be9af96bc5af06badaea00d855e510cf8627d4dcb3b2cf8d2294dae560413e4e8d6ee52fd8d35d0160a5825841561027b5d096073348bfc5efc48e082073e279d58261489de276c9d627dc1cd4fb49ed341d36115a92b8368ccde62bd73b4ae573d50ed4ff4f9d4274ea4ddc)) else (if page < 14 then (if page < 13 then 0x4744bdc4ce4c440a7d24115ad3f815d47483b158365cd476551e8db301381535cfd7f35e50d961c849f330a8c2030a0c2b2c6cb222c941a71e3078d17741ac06cc0e834b8e8f3a38cf03d34a4a29252094b412d749752190b9930f010d3714dc90446190fed46cce906c55b0d6c0db02 else 0x5e802e76c20195510542b088144747089d2086474c5a5872f55e9834560d585560003222e0d055f15541278cdc85c7c9ea3744162277d2b51c6026d33d95462b597f11d102210a84cf24e5c1fd371cf5836f056d3748f8a4b3d1d030492d233a829e53115404bfc74516d4d00013d037) else (if page < 15 then 0x501438f0e70c002b703a50e794332c5184550c83ad0e6c38c0c543a05cdd4350eb120a027038a0e5c3a80d052390e6439a490120b0c580504e9c0600e58288205427265dc3060eacc03260ccd660c4d11368173e580c13d55107eb6c24dcf1d3828f22905e45c0520750e81465db4778 else 0x1b180e343910a751c40e7438e0e91359556404945e03a6))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0xc201ac023809d00520144026802d00ca008c04380710112014c01780c1018e000c02180ab0076007404080db012202c405a809b01320284069808d00ea015c0038001000a01bc02f80370092011402d801b00ee027c05380310192009c054806d0066025c01a80d500fa0164057801500120064009800b else 0x33805d007a01a40158055001a0314065804b007206fc03c804f00c60084039808f002e0374106808b019a033c00f8025)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x168007016804d004c01f0124034006800c00f80560164037012c03f00640580054006007805400c803a0130039014001700f401600b405a016805700ac04f0060009002c01000c4038015403b003804000d804a010402a0050002011c004000405a01680530000003007401b00b801c else 0x16805a016805a016805a016805a016805a016805a016805a016805a016804600a005a0168008008405a0108043014400f00bc0520168030016805a016805a01680250168026001405a00b000d004405a0168022004803c0090023002805a01680270120020011003300d405a0168029) else (if page < 3 then 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a else 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a013805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a)) else (if page < 6 then (if page < 5 then 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a0168045016805a016805a016805a else 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a) else (if page < 7 then 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a else 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a else 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a) else (if page < 11 then 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a else 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a)) else (if page < 14 then (if page < 13 then 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a else 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a) else (if page < 15 then 0x16805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a016805a else 0x16805a016805a016805a016805a016805a016805a016805a))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0xe204101880bf880c405e0298203101780a7880c405e02d8203101780b65e12997847e5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5c0ae03700f805e02a013003a5a12996847e5a1199602b007803001680a804800c9602b00d803c01800b40540249602b00d803c01800b405400c9602b00d803c01680a804800c9602b00d803c01800b404800cd602f015802f580ec05e02bd602d015802f580ec05a02bec05a02b005eb01780b4057780b405600b9402a007003001480980480089402a00d003801800a404c0249402a00d003801800a4048008ce02f013801f380bc052027c204101080660808403a019c202100f80660808403e019c202100f80763e11d8f8466080fc04201f8f02780bc03e010007c03400e8f02780bc03e010007c02c00ec205d01080763809c02e008003a01a00a00323809c02e00f004001d00a0032d807c03600bb601d00d802ed807c03a01bf807403600bc205901080663009801c008003201600a00223009802c00e004001900b00523009802c00e004001900a0022b806402e007ae01f00c805fe01900b801ef00f803c00f7807c01e00b9a02d00e8036680b401a00b9a01d006802ed00e803401724052019004c9014802400f48064012007,0xed00ea20e740e460e180dea0dd40dbe0d5a0cf60c920c2e0c180c020bec0b880b240ac00a5c09f809ca099c096e0940091308e508b8085407f0078c075e0730070206d406a60678064a0634061e05f0058c052804fa04960432040403d603a8037c034e02ea0286022201f401c6019a016d0140011200e400b60089005b002d0000) else (0x53c25f4f096d3c2534e03701780a004f025011801d4e06701b80bc050027812808d4e06701b80bc050027812801d4e06701b80bc050027811801d4e06701b80bc04f025011801d4c06601b00b80500268128019b409a045006dd026811401b4409a045006ed028813408bac09e04b005db027812c017ac0b604f025eb02d81340973c09a04b005eb02781340976c09e04d025d2019006802c014009204600469024811401364092045004e902c812408b44092045004e9028812408ba4092047022d1024811c08b9c09e047003d7027811c00f9c0ae04f023cf024811c00f9c09e049023d7027812408f4109dd0425f41096d042534108fd0423b4108cd0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f007003001060810407a031c1040810407f8204101f80c70408203f01ec081fc08203ffe03f017807ff80fc07602ffe04101f807ff810407e02f8203f017807ff810407e03b8203f01d807e080fc07602ffe07b01f80ee740ba03d00f807803b01900ab88104062029e204101880b6080c405a029,0xd530d3d0d270d110cad0c490be50b810b1d0ab90a8b0a5d0a2f0a0109d309a509770949091b08ed08bf085b082d07ff07d107a307750747071906eb06bd068f06610633060505ef05d905c305ad05970581056b050704a3043f03db03770348031902ea02bb028c025e0230020201d401a60178014a011c00ee008a005c002e0000)) else (if page < 3 then (0x2e211db88466e00f004001c40dc06c0340142e00f004001c40dc06c02800c3f81bc0ce02fe206f03380bfe81b409a02dfa07103680b7e81c40da04dfa06d03580b7e81b40d604de206d03580b7881b40d604dfa07103681af881a4092029f207103480a7c81c40d2049d206702480a7c81a40ce029f20690338127881a40ce049f2071034819ec214fb08536c2141b084b6c2129b0847ec211db08466c00e004001840bc05c02c0142c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083f817c0ae01fbe057027807ff817c0b601fbe05b027807fe817409a01dfa06102e80770817409a01dfa06102e8137e81740b601dba05b0268077e81740b604dfa06102e816f081740b604df20590248067c81840b2019c20590248067c81840b2049f205902b8066c815c092019f205902b8127081640ae019f206102c815f081640ae049e20610288127881840a204de205102781270814409e049e205102781370814409e04d,0xc0a0bf40bde0b7a0b160ae80aba0a8c0a5e0a300a0209d409a60978094a091c08ee08c0089208640836080807da07c407ae07980782076c07560740072a06c6066205fe059a0536050804da04ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x4081f40e20418103e81e40830207f0308106040fe071020c081fc0e20618103f81e40830207f03c8186040fe079038c081fc0fa0418103f81f40c30207f03e81c6040fe07d03cdfc2fb7f0bcdfc2e37f0b0dfc29f7f0a6dfc2837f09ddfc25f7f08fdfc2337e07f02000fe07a03b01b80bd7e07f02000fe07a037017807d7e07f02000fe076037017807dfc0f607701fdf42e37d0b0df429f7d0a0df423f7c07e02000fa07a03a01b00b97c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e02000fa0740360170079fc0f606b01dff03d81ac0b7f40f605b01dfd03d81ac077f40f606b02dff03e81ec0b7fc0fa07b035de42e3790b0de4293790a0de425f7807c02000f207603a01a00717807c02000f207603a01600717807c02000f207403401600710207f03c81dff81dc0ce057fe07903b815ff81e40ee067b88586e214fb88536e2149b88506e212fb884b6e211f,0xb270af80ac90a9a0a6b0a3c0a0d09de09af09800951092208f308dd08c708b1089b0885086f08590843082d08170801079d073906d506a70691067b0665064f063905d50571050d04a90445041703e903bb038d035f0331030302ed02d702c102ab0295023101cd0169013a010c00de00b0009a0084006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0xee05802bc1540a604700bbb817c0b005782a811c02eee05f02bc1540a604700bafc1620af053f883b41620adec05e02c015a0aa05200b3b01600ad055029011802cec05e02c015a0a404600b2c415e0ad055f582ec15e0abbb05782ac117d60bb05682aeec15a0ab045f582bc15a0abbb05782b4157d00b805802a414c0a40147402c01520a60520220051d00b805802a414c0880147402e01600a905202200516c0ae054029c1440860137302d81500a7051021804dcc0b6057029c1440860137382bc14e087e7054829c10fce0af054829ebc1520a7043c041c20c1050e0028413c09c04c0240041c20c10508277841820a104ff0828413e09dc105f828413fbc0a004f826812c08e00f6f02f814009f04d023803dbc0be050027c12c08e00f5f828413e09be106e828413bb80bc050027413409400e6e02f014009d04d0230039b80bc050027412808c00e5f82ec13e09bdb05d827c137b609f04d822eec13e09b045ed82ec13a09bbb04e826c117b609f04e826e7c13a09b045dc028013209604a0220031ac0b604c025c12408600b6b827c12e087af04f823c10f9a0ad04e82373415a08d045d6827411a08bca055026811c08c045802aa01300900448218108008c804c0240112086042002324152099044e482a4112087810388184083020790308106040f2071020c081f40c2041,0xf900f3a0ee40e8e0e5f0e300dda0d840d2e0cff0cd00ca10c720c430c140be50b8f0b390ae30a8d0a3709e1098b095c092d08fe08cf089f0849081a07eb07bc078d073706e1068b065c062d05d70581052b04fc04cd049e046f0440041103e203b3035d030702d802a9027a024b021c01c60170011a00eb00bc008d005e002f0000) else (0xdd068833418bba0cd0658317ac19e0cb045ed833c19608beb06d833c197d60db066832f3c19a0cb045f5833c19a0cbdb0678334197c20d90688327a01b00d00648318110048d90648314113d20d90648317a41a20c9062ec83441920c5c90638314113b20c90638317441920c7062f3833c18e087d7067831c10fce0d7067831f3c1920c7043f3833c1920c7d7067832418f820be05e02e01600a00204001820be05e02e01600408003041780b805802800810106082840830106082c4083820b10508106020c105e81070417a0b1020c041820bf020e082fc142041c105f82c40830106082fc163800bf05d02d815c09e01f7f030017e0ba05b02b807dfc0c005f82e816c09e01f7f82fc15e09fff05f82ec13ffe0bf05d82befc1760af04fff830417e09fff06082fc15f820bf057827ffc1820bf05de082fc17609fc105f82ec15ffe0fb05f82eef81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82a813403a8083c41820b1c005882b81580a804800c3c01800b105602a0120030f106082c4153e20c105882b7c41620ad054e082c415a0a9f106082c415fe20b105782a7c41620af056d882bc15a0a9,0xd9c0d6d0d3e0d0f0ce00cb10c820c530c240bf50bc60b700b410b120ae30ab40a850a560a2709f809c9099a096b093c090d08b70860080907d907a9077a074a071b06eb06bc068d065d060705b1055b052c04fd04ce049f04700441041203e303b403850356030002aa0254022401ce01780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x8083f41e20edfc07803b41d40e405601b3c01da0ea072033015806cfc07683a81c80cc05601b3c41da0cd056fe83c41da0adfd07883b419bda0eb06682b7f41da0eb056f883b41d60adf107683ac19bfa0f107683afe81dc0ec075832815406af807803a41cc0e405401a3e01d20e60720320150068f90748324153e20e906482a7e41e20e9064f4839c1920a9f9074839c193e20e90738327d81dc0e8073831814c0668003841bc0dc06c03400c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1010708364143fe0e106f835f841be0d7067ff83841be0dbe106f836c19f0107e83841bbc00dd06d035019809c02e7e83841ba09de106e833413bfa0e106e8337f41ba0db04ef083741b609dfd07083741b7c20dd06d8337e81bc0dc06d832813405af807003641ac0d404c0163e01b20d606a0320130058f906c8324133c20d90648267e41c20d9064fc83641ae0c9f907083641afc20d906b8327c41c20d1064f883841a20cdf1068833c193c20d10678327841a20cf066f703781a00cf065031809dbc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777833c1960c7ed066831411bda0dd06683174419a0c5046f6834419a0c5,0xed40ea40e4e0df80da20d730d440d150ce60cb70c880c590c2a0bd40b7e0b280af90aca0a9b0a6c0a3d0a0e09b80961090a08b3085c080507d507a607770748071906e9069306640635060605d705a80579054a04f4049e0448041903ea03bb038c035d032e02ff02d002a10272024301ed0197014100eb00bc008d005e002f0000) else (0x8f007c68036240130e0078083f81f80f807803001010107883841830107c83841830107c83c41830107c83c41c30107e83841830107e83c41830107e83c41c30107e83e41830107e83e41e30107f83841830107f83c41830107f83c41c30107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee06f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f4001fa0fa07a03b01b807c8003f41f40f406e02f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e83ec1da0ddfe07e03ec1e40ea06d01ebfc1f60eb05dff83ec1d60dbfd07d836c177fa0fb07582eff41f60eb06dff83f41f60bbff07e83ec1b7fe0fd07d83ae000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20f707a8367f81f00f7079035816c076fe07b83c81cc0d605b01dbfc1ee0e706bfc83dc1ce0d7ff07c83dc1affe0f907b839e000f107703b01d00d00384001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ee0740340160070ef075833c15ffe0ef07582bfc41de0e7057f883bc1d60af,0xf240f0f0efa0ee50ed00e790e490e190de90db90d890d590d290cf90cc90c990c690c390c090bd90ba90b790b490b190ac20a6b0a1409bd0967091008b90862080b07dc07860757072806f906ca069b066c063d060e05b70560050904b3045c040503d60380032a02fb02cc029d026e021701c0016a011300bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1f80b604801f006c010f805b02400f00360087982d81200360085b02400e60360087802d812007001b00438016c09003000d80219c0b6048013806c010cc05b02400980360086402d812004801b00430016c09002000d8021740b604800e806c010b6057024006c02e0085b02b01200360160042d815009001b00a00216c0a304800d80216c09001b008c0216c09e04800d803c010b604e024006c01c0085b026012003600c0042d812609001b0042d812003600980433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f081877c0bfba05ddb02dec81675c0afa2051cd026e5812f240938e047bf01fde80f6e407362031af017d680b6ac05752029a7013d080867c03f3a01d9b00dcc80665c02f2a015,0x96d092408db089f0863081a07d10788073f06f606ad0664061b05d20589054d051104c8047f043603fa03be0375035f03490333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x9d04c82572c13608bab04d822f2c11e08bcb046822e3c11a08bc7053821f1c12e087a704b821e9c11e087a7044821e2c10ff40f2075f606b015fb035812fd81bc0d7ec0da06bce047013f7033809fb819c08fbc0ce047d2067013e9033811fb81a40cfac0cfec0b604bbe05b00dfb02e816ee816c097dc0ae017ee057023df02b805fb817c0afdc0b2057b6057fa03d00efd01e80b7d0168077e810407b0407a01d8203d016c101e80efc80e4033e4072029e40520198203900cf500af5012f501efa015ea039f407398096d0148097a01900acb015802eb00d802e5803c0175803c017580340171c01e007b802400fd00e5bfc0b604801f806c010,0x7dc07ba0798077607540732071006ee06cc06aa0688066606510630060f05ee05cd05ac058b056a05490528050704e604c504b10490046f044e042d040c03eb03ca03a90388037403530332031202f102d002af028e026d024c022c020b01f701e301cf01bc01a801950182016201430122010200e100c100a10080006100490000)) else (if page < 11 then (0xf106482e015a0a904400a2000e106082f81780b804f8103c81be0d4067827c1250007e83e81e80ec05d81f2000c205c02c014007802000e80500197803c81d80e807102c00e2000fd07a037019a0bc05681f2000fd07a03c41b80cd05e01f2c008003081780b00500105c010007103601a00a0030bc02000f20760340160071fc08003f81e80dc05e02080f807803801800828812408a04302125e0fc05602000fa07a03600f006002d0157083781b80d80680307f01e00ea07202f01600ad05502900d9f00e004001e40e806803081780b005001c00838a04d024fe83e41ebde0eb055f783ac197da0eb055f683ac197f60ed075f783b41d7ce0c7053fb839c18fee0ef073f4839c18fe40ea0730390145d60e7db065826fec1be0dbdd06d832f7c1ba0dbd7063825fdc1be0d7d906b825fdc1b20d7d906b831fc81b40d606a024b6c1affa0bd04efe82f415b7a0ad04efe830417b820bd04ee082f415bfa0bd05dde82ec13b7a0bb056e082f4177f20b9054fc8304173820b904ce082e4153ea0a5a504afa82f6f414bea0b9b904afa82ceb41520a5,0xcb40c5e0bfa0bb10b5a0add0a860a2209be0967091008b9082207e6075b0712069505fe05db05b90597057505530531050f04ed04cb04a9048704650429041403f203d003ae038c036a03480326030402e202a60291026f024d022b020901e701c501a30181015f013d011b00f900d700b500a0008b00760061004c003700220000) else (0x1a28cc3a20cbf980c73978c6f7e8ba77e0ba36a0b03698aff55010c08400300123009802480e004001900b00537819e0be05d828814009f04d8264109f80f004001f40f407403881b80d806802800f2c00e004001fc0e206102c013c041f80f004001f40e8071037018409a03c0185e01f008003c81d00be05701c5f00fe07d03d01e40b803cb00380100071030817809a02000edf80fe07d03d01c40bc03e017f702ec1600af053023a3009802c010407001d00c8022000f907883a01b00d005c02c01440788003841bc0db06c034013b700b005482981480888003f01c20de06d03601a80d00667f83c81de0e4067828be41e40e106d0364125fa0f207083741ac0928003f41f40f906e02efb81820bb05782b415408e8003081780b005001f008003e01a0077f83c81e20ef072028bfc1e40df06a033c125d80cc05e02c015a0a404e024010802cbc01f40f20740308124070029fc076839c1980acbf03f810007f03e81e40e406e03301900bc05401f00880251c030813408202000e80640196007002000c205e0278124040019f804001e40ec07403081780b005001c0083b817c0b0057829811d0007f83d81ce0e106782fa800c0040010407c0300106002000c205e02e014008203e01c00c004140060020008203c01c00bc0416007002000c205c02b81400411c04e017007802000e8050017fa0fa07c837018207cfc07002000fa07a03a01840b805802800f00417c07e02000fa074030813407802d8003f41e20ee074033c19a0708c02600d204902280e004001900a4001da0e106c033418a0a00305c0100071036018409e030017f6030415a0a904600b38a0cd064f903bc1d20e4055828a000e106d834019e0cd0500183c81de0e406782bc1459e0af051024811e084ea05d02b01560a20454001fe0fd07a03841b60bc03e5d828813e09b0430212000f907b03d01920b803c5c010007103701a00a0030,0x15ed15d515bd15a5158d1575155d1545152d14ee148a140d13761305127b121711c0114f10eb10a2103e0fc00f690f200eaf0e660e1d0dd40d8a0d340cb70c6e0c250ba80b440b080a4909e5097408ea08a1084a07f30769070506a1063d05f4055d04ec0488041703b3034f030602e3029a023601ed01a4015b00f700ae00570000))) else (if page < 14 then (if page < 13 then (0x3ab1c0c1c807f037819009fce0b805802a414808801474108083c818207e03901c2000fe07103701ac0bc05001f00c00575c08003f81b80d206702f00f806002f0075e01f008003c81d80d00589804001e40e8051024811404001900a7f83e41e40ee07203781a80c105f028812407e9c04001f40e805b01d808003a014bc03e010007d03c81c409203800cfd03d01e40ec07103601600780388003fc1fa0f406682f0177e40e607203341780bb05802b41480a28f02780fe04f01f00bc04001f00d6682b4144092046821bab1c0c1c806f032013c05f55010804f00f803c0092805401a00600290130023c81e20ef072033c145f20f107703b01a00b0f1076039c1a00cf05802a7b817c0af05502a411c02e8e02700b80410100074034019b0038010007f030816009e0490105f41d407a03701b00d604a0154b41d407a03701b00d604a0155c41d407a03701b00d604a0155fc1d407a03701b00d604a0154bc1cc07603701a00ce0460135c41cc07603701a00ce0460135fc1cc07603701a00ce0460136d02280f405e02e016c09402a00d003801800bbe83680f405e02e016c09401abf83680f405e02e016c09401ab883580ec05e02c015c08c01696822809402a00d003801800bb8822809402a00d003801800ba7821808c02600b0038010007c705f905b02b806c02ec705fb05b00db1b17e416c036bf45d105600b33018dc17403aba45a9051008ae8169c144022db86b106b03500ac054e5c70307303900cc064e587030720193821b6c1b405adb46b106a0152c015541240900090043ab1cb41d406aaa808a0420028009da8e820f203975707901cb8a0ce02071419c0c0e28138081c5060013b88036eac72fe086ddd6468bd60689,0x13ce1375131f12c6124911bf116810eb10540fe40f730f040ead0e300dbf0d760d1d0cd10c7a0c310be80b920b3c0ad80a670a03099f093b08d70873080f07ab071406b0064c05e80584052004bc0470043e040c03da03a80376034402f802ac027a0248021601ca019801590127010200df00bc0099007600600048003000180000) else (0x4001e20ee07603401535f8120012008702358ca0150067027812008e04501800a40480220090040015e40e406f034019e0ca06302bc1440920427703a01ce0d7068033c1980c6057828812408a0424b015806c01800b405400cf107203501a20cf0628213821ac41a806102f815009fc10d620fc07003500fa079030815009e04d01e00b40412c05601b008203c01780b404800ce006002000c205e02e014008203e01e0066000f807083701a80d006402801313007d03c818409204500e8067e81e40ee07383781b80d4068033c19409a049023bf81f80fb07903a8175da0eb05802bc14c08eee05f02c015e0aa0477702f815e0aa053023aaa002800c0049c03d00ef8030010007103701b00a004101f00f007002df107603a01a00cf05782b7701780a004e82681194006001c408203e01e00e0041e00c004001c40dc06c028010407c03c01c00c3c41c20de06e03601410007f03e81c40c205e02680ec0417004001fc0e206c0278134061b00c806082a013a09904802100114107802000e206e03081780a004d02280c00410007083781a00c906082640c1920c506082e013a09904b00623e0fe06702000fe07203701900bc054028013c09a03e011004801d7004001c409e04d01800bc05b780b005682a814808c9602b009a04501e00c005a02a0127883b01d00e10680304161e007d03c81c40a004902080b40334105601f40c204d02080c005a00cb0833810007f037019c0bc05002780f801de00cf04001fc0fa07102780ec06002f016f6b08083040f80788e02700b803c00f807402800ca0030010004101f00ec070030be02000fa07903601ac07803beac70303881bc0c802f8e027009a03c0100074034014b802000e206e03401340617c04001f40e806c02e00f3ab1c0c0d406603275638181c40de064027dfc10007d03d01b007803001680abab1c0c1c807f03881bc0c9d80cd06082b415209d0165702000fe07103381780a003e01800bc01d920a90510248114089c104e826813208ceac70307201e40e206a034c001f40f2071037014009203000cc601f20f607402e013007803a80e004001900b75638185c01c808003881b80a004901800b6aa021009e02f0078013c41820be05e02e0140040,0x198b1941190f18f7184517bb171716c0166a1611155d14ec146213f1138e12ea12a11258120f11c61194117310dc1086103d0fd90f420ef90e890e250db50d1d0cb90c560b7d0b190ad00a5f0a0909990928089d081307d40770070c06a8065c05f805a1054a050b04bf044e03f5039f031502cc0290023701c7012f00a200560000)) else (if page < 15 then (0xff07e83b81bc0c105d81fad815e09002000d8021dc0d006482d816009004081fc0e003600875638183f810007f03d01c40dc06c032017809e04d01f00a7ab1cb41d407f03701b009e04d02280ec06002d0124001ec0ee06782f816c09003f00d8021dc0ea074033c1980b605802b012007001b0043c81dc0e405f02bc1520a7051024811c084f807302000f207603701a00ce058023009a000fd07d03d019a0c505e79035019e0c105f028813e09d0490238109ca0b604800d80216c09003280d8021f20ee07503a01c80db066031816c09f04801c00800360087083641ac0c906082d812008003f81b80d806b02f012807c0360150064021b20c905b024010207f03880d8021d58e5a0f607903b81d40e8072031814c0a2f207883901bc0d4067832818c0c50510238109aa0b604800d8021c10d620d702d0152d81200360080017fc1b60c105b02a813e09001d00d80216c09002a80d80216c09004280d8021820bc05b027012008003081780b805b02c80d8042010bc03e010007f03c81a00c2057b003241820bc05b024010007f03c81c40da06101b0042c20fd07c03241820b604802000fe079038818406c010eac7030bc03e01c808003f81e40e206a0320163821ac41a807f030817c0a9d04e0610107e03c81820b604801c00c806102f014009a03600c8042aa03e41b20cc06482d812006c02f014009403801b00740320100027c83a01ce0d706482cc0f155019806c03081780b0050026812807001d00c80138a0f005b02400a204f01b00430015c080037010407c030017809804000eba457f05b028813803600e5702780dc05e01f00c005e026010007c02c00ee0a0f2c105b028413e03600c00438a0cc06402d812003600872e38183ac0e206902280a7c81a80cf05f028013e09a049023803d780af05682a411808b0167f83b81ce0de06b82f8175d58e06071036819808a02deac7030b802000e206c028011406002fff07903bc1c80af0517903841be0d404f824b821ac41c00d404c02000c2058028013c08202000e8064011ea0dc0500274119fa0cd06082f015a09d03e010405801ce086b3eac7030e285c010007d038814009e04d01870435885801a808003081500a004f0268104033800ae04001b808203e01e00e006002f013003b821ac42c00d404001840a804f026808003b7c0b6050027c134098047022c02de20cf05f02bc1540a604ff0435883500b405602a67828813e0920478212920a803401600600290100064011ec0f1077039c19e0c90534e817407a01f00ec05401a,0x1d081cb21c691bdf1b1e1a7719f9196218d8184e17f7176d173116f51637154514d5144813b11375133612fa127d12411205115410f0103e0f8c0ef20e990dbe0ce30c8d0be60b820af80a9f0a0809f0099a094308ea086d081707c1076806e8069f06560595055904dc04c40437039d03060279020901b30167011e00ad00570000) else (0x1c101e40f107482d81500a204801ac0d004902000f806c03001680a404802200840019a0b604801c40800360084001da0cd05b024008003600875638182b810007f03881b80d806402f014008a03e01800bc01dc10d620d403f817c0a804f8003b81da0cd06082d815209003800d80216c09003f010006c0108003b419e0cc05f02d815809003f00d80210007883b81a00cd06082b40e1dc0de067833418a0b805802b41520a20490237ab1c0caa812e05701c40dc06401f00ec06002f0070012f80fc04001f40e806c035816c09b0007e833c17c0b604801f806c010,0x6e105df057b0517044903f00365031c0291022d019600e200710000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<973 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6936 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006020000000000004001040001000000000900000002014041221400010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6937 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6937 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6937 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6937 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6937 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6937 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6937 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6937 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6937 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6937 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6937 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6937 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6937 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6937 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6937 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 13, refAt (960+i.val)<6937 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<973) : refAt i<6937 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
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
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
      · by_cases he10_11 : i<704
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
    · by_cases he12_14 : i<896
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
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6937, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<973) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6937, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<973
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd582fb8035608ae00d5837e8035608da00d580018035600c600d581f98035608ea00d5823c803560ece00d58230803560be200d58313803560bea00d58317803560bf200d582fe803560c0200d5837d803560ed200d5831080356090600d5830a80356088e00d5835580356089e00d583c6803560c2600d583ad803560ea600d583048035608a200d58306803560efa00d58234803560cc200d583c8803560b2600d5823780356000e00d5808380356087a00d581f380356052a00d5838480356032a00d5834d80356035200d5828a80356097a00d5822080356087600d581be803560a4200d5816780356037e00d58097803560e6e00d58303803560c4600d5822980356060e00d583a88035608b200d582cb8035602f600d5820c8035600fa00d5821c8035601aa020d8232808360a02020d82b08083604b6020d81308083604a2020d82b380836041a0363827d81a32059f044d0167c079c059f01c90167c071c059f01cf0167c165c059f05e70167c107c059f04190167c1034059d0295822080a5603560295809180a56037e029580e480a56038e029580bd80a5601a2014280dfc06fc052b049f00dc4018e0c12006382298018e060a006381808018e087a006382c98018e08de006383068018e000e006380838018e0882006380018018e089e0063823d8018e0e66006382318018e08c20063822b8018e0dfa006382f88018e0c4e006382fa8018e0c5e006382fc8018e0bfa006383008018e0ea6006383ad8018e0f1a006383c88018e0ece0063837d8018e0ed20063823c8018e0c26006383be8018e08d2006383308018e0ea2006383ab8018e08b20063838b8018e0c06006382ff8018e0bf6006383188018e0bee006383148018e0be60063830d8018e0d060063823e8018e02be006380bd8018e031a006380d38018e00c6029583a380a560cea0295821d80a5603260295838480a5603660295807080a5601f20295832580a5601820295802c81b6200c7046d0031c182400c706110031c1d6c00c707530031c118c00c704610031c115c00c706fd0031c17c400c706270031c17d400c7062f0031c17e400c705fd0031c180400c7047b0031c1ccc00c706050031c10b400c701190031c044c00c704750031c189400c7034502b14001e0006000782278001e08f6000783998001e08c6000782308001e08ae0007837e8001e0be2000783138001e0bea000783178001e0bf2000782fe8001e0c02000783a98001e0eb6000783048001e0c1a000783c68001e0f22000782268001e0ece0007837d8001e0ed20007823c8001e0c26000783be8001e08d2000783308001e08da000783108001e08ee000781f58001e07e20007823f8001e08fa000782738001e000e0063821e8018e06d6006381bb8018e0c32006382338018e03520063825b8018e009e006380de8018e0c9e006380708018e0e12006380f38018e032601d08003c1824000f05930003c11bc000f046d0003c000c000f04770003c0fc4000f047d0003c0fd4000f04750003c0464000f060d0003c0414000f03eb0003c11fc000f02950003c1d6c000f07690003c114c000f07510003c1844000f06f10003c118c000f047b0003c196c000f044f0003c1ccc000f04610003c115c000f06fd0003c17c4000f06270003c17d4000f062f0003c17e4000f05fd0003c1804000f07530003c1e34000f07910003c1134000f07670003c1bec000f04790003c184c000f077d0003c11a4000f06610003c1884000f06070003c0e34000f04390003c001c00c704650031c144400c706570031c188c00c700bf0031c064400c706750031c1dbc00c701e50031c069400c701a30031c103c00c701cd0031c194400c700d70031c107c00c7040d0031c0fec00c706810031c14240ba50007821c8001e09ce000782268001e0822000782548001e06c6000780cc8001e0a86000780f28001e034a0007830c8001e0286000780d48001e0246000780e88001e032607088001c1824000705930001c11bc0007078d0001c1d44000707570001c1834000704570001c1164000704610001c118c0007047b0001c1ccc000707170001c180c000705ff0001c17ec000706310001c17dc000706290001c17cc0007061b0001c1df4000704690001c1a0c0007046d0001c1844000707690001c1d9c000706fd0001c17c4000706270001c17d40007062f0001c17e4000705fd0001c1804000707530001c1d6c0007061d0001c1bec000704790001c184c000704530001c1e54000707970001c11dc0007065b0001c1bc4000707890001c1bfc000703910001c0e2c000704670001c1194000704190001c1254000700030003c107c000f00970003c0264000f046b0003c117c000f07070003c15ec000f076b0003c1174000f00070031c14640af90007825a8001e0c0e000783998001e0d36000783118001e009e000782a38001e0eba000782128001e05e6000781778001e0c2e0007830f8001e000e006380128018e0c72006282bec10e40afb046502bec11bc0afb046d02bec18240afb060d02bec1da40afb043702bec02fc0afb036302bec14540afb068102bec15f40c8f040d0323c1cc40c8f04750323c00140c8f01050323c046c0c8f0705006b4000e0872000382328000e08f6000383998000e08c6000382308000e08ae0003837e8000e0be2000383138000e0bea000383178000e0bf2000382fe8000e0c02000383a98000e0eb6000383048000e0c1a000383c68000e0f22000383b38000e0df6000383b48000e08f2000383098000e0efa000382348000e0cc2000383a88000e0eae0003822c8000e0e2e000383018000e0bfe000382fd8000e0c62000382fb8000e0c52000382f98000e0c36000383418000e08a2000383cc8000e0d360003821b8000e017e000380218000e00da000383238000e00ea0003807f8000e032a0003832e8000e0e12000380678000e0006079b807c81e6e01c606d883ccc11940f33049503ccc10e40f33047b03ccc1ccc0f33046303ccc11840f31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x469006ac198401ab078d006ac1e4401ab0593006ac11bc01ab0003006ac113c01ab0007006ac041c01ab043d006ac11b401ab0063006ac0f9c01ab03f3006ac188401ab0483006ac185401ab0447006ac1aac01ab0475006ac0a5401ab061f006ac1c2401ab0515006ac114c01ab0305006ac0c1c01ab0441006ac113401ab0717006ac180c01ab05ff006ac17ec01ab0631006ac17dc01ab0195006ac12f401ab069b006ac10ec01ab01a9006ac0df401ab0521006ac0b3c01ab01bf006ac04bc01ab0737006ac0354041b01e30106c063c041b01cf0106c179c041b00970106c1034041b046b0106c089c0da100d582318035608f600d58399803560e2e00d58301803560bfe00d582fd803560c62) (ReplayFast.packedGroup 2 0x6ac11ec01ab0733006ac118c01ab0461006ac115c01ab06fd006ac17c401ab0627006ac17d401ab062f006ac17e401ab05fd006ac180401ab0753006ac1d6c01ab061d006ac182401ab0451006ac1d9c01ab06fb006ac1da401ab0479006ac184c01ab060d006ac1df401ab))))
def a0 : List (Nat × Nat) := [(1,0x40019a0b6048010006c010), (3,0x33416c090038010006c010), (49,0x7c03b419a0b6048010006c010), (106,0x76833416c09003b810006c010), (223,0x5f01f808003e81e80d805c), (330,0x1f80e004001fc0fa07103701b00c205e02d8140092045), (359,0x17d07003041780b804001fc0f407103701b00c205e02c013c08002f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77d0012c11a4004b00070012c01f4004b018d0012c1824004b05930012c11bc004b060d0012c041c004b047b0012c1ccc004b04630012c1184004b04570012c1bf4004b05f10012c189c004b05f50012c18bc004b05f90012c17f4004b06010012c1d4c004b075b0012c1e34004b07910012c1d9c004b06fb0012c1da4004b04790012c184c004b06610012c1d44004b07570012c1164004b07170012c180c004b05ff0012c17ec004b06310012c17dc004b06290012c17cc004b061b0012c1a0c004b03fd0012c085c004b02150012c1174004b06170012c009400730059001cc12440073069b001cc02fc01f1002580c680096030a0025837d8009600e200258021800960d36002580728009601f20025831b80096017a0025801281c220043046d0010c1484004304150010c038c004301810010c018c0043078d0010c1df4004304690010c1824004306110010c1834004307690010c1d6c004307570010c1d44004304570010c1164004304610010c118c0043047b0010c1ccc004307170010c180c004305ff0010c17ec004306310010c17dc004306290010c17cc0043061b0010c114c004304650010c1444004302890010c1654004305010010c1a4c004306630010c0854004302750010c11740043020d0010c185c004305910010c1e1c0043057b0010c117c004300990010c00e40043002103324038e00c600e383048038e0b2600e382378038e0c1a00e380038038e020e00e380018038e08f600e383998038e08c600e382308038e08ae00e3837e8038e0be200e383138038e0bea00e383178038e0bf200e382fe8038e0c0200e383a98038e0eb600e383c68038e0f2200e383b38038e0df600e383b48038e08f200e383098038e0efa00e382348038e0cc200e383a88038e0eae00e3822c8038e0e2e00e383018038e0bfe00e382fd8038e0c6200e382fb8038e0c5200e382f98038e0c3600e383418038e08da00e383108038e090600e3830a8038e0c0a00e382288038e01aa00e3822e8038e02c600e3820c8038e00fa00e382328038e00f200e382338038e0b2a00e382808038e0a4200e381138038e07fa00e3810a8038e04ea00e3808c8038e021a00e3830b8038e082600e383558038e0c4a00e383848038e004a00e3807180946025e0251829680946035606408113c11b4044f077d0113c11a4044f00070113c1824044f04510113c11ec044f04790113c184c044f04630113c1184044f04570113c1bf4044f05f10113c189c044f05f50113c18bc044f05f90113c17f4044f06010113c1bec044f07670113c1da4044f06210113c120c044f06150113c1834044f06610113c164c044f046f0113c000c044f01070113c058c044f007d0113c1194044f05110113c1064044f00d50113c1174044f00630113c113c044f07330113c1d4c044f075b0113c1e34044f07910113c1d44044f07570113c1164044f07170113c180c044f05ff0113c17ec044f06310113c17dc044f06290113c17cc044f061b0113c1a0c044f06110113c114c044f04150113c1484044f05950113c1404044f06630113c0854044f02750113c185c044f020d0113c1644044f07870113c15ec044f045f0113c0264044f00390113c00840b89020d812d8083609d6026080b1c113c02c7058100b1c1c8c02c7015f00b1c055c02c706ab00b1c05940d3500d58031803560c1200d582c98035608de00d5830680356000e00d5808380356000600d58227803560ece00d582318035608c200d5822b803560dfa00d582f8803560c4e00d582fa803560c5e00d582fc803560bfa00d58300803560df600d583b48035608f600d5823c803560c2600d583be8035608d200d583308035608da00d58399803560e2e00d58301803560bfe00d582fd803560c6200d5806a8058e0b02016383428058e02c6020d8316808360d260464806ac018c01ab0007006ac1df401ab0469006ac11b401ab047b006ac1ccc01ab0717006ac180c01ab05ff006ac17ec01ab0631006ac118c01ab0461006ac115c01ab06fd006ac17c401ab0627006ac01f401ab0079006ac119401ab069303164018e0c12006382c98018e08de006383068018e000e006380838018e0882006380018018e089e0063823d8018e0e66006382318018e08c20063822b8018e0dfa006382f88018e0c4e006382fa8018e0c5e006382fc8018e0bfa006383008018e0ea6006383ad8018e0f1a006383c88018e089a006383b38018e0df6006383b48018e08f2006383098018e0efa006382348018e0cc2006382368018e0c42006382418018e0c2a006383a88018e0e2e006383018018e0bfe006382fd8018e0c62006382fb8018e0c0e0063822c8018e08a6006382288018e087a006381838018e060a0063803180356088e00d5828a8035607ce00d581f9803560d5600d5823a80356052a00d583848035601aa020d808680836041a022782cb8089e02f60227820c8089e00fa0227803c8089e0872022780ab8089e08ca022783168089e0d36022783118089e0a02022782908089e06e2022780d48089e0ac2022781308089e059e022780e88089e04a2022780df8089e03c2022782b38089e025e022782f38089e09f60227839b8089e081a02328106c1824041b05930106c11bc041b046d0106c000c041b00630106c0fcc041b04750106c1d6c041b04630106c1184041b04570106c1bf4041b05f10106c189c041b05f50106c18bc041b05f90106c17f4041b06010106c1d4c041b047b0106c1ccc041b04510106c1d9c041b06fb0106c1da4041b04790106c184c041b060d0106c1df4041b04690106c1984041b078d0106c1e44041b044f0106c001c041b01070106c10f4041b03e70106c1884041b04830106c1854041b04470106c1aac041b02950106c1c24041b010d0106c0354041b00bd0106c1d64041b044d0106c1844041b07510106c1164041b01e30106c063c041b063b0106c0734041b05e70106c100c041b041f0106c0264041b040d0106c117c041b07070106c15ec0475) (ReplayFast.packedGroup 4 0x6310010c17dc004304630010c115c004306fd0010c1484004300210012c1044004b002d0012c1cdc004b00390012c179c004b047b0012c1ccc004b04630012c1184004b04570012c1bf4004b05f10012c189c004b05f50012c18bc004b05f90012c17f4004b06010012c1d4c004b075b0012c1824004b060d0012c1e34004b07910012c164c004b046f0012c001c004b01070012c10d4004b00030012c113c004b00e30012c063c004b046d0012c0084004b04110012c1c5c004b06030012c17fc004b05fb0012c18c4004b05f70012c1484004b002d0012c1cdc004b00390012c050c004b04310012c009400c704150031c018c00e306110038c1d4400e304590038c103400e302310038c143400e304ff0038c09c400e3045b0038c0ae400e3003d0038c117c00e3070703b5400e608de003983a8800e60c1200398228800e6085a00398069800e60236003983628116a005b00e30016c063c005b04350016c1824005b05930016c11bc005b060d0016c001c005b01070016c000c005b044f0016c11ec005b07330016c118c005b04610016c115c005b06fd0016c17c4005b06270016c17d4005b062f0016c17e4005b05fd0016c1804005b07530016c1d6c005b078d0016c1e44005b046d0016c11e4005b07670016c1bec005b07690016c1884005b04830016c1854005b04090016c00b400730119001cc0434007306ab001cc1c240073012f001cc1d3c027d002d821a800b60286002d80168179a004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x18f0010c10d4004300070010c000c0043044f0010c1824004305930010c1e340043046d0010c18340043047b0010c1ccc004307170010c180c004305ff0010c17ec0043) (ReplayFast.packedGroup 0 0x10c038c0043))))
def a1 : List (Nat × Nat) := [(16,0x6682d815a090030810006c010), (106,0xb8033416c09d048010006c010), (113,0xb8033416c090030810006c010), (262,0x3a01700b0054829010e028)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783148001e0be60007830d8001e0d06000782288001e088e000780108001e0956000780738001e01da0007808e8001e0aee0007824f8001e01f2000780cc8001e0b66000782698001e0396000783048001e0c1a000780018001e08e20007806c8001e08c6000783a88001e08f6000783998001e0c0a000782308001e08ae0007837e8001e0be2000783138001e0bea000783178001e0bf2000782fe8001e0c02000783a98001e0eb60007825d8001e0c4a0007820f8001e0f1a000783be8001e08d20007804c8001e012e000782358001e08be0007822c8001e0c22000783838001e0af6000780128001e00420007821e8001e08da000783b58001e08ba0007828c8001e0e5e000783c88001e0ece0007837d8001e0ed20007823c8001e0c26000783308001e0c0e000782298001e0d36000783118001e000e002d823f800b602ce002d823b800b60cb6002d8378800b607d6002d81ab80e42004b023d0012c08ec004b021b02c24008608f60021822c8008608c6002183a8800860eb600218304800860c220021823680086083e002183c6800860efa002182348008601320021822f800860e0e002183b58008608ba002180018008608e2002183998008608c20021822b800860dfa002182f8800860c4e002182fa800860c5e002182fc800860bfa00218300800860ea600218306800860f22002183ab800860e2e00218301800860bfe002182fd800860c62002182fb800860c52002182f9800860c360021839880086048a002182558008608ea0021808080086023a073c8003c10ec000f01270003c10bc000f044d0003c112c000f04b90003c05ac000f03bd0003c1784000f064f0003c18fc000f04130003c101c052d0003823d8000e0e66000382318000e08c20003822b8000e0dfa000382f88000e0c4e000382fa8000e0c5e000382fc8000e0bfa000383008000e0ea6000383ad8000e0c12000383068000e0f1a000383c88000e089a000383b38000e0df6000383b48000e08f2000383098000e0efa000382348000e0cc2000382368000e0c22000383a88000e08b2000382c98000e08de000380018001e089e00078003800860882002180838008600420025823a8009607e6002581f68009608fa0025823f8009602be0025827380096004a002d80d5800b6005a003980e8800e6039e003980c8800e6083e0039804c800e60d360039822f800e602ca00398383800e60ed6003982f4800e60972045c8016c11b4005b00030016c0084005b04750016c0fb4005b047f0016c1e34005b00250016c06ac005b03f30016c11f4005b01e30016c079c005b00d50016c1174005b04b90016c04a40bc100258304800960b260025823780096000e00258236800960006002580108009608ea002581f98009608fa002580af80096049600258308800960626002582278009608f6002583998009608c6002582308009608ae0025837e800960be200258313800960bea00258317800960bf2002582fe800960c02002583a9800960eb600258306800960f1a002583c880096089a002583b3800960df6002583b48009608f200258309800960efa00258234800960cc20025830e800960ea2002583ac800960e120025830f800960226002580c98009605de002581a080096065e0025833a800960ac6002580f2800960652002580e880096039a002582248009601120025820f800960132002581968009608d6002582f58117a004306090010c164c0043046f0010c1834004300070010c041c004304410010c000c0043044f0010c11ec004307330010c118c004304610010c115c004306fd0010c17c4004306270010c17d40043062f0010c17e4004305fd0010c1804004307530010c1d6c0043078d0010c1e44004307670010c1bec004307690010c11e4004306130010c1df4004304690010c1984004307510010c1d5c004304590010c1c5c004306030010c17fc004305fb0010c18c4004305f70010c18a4004305f30010c186c004306830010c11b4004306110010c1884004304830010c18540043061d0010c1144004304350010c038c0043018f0010c0084004b04670012c01e4004b00250016c1034005b002d001cc050c007300390031c187c00c700630038c1ab400e301710038c11ac00e307930038c026400e3045f0038c1c1c00e3041f0038c08b40e55006383ad8018e08c6006382308018e08ae0063837e8018e0be2006383138018e0bea006383178018e0bf2006382fe8018e0c02006383a98018e08f6006383998018e0c12006382288018e08f2006383098018e0df60063822c8018e0e2e006383018018e0bfe006382fd8018e0c62006382fb8018e0c52006382f98018e0c36006383ab8018e0ece006383b48018e0c42006382418018e0c2a006383068018e08da006383be8018e08d2006383a88018e0d06006383308018e0f1a006383c88018e0b26006382378018e0006006380038018e01c6006380108018e08ce006380838018e086a006382278018e031e006380168018e02860063801c8018e0e12006380d38018e08fe006383558018e07ce006380af81d320073018d001cc078c00730107001cc113c0073044d001cc132400730123001cc131c007301d1001cc1aac007300f9001cc0644007300c1001cc1a6c00730725001cc1b640073043b001cc01640c95002d8010800b608ce002d821a800b60c12002d82c9800b608de002d8306800b6000e002d8083800b60006002d8227800b608f6002d8399800b608c6002d8230800b608ae002d837e800b60be2002d8313800b60bea002d8317800b60bf2002d82fe800b60c02002d83a9800b60eb6002d83c6800b60f22002d83b3800b60df6002d83b4800b608f2002d8309800b60efa002d8234800b60cc2002d8236800b60c42002d8241800b60c2a002d8228800b60232002d8086800b608fa002d8355800b60e12002d81f3800b602e202948012c10d4004b044f0012c1e44004b06510012c04fc004b01190012c0434004b06ab0012c048c0e11) (ReplayFast.packedGroup 3 0x55b01e04001e08f6000783998001e0eb6000782318001e08c20007822b8001e0dfa000782f88001e0c4e000782fa8001e0c5e000782fc8001e0bfa000783008001e08b2000783a88001e0c12000783088001e08da0007820f8001e0f1a000783be8001e08d20007804c8001e08be000783838001e0ed60007822e8001e0c0a000783a98001e0976000783128001e012e000782358001e0af6000780128001e081a000780018001e08e2000783068001e048a0007823a8001e0e1e000780d28001e02a6000783988001e0926000780938001e01b2000783c88001e0ece0007837d8001e0ed20007823c8001e0c26000783308001e0eae0007838b8001e0c06000782ff8001e0bf6000783188001e0bee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47d0016c1174005b00030016c11c4005b046d0016c11ec005b04790016c1d9c005b04630016c1184005b04570016c1bf4005b05f10016c189c005b05f50016c18bc005b05f90016c17f4005b06010016c1bec005b07690016c1884005b04830016c1854005b06090016c1144005b043d0016c03b4005b00290016c12e4005b047f0016c1aac005b) (ReplayFast.packedGroup 0 0x5b))))
def a2 : List (Nat × Nat) := [(1,0x19a0b6048010006c010), (3,0xb604802000f205b02000fc06c010), (16,0x16c0a104801e40d804a02000fc06c010), (18,0x1bc0d705f02ec1440a004f823810801e), (22,0x2380dc05e02d813809003c01b40b804001b0080028010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6190060c000c018304710060c18240183072f0060c18340183077d0060c11a4018306610060c10e4018303570060c11dc0183073b0060c059c02f5006b8236801ae0a4a006b8223801ae0c12006b8001801ae0e5e006b823d801ae0e66006b8231801ae08c2006b822b801ae0dfa006b82f8801ae0c4e006b82fa801ae0c5e006b82fc801ae0bfa006b8300801ae0ea6006b83ad801ae0c1a006b83c6801ae0f22006b8226801ae0ece006b837d801ae0ed2006b823c801ae0c26006b83be801ae08d2006b8330801ae0ea2006b83ab801ae08b2006b838b801ae0c06006b82ff801ae0bf6006b8318801ae0bee006b8314801ae0be6006b830d801ae0d06006b8308801ae0c0e006b8229801ae0a8a006b8311801ae0322006b80e6801ae03aa006b80eb801ae03be006b80f0801ae03c6006b8060801ae0872006b8172801ae01a6006b80358035608ee00d5832d8035606d200d581af80356071600d5823280356083200d58021801b200d704390035c1da400d704630035c118400d704570035c1bf400d705f10035c189c00d705f50035c18bc00d705f90035c17f400d706010035c1bec00d7047b0035c11e400d706130035c181c00d707670035c188c00d700030035c11c400d707330035c1d4c00d7075b0035c182400d7060d0035c1e3400d707910035c1df400d704690035c198400d707510035c1d5c00d704590035c1c5c00d706030035c17fc00d705fb0035c18c400d705f70035c18a400d705f30035c186c00d706830035c11b400d704410035c040c00d7069f0035c0d9400d700f90035c106400d705110035c137400d700c70035c0b3400d702cb0035c01ac01ab06d9006ac090401ab040d006ac123c01ab0665022f4034e08da00d382928034e0c1200d380018034e0e5e00d383c68034e0ece00d382318034e08c200d3822b8034e0dfa00d382f88034e0c4e00d382fa8034e0c5e00d382fc8034e0bfa00d383008034e0df600d383b48034e08f600d3823c8034e0c2600d383068034e0efa00d382348034e0cc200d381f58034e07da00d3823b8034e0e7600d3823a8034e0e96017a8060c10ec0183046d0060c1824018306110060c030401a704770069c0fac00e100c180018030608e200c1823d803060e6600c182318030608c200c1822b803060dfa00c182f8803060c4e00c182fa803060c5e00c182fc803060bfa00c18300803060ea600c183ad803060c1200c18306803060f1a00c183c8803060ece00c1837d803060ed200c1823c803060c2600c183be8030608d200c18330803060ea200c183ab8030608b200c1838b803060c0600c182ff803060bf600c18318803060bee00c18314803060be600c1830d803060d0600c1823680306020600c18345803060d3e00c1807c80306083200c1803e8030600f200c180638030608ca00c18316803060bde00c18280803060a22020c8038c1da400e3075b0038c1d4400e304630038c11ec00e306090038c114c00e304770038c196c00e306f10038c0da40721002d8003800b608f6002d8399800b60c0a002d8231800b608c2002d822b800b60dfa002d82f8800b60c4e002d82fa800b60c5e002d82fc800b60bfa002d8300800b60ea6002d83ad800b60976002d8312800b60006002d8238800b60c12002d8397800b60c1a002d83c6800b60f22002d83b3800b60df6002d83b4800b608f2002d8309800b60efa002d8234800b60cc2002d8236800b60c42002d8241800b60c2a002d8303800b608fa002d828a800b60642002d8016801c60c460071803880306018200d3823f8034e0d5600d382ad80e82018300070060c000c018304710060c11ec018307330060c118c018304610060c115c018306fd0060c17c4018306270060c17d40183062f0060c17e4018305fd0060c1804018307530060c1d6c018306090060c18340183078d0060c1e44018307670060c1bec018307690060c11e4018306130060c1df4018304690060c19840183046d0060c1844018307510060c1c5c018306030060c17fc018305fb0060c18c4018304530060c018c0183043d0060c05bc018301730060c11dc0183062d0060c196c018306f10060c0a340cb100718304801c6000600718397801c608f600718399801c608c600718230801c608ae0071837e801c60be200718313801c60bea00718317801c60bf2007182fe801c60c02007183a9801c60eb600718306801c60f1a007183c8801c60ea2007183ab801c608b20071838b801c60c06007182ff801c60bf600718318801c60bee00718314801c60be60071830d801c60efa00718234801c60d06007181ae801c606c20071823b801c60e7600718232801c600fa06908031c113400c7044b0031c049400c701ab0031c06fc00c701e700e7400b60642002d828a800b6089a002d82a1800b606b2002d81cb800b60c32002d81d2800b60746002d80d9800b60886002d82ad800b60d56002d80e7800b602d6002d80f381e0a000f047b0003c1ccc000f06050003c118c000f04610003c115c000f06fd0003c17c4000f06270003c17d4000f062f0003c17e4000f05fd0003c1804000f07530003c1d6c000f04bb0003c1894000f06090003c1834000f00030003c11c4000f00d90003c10bc000f072f0003c1e34000f07910003c1d9c000f06fb0003c1da4000f04790003c184c000f077d0003c11a4000f06610003c1d44000f07570003c1164000f07170003c180c000f05ff0003c17ec000f06310003c17dc000f06290003c17cc000f061b0003c1a0c000f046d0003c1844000f06070003c107c000f00970003c0264000f046b0003c117c000f05190003c1c1c000f057b0003c1dac000f045d0003c049c000f00250003c1034000f07310003c0914000f04930003c11d4000f033d0003c1c3c000f01470003c0544000f01530003c001c005b01010016c03e4005b047d0016c00b400c700ef0031c002400c7000d0031c185c00c706d90031c18b400c702670031c08a400c700c70031c0a6c00c70623001cc0d640e7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd383108034e000600d382388034e01b200d380168034e00d600d382a18034e0c3200d380d98034e039e00d380f18034e03ba00d382368034e0a4a00d383ab8034e0ea200d3822c8034e0e2e00d383018034e0bfe00d382fd8034e0c6200d382fb8034e0c5200d382f98034e0c3600d380818034e02ce00d383638034e0ef200d383248034e083200d3803c8034e08ca00d382098034e00b200d383168034e0c2e00d382808034e0d7200d381fe8034e042600d380778034e024e045c8060c11ec018304790060c184c018307670060c118c018304610060c115c018306fd0060c17c4018306270060c17d40183062f0060c17e4018305fd0060c1804018306fb0060c1da4018306210060c150c0183) (ReplayFast.packedGroup 2 0x34e0f1a00d382268034e0ece00d382318034e08c200d3822b8034e0dfa00d382f88034e0c4e00d382fa8034e0c5e00d382fc8034e0bfa00d383008034e0df600d383b48034e08f600d3823c8034e0c2600d383048034e0c1a00d383be8034e08d200d383308034e0e6600d383a98034e0eb600d383c88034e000e))))
def a3 : List (Nat × Nat) := [(3,0x5b024010005b02000fc06c010), (22,0x5b024010007802d810006c010), (28,0x1f20e706b8324166078), (49,0x8003f81f40dc06c02f016c09a03e), (53,0x3f41cc0b604802000f204a02000f806c010), (56,0x2000fd07583a019e0b604801c006c010), (96,0x170074839c16c090040010006c010), (105,0xfd05b024010007102d810006c010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f10015c189c005705f50015c18bc005705f90015c17f4005706010015c1d4c0057075b0015c1874005700070015c187c005707590015c1824005700030015c1cbc0057078d0015c11b4005706110015c11640057002b0039c07ac00e701f70039c1d8400e7047f0039c11d400e705cb0039c0c5400e7034102b1400ae08da002b8015801ce08fa0073828a801ce089e0073823d801ce0e6600738231801ce08c20073822b801ce0dfa007382f8801ce0c4e007382fa801ce0c5e007382fc801ce0bfa00738300801ce0ea6007383ad801ce0c3a00738003801ce0c3e007383ac801ce000600738238801ce0c1200738397801ce0c1a007383c6801ce0f2200738226801ce0ece0073837d801ce0ed20073823c801ce0c26007383be801ce08d200738330801ce0c2200738310801ce0eae007383a8801ce08b20073838b801ce0c06007382ff801ce0bf600738318801ce0bee00738314801ce0be60073830d801ce08a600738228801ce08ee0073832d801ce0de2007381ae801ce0ef6007381c8801ce083200738147801ce051a0073821e801ce08ca00738233801ce092a00738016801ce08ea00738080801ce03da0073823f801ce0a4a007382ad801ce00e2007381d0801ce0c32007383bb801ce064e0073806d801ce08d60073822d801ce076e00738253801ce078a007383a0801ce066a07368016c1454005b03230016c0d04005b05630016c0e8c005b03310016c1114005b05bb01cd400ae089e002b823d800ae0e66002b8231800ae08c2002b822b800ae0dfa002b82f8800ae0c4e002b82fa800ae0c5e002b82fc800ae0bfa002b8300800ae0ea6002b83ad800ae0c3a002b8003800ae0c3e002b8384800ae0eb2002b8304800ae0006002b8397800ae0c1a002b83c6800ae0f22002b8226800ae0ece002b837d800ae0ed2002b823c800ae0c26002b83be800ae08d2002b8330800ae0ea2002b83ab800ae08b2002b838b800ae0c06002b82ff800ae0bf6002b8318800ae0bee002b8314800ae0be6002b830d800ae0d06002b8236800ae0c22002b8310800ae08a6002b8223800ae03e2002b80f4800ae03e6002b80cb800ae08ee002b823f800ae08ea002b81ce800ae0cb6002b8378800ae0b96002b81a0800ae0ef6002b81a7800ae0ac6002b8360800ae0832002b8206800ae048a002b8173800ae05be002b822d800ae08be002b8038800ae0132002b800a800ae0ebe002b820781cd2000f00030003c11c4000f06090003c1cbc000f078d0003c1df4000f04690003c11b4000f06110003c1834000f07690003c1d6c000f07530003c1d44000f04630003c1184000f04570003c1bf4000f05f10003c189c000f05f50003c18bc000f05f90003c17f4000f06010003c11ec000f07330003c1814000f04530003c12ec000f06250003c001c0057044f0015c00b4005701f10015c07cc005704770015c11d40057065b0015c1bc40057031d0015c0d14005705630015c0d340057077b0015c1b04005704310015c08dc0057040d0015c09140057028d0015c116c0057045d0015c117c005704670015c124c005700990015c008c0057000d0015c1994005700370015400b6005a00738003801ce089e0073823d801ce0e6600738302801ce08c600738230801ce08ae0073837e801ce0be200738313801ce0bea00738317801ce0bf2007382fe801ce0c02007383a9801ce0eb60073825d801ce0c4a00738304801ce000600738397801ce0f1a007383b3801ce0df6007383b4801ce08f200738309801ce0c1a007383be801ce08d200738330801ce0ea2007383ab801ce08b20073838b801ce0c06007382ff801ce0bf600738318801ce0bee00738314801ce0be60073830d801ce0d0600738236801ce0c0e00738229801ce08fa0073828a801ce0642007382ad801ce074e007381d0801ce072e0073829b801ce06ba00738172801ce06c200738311801ce08ee00738232801ce03ee0073803e801ce00860073823a801ce0ac6007381a6801ce046e00738206801ce048a0073822e801ce08be0073804c801ce004600738036801ce00e606648016c001c005b044f0016c11ec005b07330016c1814005b04630016c1184005b04570016c1bf4005b05f10016c189c005b05f50016c18bc005b05f90016c17f4005b06010016c1d4c005b075b0016c12ec005b06250016c10bc005b06090016c000c005b072f0016c1e34005b06110016c1da4005b07510016c114c005b047f0016c07ac005b01e90016c07b4005b04770016c11f4005b04750016c1bc4005b03210016c0d140ba1000783048001e0c1a000780018001e08e20007806c8001e08f6000783998001e08c6000782308001e08ae0007837e8001e0be2000783138001e0bea000783178001e0bf2000782fe8001e0c02000783a98001e0eb6000783c68001e0f22000782268001e0ece0007837d8001e0ed20007823c8001e0c26000783be8001e08d2000783308001e0ea2000783ab8001e08b20007838b8001e0c06000782ff8001e0bf6000783188001e0bee000783148001e0be60007830d8001e0d06000782288001e000e002d801680306088e00c180608034e08fe00d380928034e035600d382738034e00c600d380e78034e01ce00d380b58034e03be00d380f28034e03ce00d3807c8034e0d3600d380dd8034e09a600d3826c8034e0932019c8060c00b4018300070060c18240183060d0060c000c018304710060c03640183047b0060c1ccc018304630060c1184018304570060c1bf4018305f10060c189c018305f50060c18bc018305f90060c17f4018306010060c1d4c0183075b0060c1e34018307910060c1134018307670060c1bec018307690060c11e4018306130060c1df4018304690060c19840183046d0060c1844018306210060c1d44018304530060c01ac018305430060c1864018301b30060c073c018301e30060c030401a700d3006ac11dc01ab065b006ac1bc401ab03eb006ac0e4401ab043d006ac0dd401ab0649006ac013c08cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x35822e800d6097200358218800d6086a00358306800d6020600358015800d60e1200358397800d60f1a003583c8800d6089a003583b3800d60df6003583b4800d608f200358309800d60efa00358234800d60cc2003583a8800d60eae0035822c800d60e2e00358301800d60bfe003582fd800d60c62003582fb800d60c52003582f9800d60c3600358341800d608a20035823e800d60a2a003581f9800d60d82003581a6800d608b600358206800d6048a0035822f800d601320035800a800d60f2600358017800d600fa0035801a801ce0382007380ea801ce08ca007380db801ce039a007381b0801ce09360073822281a1a0057047b0015c1ccc005704630015c1184005704570015c1bf40057) (ReplayFast.packedGroup 2 0xd6000600358238800d608f600358399800d608c600358230800d608ae0035837e800d60be200358313800d60bea00358317800d60bf2003582fe800d60c02003583a9800d60eb60035830e800d6000e0035830f800d60c1200358308800d6068200358236800d60ac600358198800d608fe003580b7800d60666))))
def a4 : List (Nat × Nat) := [(3,0x16c09002d810006c010), (21,0x16c090040810006c010), (22,0x10007f03e41e40ed07403841b60d6068033c1980c906082d8158078), (26,0x1c20d806802d8120078038810006c010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b822b801ae0dfa006b82f8801ae0c4e006b823d801ae0e66006b838b801ae0c06006b82ff801ae0bf6006b8318801ae0c5a006b8280801ae08da006b8292801ae0896006b8015801ae0bea006b8317801ae0bf2006b82fe801ae0c02006b83a9801ae0eb6006b830e801ae000e006b830f801ae0006006b8238801ae0f1a006b83be801ae08d2006b8304801ae0c1a006b83b3801ae0df6006b83b4801ae0c42006b83ab801ae0ea2006b822c801ae0bee006b8314801ae0be6006b830d801ae08f2006b8309801ae0d36006b830c801ae086e006b81d9801ae06de006b82ca801ae04ea006b82df801ae0426006b8134801ae066a006b830b801ae0c56006b82d1801ae01ba006b804b801ae00d6047c8069c11b401a7001f0069c149401a704750069c000c01a704710069c182401a7060d0069c040c01a7002b0069c11ec01a707330069c118c01a704610069c115c01a706fd0069c17c401a706270069c17d401a7062f0069c17e401a705fd0069c180401a707530069c1d6c01a7061d0069c001c01a7061f0069c1e3401a707910069c1d9c01a706fb0069c1da401a704790069c184c01a7077d0069c11a401a706610069c1d4401a707570069c116401a707170069c180c01a705ff0069c17ec01a706310069c17dc01a706290069c17cc01a7061b0069c1a0c01a706210069c114401a700d50069c107c01a700970069c026401a700d30071c11ac01c7045f0071c063c01c703b70071c08b401c706c70071c1aec01c702970071c059c01c7062d0071c09a40c3100d583c9803560d2200d580b381a6a01a7002b0069c11ec01a707330069c118c01a704610069c115c01a706fd0069c17c401a706270069c17d401a7062f0069c17e401a705fd0069c180401a707530069c1d6c01a7061d0069c001c01a7061f0069c000c01a704710069c1e3401a7077d0069c11a401a7046d0069c182401a706110069c183401a707510069c116401a7041f0069c025c01a700990069c11ac01a7045f0069c1c1c01a7022d0069c1dac01a7072b0069c117401a7040d03874030608da00c1800f803060a4a00c1823a80306005600c183ad8030608c600c182308030608ae00c1837e803060be200c18313803060bea00c18317803060bf200c182fe803060c0200c183a98030608f600c1839980306000e00c18384803060c1200c18001803060e5e00c183c6803060efa00c18234803060c1a00c1820d803060a2600c1828a803060a2200c1822d8030608fa00c1823280306022e00c180c9803060e9200c1803e8030602c200c183a5803060b2e00c180d3815aa003f077d000fc11a4003f046d000fc11fc003f00c1000fc01f4003f001f0069c144408c900c180018030608e200c180b78030608ea00c18095803060c1200c1830680306020600c180158030608f600c183998030608c600c182308030608ae00c1837e803060be200c18313803060bea00c18317803060bf200c182fe803060c0200c183a9803060eb600c1830e80306000e00c1830f803060f1a00c183c8803060ece00c1837d803060ed200c1823c803060c2600c183be8030608d200c18330803060ea200c183ab8030608b200c1838b803060c0600c182ff803060bf600c18318803060bee00c18314803060be600c1830d803060d0600c183088030608a200c182cb803060f2600c180c780306083e00c1804b80306013200c1809f8030608d600c1822f80306081a00c18383803060af600c18116808f2003f0003000fc11c4003f047f000fc05bc003f0475000fc04ac003f0609000fc1834003f0103000fc00ac003f075b000fc118c003f0461000fc115c003f06fd000fc17c4003f0627000fc17d4003f062f000fc17e4003f05fd000fc1804003f0753000fc11ec003f0733000fc001c003f0709000fc1cbc003f078d000fc1e44003f0767000fc1bec003f0769000fc11e4003f0613000fc1df4003f0469000fc1984003f0717000fc180c003f05ff000fc17ec003f0631000fc1064003f007d000fc01e4003f0465000fc18b4003f0501000fc0304003f013f000fc050c003f001f0069c043c01a7045b0069c11f401a7020b0069c0d8404b500c1822080306031e00c180e38030602f600c180df80306087200c180d48030604c200c18106803060d3600c1820780306086e0254801ac000c006b0471001ac1824006b060d001ac040c006b002b001ac11ec006b0733001ac118c006b0461001ac115c006b06fd001ac17c4006b0627001ac17d4006b062f001ac17e4006b05fd001ac1804006b0753001ac1d6c006b061d001ac001c006b061f001ac1c24006b0759001ac1cbc006b078d001ac1e44006b044d001ac1d9c006b06fb001ac1da4006b0479001ac184c006b077d001ac11a4006b0661001ac1d44006b0757001ac1164006b0717001ac180c006b05ff001ac17ec006b0631001ac17dc006b0629001ac17cc006b061b001ac1a0c006b046d001ac1844006b0435001ac0d04006b00350060c10b4018303250060c0c8c0183045b0060c11f4018304ab0060c064c018300730060c11fc018305cb0060c0fb40183034f0060c1034018302450060c117c018300990060c0054018301cd0060c0754005d00738220801ce089a007380b7801ce09ce007380cd801ce03ca007380d3801ce03a2007380bd801ce0352068a801ac1824006b0611001ac11ec006b0733001ac118c006b0461001ac115c006b06fd001ac17c4006b0627001ac17d4006b062f001ac17e4006b05fd001ac1804006b0753001ac1d6c006b061d001ac001c006b061f001ac0d04006b0003001ac11c4006b060d001ac040c006b0441001ac00ac006b0709001ac1e34006b0791001ac1134006b0767001ac1bec006b0769001ac11e4006b0613001ac1df4006b0469001ac1984006b046d001ac158c006b0431001ac0ccc006b0331001ac1174006b047f001ac12e4006b016f001ac00d400e701930039c139c00e7069d0039c079c00e701c90039c074400e7017b0039c06a40d15) (ReplayFast.packedGroup 4 0x6b001f001ac11dc006b002b001ac1d6c006b0463001ac1184006b0457001ac1bf4006b05f1001ac189c006b05f5001ac18bc006b05f9001ac17f4006b0601001ac1d4c006b047b001ac1ccc006b0007001ac1c24006b0609001ac000c006b072f001ac1e34006b0767001ac1bec006b0769001ac11e4006b0613001ac1834006b077d001ac11a4006b0661001ac181c006b0439001ac0d74006b0357001ac0d7c006b047d001ac188c006b0465001ac064c006b0117001ac030c006b004303b74007e0c12001f80018007e0e5e001f83088007e003e0035818a800d2003f0003000fc11c4003f0609000fc1834003f0103000fc1d6c003f0463000fc1184003f0457000fc1bf4003f05f1000fc189c003f05f5000fc18bc003f05f9000fc17f4003f0601000fc1d4c003f047b000fc1ccc003f0007000fc1c24003f072f000fc1e34003f0791000fc1d9c003f06fb000fc1da4003f0479000fc184c003f077d000fc11a4003f0661000fc1d44003f0757000fc1164003f0717000fc180c003f05ff000fc17ec003f0631000fc17dc003f0629000fc17cc003f061b000fc1a0c003f0607000fc007c00d700c10035c034c00d704190035c01f400d700790035c119400d7062d0035c140400d7006b004bc133c012f00db004bc188c012f067d004bc0d6c012f03fb004bc082c012f0209004bc0984012f045b004bc17bc012f040f004bc0314012f0017004bc18d401f1006b8231801ae08c2))
def a5 : List (Nat × Nat) := [(15,0x16c090038810006c010), (26,0x3a416c09002000d8032010), (57,0x3ab1c0c1f00e404001fc0fa07903b01c40dc05e02c014009a038), (106,0x3ab1c0c15c08003f81c40dc06402f014009a04501f00c005e00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x477001ec1824007b0003001ec1cbc007b035d001ec0d7c007b00350232400b608da002d822d800b60a26002d83c6800b6089a002d823d800b60e66002d8231800b608c2002d822b800b60dfa002d82f8800b60c4e002d82fa800b60c5e002d82fc800b60bfa002d8300800b60ea6002d8003800b60eb2002d8004800b6086e002d83ad800b60e12002d80ca800b60736002d800f800b608ee002d8304800b60006002d8397800b6005a003d801a800f6088e003d8193800f607e203a2801ac1df4006b0469001ac0024006b0043001ac1d6c006b0463001ac1184006b0457001ac1bf4006b05f1001ac189c006b05f5001ac18bc006b05f9001ac17f4006b0601001ac1d4c006b047b001ac1ccc006b0007001ac1c24006b0609001ac1834006b00c3001ac1e34006b0195001ac10dc006b0021001ac11d4006b002b001ac1d9c006b06fb001ac1da4006b0479001ac184c006b0661001ac11f4006b010f001ac056c0edd002d8236800b608b6002d8289800b60012002d821b800b60042002d823a800b60eb6002d83b4800b60c12002d8229800b60ea2002d8308800b6003e002d823b800b60de2002d8231800b608f6002d832d800b60006002d8238800b60e5e002d83be800b60c1a002d83a9800b608c2002d822b800b60dfa002d82f8800b60c4e002d82fa800b60c5e002d82fc800b60bfa002d8300800b60e66002d8232800b6051e002d8105800b60712002d82bf800b604b6002d812e800b607d6002d81f8800b608ce002d8286800b6081e002d812a800b608fe002d823e800b609de002d825b800b6043e002d820681bb2001300030004c11c4001306090004c1834001300210004c11d4001301010004c1d6c001307690004c114c001307510004c18440013001f0004c11dc001306f10004c118c0013047b0004c196c0013072f0004c1ccc001304610004c115c001306fd0004c17c4001306270004c17d40013062f0004c17e4001305fd0004c1804001307530004c1e34001307910004c11b4001307670004c1bec001306210004c120c001304790004c184c001306070004c1a6c001306230004c10ec001303570004c0024005b04110016c1444005b028f0016c0e24005b07730016c0fac005b057f0016c1d0c005b020b022d40026003e0009823b800260c1200098001800260e5e000983b48002608c6000982308002608ae0009837e800260be200098313800260bea00098317800260bf2000982fe800260c020009837d8002608f60009823c800260c2600098303800260ece000983118002606ae000983088002605a6000983068002608e20009834d8002601b6000980108002608ea00098080800260cb600098015800260eb6000983a9800260e6600098003800260e12000983ac800260f1a000983c880026089a000983be8002608d2000983308002608da000983ab8002608b20009838b800260c06000982ff800260bf600098318800260bee00098314800260be60009830d8002608a6000980168002608b60009828980026006a0009822380026021e000980c980026073a000981aa80026081e0009812c8002609de000981fc800260d7e0009836c8002608ba00098004800f6025a003d80a1800f603c2003d80a8800f603a2003d826f803ba006b046d001ac144c006b001f001ac11dc006b0609001ac000c006b072f001ac0d5c006b075b001ac1da4006b0453001ac1d44006b0611001ac1bc4006b0463001ac11ec006b065b001ac11f4006b0327001ac0fc4006b05d7001ac0e84006b0391001ac0a34006b055b02dd400b6003e002d823b800b60c12002d8001800b60e5e002d83b4800b608c6002d8230800b608ae002d837e800b60be2002d8313800b60bea002d8317800b60bf2002d82fe800b60c02002d837d800b608f6002d823c800b60c26002d8303800b60ece002d8311800b606ae002d8308800b605a6002d834d800b60876002d8238800b60c1a002d8010800b608ea002d8080800b60eb6002d8229800b60ea2002d8378800b60cb6002d8015800b60e66002d83a9800b60c3a002d8003800b60c3e002d8384800b60eb2002d83c6800b60f22002d83ab800b608b2002d838b800b60c06002d82ff800b60bf6002d8318800b60bee002d8314800b60be6002d830d800b60efa002d8234800b60d06002d8202800b60222002d8016800d608fa003583b2800d608be0035804c800d6002a0035801e800d6005e003580a4815ba005b04230016c1134005b04470016c064c005b032b0016c0e74005b02eb0016c0d54005b03fb0016c13ac041d002183ad800860ed2002183048008608a6002183a8800860c220021800f8008608ee002183788008608c60021823d800860cb600218015800860e66002182308008608ae0021837e800860be200218313800860bea00218317800860bf2002182fe800860c02002183a9800860c3a00218003800860c3e00218384800860eb2002180018008608e200218397800860c1a002183c6800860f22002183b3800860df60021823c800860c26002183be8008608d2002183308008608da002183038008608b20021821a8008607ea002181a0800860d820021822d80086006a002181c88008607120021821e8008604ee002181478008608ce0021823280086005a002180c98008600d60021834d800860c460021806d80086009e002182dd800860b96002181a7800860ac60021801081d8a00d700c30035c010c00d5002d800f800b608ee002d8304800b60c22002d8231800b608f6002d83b4800b60cb6002d83ad800b608a6002d83a8800b60de2002d8236800b607ea002d821a800b60006002d8397800b60e66002d8230800b608ae002d837e800b60be2002d8313800b60bea002d8317800b60bf2002d82fe800b60c02002d83a9800b60c3a002d8003800b60c3e002d81a0800b60d82002d822d800b6006a002d81c4800b60722002d813b800b60eb2002d83c6800b6089a002d8016811f200d704370035c111c00d701170035c056c0edd) (ReplayFast.packedGroup 3 0x90016c10dc005b01950016c1514005b039b0016c00f4005b002d001ac0444006b0079001ac0e44006b0389001ac01c4006b043d001ac09dc006b028f001ac11fc006b0467001ac1194006b012b001ac12dc006b006b001ac00d400fb0143003ec145400fb0583003ec071c00fb044300db401e6007a00798016801e6000600798238801e60c1200798306801e600420079823a801e602020079800f801e608ee0079823d801e60e6600798231801e608c20079822b801e60dfa007982f8801e60c4e007982fa801e60c5e007982fc801e60bfa00798300801e60ea6007983ad801e60f1a007983c8801e608da007983b3801e60df6007983b4801e60c4200798241801e607d60742801ec007c007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5fd0001c1804000706fb0001c11ec000707330001c11e4000706130001c1824000704530001c1834000706110001c11b40007077d0001c11a4000706610001c1e340007044d0001c1e44000700030003c1cbc000f04710003c001c001307590004c1c240013002b0004c007c001304770004c196c001306f10004c0084001304750004c04040013) (ReplayFast.packedGroup 1 0x707690001c1d9c0007075b0001c1d4c000707510001c118c000704610001c115c000706fd0001c17c4000706270001c17d40007062f0001c17e40007))))
def a6 : List (Nat × Nat) := [(1,0xb6048010006c010), (53,0x10007903b01b80ce05702780bc052019)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47d0015c117400570205038e4001e0882000780018001e0ece000782318001e08c20007822b8001e0dfa000782f88001e0c4e000782fa8001e0c5e000782fc8001e0bfa000783008001e0df6000783b48001e0c42000783ad8001e0ea60007823d8001e0e660007838b8001e0c06000782ff8001e0bf60007823c8001e0c26000783048001e08a6000782138001e0e5e00078003800ae0852002b8171800ae05ba002b818b800ae08e6002b8377800ae0056002d81c7800b6087a002d8016800d60c660035801a8017606ea005d81b4801760a8a005d830c80176007a005d823e80176040a005d823e80176023a005d821b801760006005d823380176095e005d823d801760e66005d82318017608c2005d822b801760dfa005d82f8801760c4e005d82fa801760c5e005d82fc801760bfa005d8300801760eb6005d83a9801760dde005d802080176094a005d83ab801760ea2005d822c801760e2e005d8301801760bfe005d82fd801760c62005d82fb801760c52005d82f9801760c36005d8389801760296005d802e801a60b6600698222801a606aa00698207801a6049e00698129801a608ca006982f7801a601020069824a801a60002004a802ec053400bb0145002ec101400bb04a3002ec128400bb0019002ec006c00bb0485002ec1b6400bb0055002ec002c00b9003d8223800f60a2a003d82ad80e82006b0003001ac1d6c006b0753001ac118c006b0461001ac115c006b06fd001ac17c4006b0627001ac17d4006b062f001ac17e4006b05fd001ac1804006b047b001ac1ccc006b047f001ac0804006b04b3001ac04ac006b0713001ac071c006b01b7001ac110c006b04e7001ac11f4006b051501d0400b608f6002d8399800b608c6002d8230800b608ae002d837e800b60be2002d8313800b60bea002d8317800b60bf2002d82fe800b60c02002d83ad800b60ea6002d8239800b60dde002d8001800b60ece002d837d800b60ed2002d8310800b60eae002d83a8800b608b2002d838b800b60c06002d82ff800b60bf6002d8318800b60bee002d8314800b60be6002d830d800b608f2002d8309800b60d06002d8330800b6005a00358316800d606da003581ba800d60c320035823f800d601b600358100800d601ea003580a981c4a005b07670016c118c005b04610016c115c005b06fd0016c17c4005b06270016c17d4005b062f0016c17e4005b05fd0016c1804005b06fb0016c1da4005b047b0016c11e4005b06130016c11cc005b06610016c1d44005b07570016c1164005b07330016c1c5c005b06030016c17fc005b05fb0016c18c4005b05f70016c18a4005b05f30016c186c005b06830016c105c005b075b0016c1d4c005b06ef0016c000c005b06210016c01dc005b002d001ac0da4006b0619001ac013c006b00db001ac03d4006b0153001ac03fc006b0713001ac028400dd002d8001800b6095e002d8020800b6086a002d83ad800b60ea6002d8231800b608c2002d822b800b60dfa002d82f8800b60c4e002d82fa800b60c5e002d82fc800b60bfa002d8300800b608f6002d8399800b608fe002d8376800b60402002d823e800b60e26002d828a800b60742002d80e3800b60886059e8015c11cc005706090015c1574005700030015c1294005707690015c1d9c005707570015c1d44005704570015c1164005704610015c118c0057047b0015c1ccc005707170015c180c005705ff0015c17ec005706310015c17dc005706290015c17cc0057061b0015c1bf4005705f10015c189c005705f50015c18bc005705f90015c17f4005706010015c1bec005704790015c184c005704510015c1064005702870015c0a3c0057028d0015c11a4005704650015c119c005706830015c1984005704af0015c1254005700090015c1adc0057004f0015c01340057069b0015c1b64005700430015c031c005700010015c03cc005700fb002540086052e0021827e80d9a001300690004c03f4001300f50004c03cc001300dd0004c036c001306f9034d4001e0006000780208001e0882000782528001e0ece000782318001e08c20007822b8001e0dfa000782f88001e0c4e000782fa8001e0c5e000782fc8001e0bfa000783008001e0df6000783b48001e0c42000783ab8001e0ea20007822c8001e08f6000783998001e0e2e000783018001e0bfe000782fd8001e0c62000782fb8001e0c52000782f98001e0c360007823c8001e0c26000783048001e08a2000781c48001e07220007820c8001e0576000781438001e051e000781468001e08d2000782328001e08ce000782578001e092a000780038002606d20009830c80026009e0009835b80026016e0009807e8002600120021800f800860f020021823980086020200218341800860cc20021806d803d2003f01fb000fc024c0159000983ad800260ea6000982318002608c20009822b800260dfa000982f8800260c4e000982fa800260c5e000982fc800260bfa000983008002608f600098399800260e8a00098377800260f0204728003c119c000f04650003c10f4000f06090003c109c000f072f0003c000c000f00410003c10d4000f04a50003c1da4000f07670003c1d6c000f07570003c1d4c000f04570003c1164000f04610003c118c000f047b0003c1ccc000f07170003c180c000f05ff0003c17ec000f06310003c17dc000f06290003c17cc000f061b0003c1bf4000f05f10003c189c000f05f50003c18bc000f05f90003c17f4000f06010003c1bec000f06050003c11e4000f06130003c181c000f047f0003c0de4000f05bb0003c0804000f012b0003c154c000f06230003c010c000f00070004c0024003f05a7000fc04fc003f0713000fc1894003f0433000fc11cc003f02d10188400260006000981008002608ce0009825780026084e000983048002608a2000980808002601d200098239800260d62000983c580026012600ac8003c1254000f04af0003c1294000f014b0003c0534000f004b0003c1bac000f00010003c002c0db1) (ReplayFast.packedGroup 3 0x35838e800d600320035839b800d6080200358291800d6006a005d818080176060e005d8182801760712005d8162808c2006b0523001ac1104006b0391001ac0e3c006b0303001ac0bfc006b02c50118400b60882002d8147800b60f1e038e8015c1824005700070015c11c4005705930015c11bc005701050015c046c005700030015c0104005704350015c1104005704050015c1d6c005704630015c1184005704570015c1bf4005705f10015c189c005705f50015c18bc005705f90015c17f4005706010015c11ec005707330015c114c0057044b0015c1494005703730015c0e440057038f0015c0c0c005702ff0015c0b140057028f0015c0f04005704650015c156c0057071b0015c00140057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b8220800ae094a002b8202800ae0eb6002b83a9800ae08f6002b8399800ae0e2e002b8301800ae0bfe002b82fd800ae0c62002b82fb800ae08c6002b8230800ae08ae002b837e800ae0be2002b8313800ae0bea002b8317800ae0bf2002b82fe800ae0c02002b8229800ae0dde002b8082800ae00560035823f800d604020035809e800d6028a) (ReplayFast.packedGroup 1 0x2b8304800ae000e002b8238800ae0b26002b8237800ae005a002b8232800ae000a002b808d800ae0006002b8020800ae086a))))
def a7 : List (Nat × Nat) := [(3,0x8003c41dc0e806082d812006102680d8032010), (4,0x3ab1c0c25a0ce05401b80c805e028013c09a04802280c0052024011004802000e), (15,0x14003f818408203c01c00c005e020), (16,0x3e81dc0ec07582f81780bb055022c0d403a), (21,0x8003c41dc0e806082d812006102780d8032010), (22,0x4001e20ee07403341820b6054824006c010), (30,0x2000fd07c83a01b00c1)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f9003cc17f400f30601003cc1bec00f30621003cc11e400f30613003cc103400f302c5003cc091c00f306b5003cc117400f3054f003cc0dd400f304b1003cc186400f30467003cc01dc00f3004f003cc02b400f300b90037401a60646003c8032c000c00cb01f50032c07bc00cb047d0032c11fc00cb0323001e4017608c6005d83b48017608f6005d82e1801760902005d80038017608ea005d80018017600ba006580fa8019603de0065823e8019608fe006582ad801960a4a0065819b815c200bb0609002ec164c00bb046f002ec0c6400bb0003002ec118c00bb0769002ec11ec00bb05c3002ec120400bb0093002ec1ccc00bb0461002ec115c00bb06fd002ec17c400bb0627002ec17d400bb062f002ec17e400bb05fd002ec180400bb0753002ec1d6c00bb065b002ec11cc00bb0791002ec1d4400bb0757002ec116400bb0717002ec180c00bb05ff002ec17ec00bb0631002ec17dc00bb0629002ec17cc00bb061b002ec1a0c00bb043f002ec105c00bb04a5002ec1d9c00bb06fb002ec188400bb0479002ec184c00bb005d0032c019400d3069b0034c186400d300bf0034c0dac00d300f30034c1ad400d301df0034c03fc00d304190034c073400d304db0036401960006006582528019600ba00658304801960b260065823780196063200658231801960ed20065823d801960b8600658240801960126006583998019608c20065822b801960dfa006582f8801960c4e006582fa801960c5e006582fc801960bfa00658300801960ea6006583ad801960cb600658239801960f22006583a8801960eae0065822c801960e2e00658301801960bfe006582fd801960c62006582fb801960c52006582f9801960c360065834180196087e0065820b8019608a200658034801960d6a0065820c80196051e006581468019608ca0065823380196000a006580278019600ca00798037801e601960079807f803ca00d300030034c118c00d307690034c11ec00d305c30034c120400d300930034c1d4400d307570034c115c00d304590034c118400d307330034c1c5c00d306030034c17fc00d305fb0034c18c400d305f70034c18a400d305f30034c186c00d3065b0034c11cc00d306830034c10fc00d304170034c10f400d303770034c0dcc00d304670034c11fc00d304af0034c01dc00d3004f0034c06a400d305650037401760c12005d82c98017608de005d818c801760006005d8231801760ed2005d823d801760b86005d8240801760126005d83a8801760eae005d822b8017608b2005d8230801760e66005d838b801760c06005d82ff801760bf6005d8318801760bee005d8314801760be6005d830d801760cb6005d8239801760d06005d821f80176082e005d822880176019a005d80678017600ba00698032801a60d6a0069821e801a606ee006981b9801a608ce0069823f801a6095e0069803b801a6009e006980d4801a60aca006e8032c000c00cb04630032c1da400cb047b0032c170c00cb04810032c024c00cb07510032c1d5c00cb04570032c116400cb04610032c1ccc00cb07170032c180c00cb05ff0032c17ec00cb06310032c17dc00cb06290032c17cc00cb061b0032c196c00cb04730032c1a0c00cb043f0032c105c00cb04190032c0a3c00cb028d0032c119400cb04670032c125400cb004f0032c011c00cb00750037401760c12005d8228801760b26005d823780176019e005d8066801760632005d80018017608c6005d83b48017608f6005d82e1801760902005d8049801760ea2005d83ab8017608ae005d822c8017608c2005d8399801760e2e005d8301801760bfe005d82fd801760c62005d82fb801760c52005d82f9801760c36005d832d8017608e6005d834180176087e005d820b801760ece005d837e801760be2005d8313801760bea005d8317801760bf2005d82fe801760c02005d837d801760c42005d823c801760c26005d834d801760c32005d81b5801760d6a005d820c80176051e005d81468017608ca005d823380176092a005d802180176008e005d803a801b2006b0791001ac1bec006b01e1001ac054c006b01cd001ac073c006b0035002ec032400bb00f1002ec133400bb04e3002ec1c2400bb0195034d400d602a600358357800d601ea0035827181a6a000f00030003c1da4000f07670003c1d6c000f07570003c1d4c000f07510003c115c000f04590003c1184000f04630003c11ec000f07330003c1c5c000f06030003c17fc000f05fb0003c18c4000f05f70003c18a4000f05f30003c186c000f06fd0003c17c4000f06270003c17d4000f062f0003c17e4000f05fd0003c1804000f06fb0003c11e4000f06130003c1824000f04350003c0104000f0007001ac10fc006b065b001ac170c006b0473001ac1204006b06ef001ac07ec006b002b001ac11a4006b0683001ac024c006b0035002ec11c400bb0593002ec11bc00bb011b002ec041400bb0651002ec078400bb0153002ec073c00bb00f5002ec138c00bb06af034d400d603f600358377800d60df600358080800d6003207128015c0e040057038302a24006602a6001983418006601260019807a800660d5e0019806d81a6a000f00030003c0104000f04410003c1294000f04050003c1d9c000f04630003c1184000f04570003c1bf4000f05f10003c189c000f05f50003c18bc000f05f90003c17f4000f06010003c1bec000f07690003c1884000f075b0003c1d44000f047b0003c1ccc000f07170003c180c000f05ff0003c17ec000f06310003c17dc000f04790003c184c000f06090003c114c000f0007000cc11c400330593000cc11bc0033011b000cc00b400330465000cc00140033002b000cc11cc003306f1000cc167400330389000cc0e4400330789000cc11fc00330419000cc0b1400330287000cc0b040033043d000cc0c1c00330305000cc0dac00330467000cc12cc00330469000cc186400330495000cc013c00330061000cc019400330019001ac1764006b0401001ac08c40e6d) (ReplayFast.packedGroup 3 0x7d8231801f608c2007d822b801f60dfa007d82f8801f60c4e007d82fa801f60c5e007d82fc801f60bfa007d8300801f60ea6007d83ad801f60c3a007d823d801f60e66007d822c801f6069a007d81a5801f60e3e007d8218801f60a76007d819d801f608be007d830f801f608ba007d801d801f60046007d8329801f6006e0664803cc000c00f30463003cc1da400f3047b003cc170c00f30481003cc024c00f30751003cc1d5c00f30457003cc116400f30461003cc1ccc00f30717003cc180c00f305ff003cc17ec00f30631003cc17dc00f30629003cc17cc00f3061b003cc196c00f30473003cc1a0c00f3043f003cc105c00f30767003cc1bf400f305f1003cc189c00f305f5003cc18bc00f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5fd003cc180400f30753003cc1d6c00f3065b003cc11cc00f30791003cc10fc00f304a5003cc181400f30459003cc112c00f30525003cc01a400f3047d003cc01e400fb007d004bc10b4012f031d004bc1894012f052f004bc172c012f0193004bc0d3c012f01cd004bc14fc012f01e5004bc0f14012f044300cd401f60006007d8049801f608ea) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x609003cc017400f3072f003cc019400f3031b003cc000c00f30093003cc1ccc00f30461003cc115c00f306fd003cc17c400f30627003cc17d400f3062f003cc17e400f3) (ReplayFast.packedGroup 0 0x3cc001c00f30475003cc118c00f30769003cc11ec00f305c3003cc120400f3))))))
def a8 : List (Nat × Nat) := [(3,0x2000f1074030416c09003080d8032010), (12,0x75638195502c20ce04202000fe06e03201780a004f026810405e004), (21,0x1e40f1077839015e0a2), (26,0x7563821ac42c20fe06a033810007f03701900a804f024811407c00e), (46,0x8003c41de0e8066830416c09001b00bc032010), (50,0x4001d00e1064830416c09004081fc06c010), (52,0x4001fa0f907403841920c1), (60,0x8003f41e20ef074030416c09001b00bc032010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d8241801760cf6005d83ad801760ea6005d823a801760e8a005d8001801760082005d823f801760966005d8227801760c12005d8228801760256005d83a1801760282005d807380176038e069c8024c11ec009307330024c118c009304610024c115c009306fd0024c17c4009306270024c17d40093062f0024c17e4009305fd0024c1804009304790024c1d9c009306fb0024c1da4009306210024c120c009304410024c001c0093067b0024c1d6c009307530024c0fd4009304750024c1d14009300030024c0104009303f10024c11f40093011d0024c0fac0093047f0024c139c009304b30024c0b0c009302c90024c0b1c0093044f0024c1294009304050024c1c5c009306030024c17fc009305fb0024c18c4009305f70024c184c009306090024c114c009304510024c11bc0093072f0024c1b94009307370024c012400bb038d002ec10f400bb0307002ec0c1400bb036b002ec08c400bb0619002ec100400bb01a9002ec19cc00bb01bd002ec071c0add0049808e80126080a004982298012608a2004982148012606060049817f801260ade004982af801260462004980a2801260802059a8003c1104000f07690003c11ec000f07330003c1c5c000f06030003c17fc000f05fb0003c118c000f04610003c115c000f06fd0003c17c4000f06270003c17d4000f06090003c001c009304750024c012400bb0633002ec0a1c00bb002b002ec0e2400bb031b002ec0c640e5d004980038012608ea00498220801260ece004982318012608c20049822b801260dfa004982f8801260c4e004982fa801260c5e004982fc801260bfa00498300801260df6004983b4801260c420049823d8012608f200498309801260c120049802e80126009200798033801e60e5e00798238801e6063600798034801e607220079823e801e606d20079830c801e607120079823a801e6063600798001801e608b20079823d801e60c1200798228801e6083200798162801e6051e00798146801e608ca00798233801e6095e0079824a801e6009e0079835b801e6016e0079803c801ee069a007b81a7801ee063a05ca803cc000c00f304a5003cc1d6c00f30459003cc11ec00f3071f003cc117c00f3003b003cc024400f300ad003cc07d400f30481003cc0d0c00f3034702974019e08820067818c8019e06e603908024c0174009300070024c11d4009304410024c000c009304a50024c1014009307670024c118c009304610024c115c009306fd0024c17c4009306270024c17d40093062f0024c17e4009305fd0024c1804009306fb0024c1da4009306210024c1d6c009307570024c1d4c009307510024c11640093047b0024c1ccc009307170024c180c009305ff0024c17ec009306310024c17dc009306290024c17cc0093061b0024c1814009304790024c184c009306090024c114c0093047f0024c12cc009300490033c1cbc00cf002d0033c0c6400cf04650033c0e2400cf03910033c1e2400cf007b0033c0b1400cf043d0033c0c1400cf036b0033c119c00cf05990033c1b9c00cf034f0033c186400cf04950033c0c7c00cf05cd0033c10cc00cf071f0033c013c00cf06250033c0d0400cf045f0033c018400cf04730033c00ec00cf065f0033c024400cf00150033c019c005d0049823f8012608ea00498220801260006004983b4801260ece004982318012608c20049822b801260dfa004982f8801260c4e004982fa801260c5e004982fc801260bfa00498300801260df60049823d8012608f200498309801260c0e00498304801260b260049818d801260712004981c8801260832004981628012605760049814780126051a0049821e8012608ca004982338012606f2004982dd80126092a004982a9801260aa2004983118012600ea004980f78012200eb075b003ac116400eb047b003ac120400eb03cd003ac0d0c00eb034702974012608ca0049823a801260006004983ad801260eae004983a9801260ea20049822b8012608b2004982308012608c60049823d801260e660049838b801260c06004982ff801260bf600498318801260bee00498314801260be60049830d801260dfa004982f8801260c4e004982fa801260c5e004982fc801260bfa00498300801260c12004982298012602ee0049804980126009200758239801d600ea00798219801e606220079816f80d3200eb044d003ac182400eb0593003ac11c400eb0475003ac118c00eb0461003ac115c00eb06fd003ac17c400eb0627003ac17d400eb062f003ac17e400eb05fd003ac180400eb0753003ac1d6c00eb061d003ac11ec00eb0733003ac018c00eb007d003ac187c00eb034101a64012602ee0049802180126082e00498341801260f220049833b8012600da0049803a8012200bb0007002ec11d400bb0003002ec129400bb0769002ec1d9c00bb075b002ec1d5c00bb0753002ec1d4400bb0457002ec116400bb0461002ec118c00bb047b002ec1ccc00bb0717002ec180c00bb05ff002ec17ec00bb0631002ec17dc00bb0629002ec17cc00bb061b002ec1bf400bb05f1002ec189c00bb05f5002ec18bc00bb05f9002ec17f400bb0601002ec11e400bb0609002ec114400bb043f002ec196c00bb05c3002ec11cc00bb0481002ec1a0c00bb0791002ec024c00bb005d003cc1cbc00f30471003cc0c6c00f30065003cc01e40133047f004cc01f4013300990050c11f4014305150050c175c014303a30050c0b14014304450050c15240143034d0050c14dc0735009983c880266013200a180e680286032205b8804cc139c01330447004cc1e44013301df004cc079401330097004cc1c2401330117004cc064c03350097806c8025e00c600978073803d200fb0481003ec1d6c00fb0753003ec118c00fb0461003ec115c00fb06fd003ec17c400fb0627003ec17d400fb062f003ec17e400fb05fd003ec180400fb047b003ec1ccc00fb0605003ec10b400fb0323003ec0c7400fb047d003ec189400fb04e7003ec064c00fb019b003ec07940399) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4980828012608f6004983998012608c6004982308012608ae0049837e801260be200498313801260bea00498317801260bf2004982fe801260c02004983ad801260ea600498377801260c1e004983b4801260ece004983a8801260df60049838b801260c06004982ff801260bf60049823c801260c26004983038012608b2004982598012609ce00498053801260b5200498052801260abe004982de80126083e00498319801260832004980ac8012608ca004982c5801260c4600498127816c2000f04410003c000c000f07670003c118c000f04610003c115c000f06fd0003c17c4000f06270003c17d4000f062f0003c17e4000f05fd0003c1804000f06fb0003c1da4000f06210003c120c000f075b0003c1d5c000f07530003c1d44000f04590003c11ec000f07330003c1c5c000f06030003c17fc000f05fb0003c18c4000f05f70003c18a4000f05f30003c186c000f04790003c184c000f06090003c1144000f00070024c113c009303e10024c19ec009303eb0024c0fc4009303f50024c11fc0093047d0024c11d4009304e70024c0474009300410024c0174009304710024c164c0093046f0024c012400f3043f003cc196c00f3002b003cc11cc00f30469003cc1a0c00f30651003cc024c0069005d823d801760e66005d82318017608c2005d822b801760dfa005d82f8801760c4e005d82fa801760c5e005d82fc801760bfa005d83008017608f2005d83b3801760df6005d83b4801760c42) (ReplayFast.packedGroup 0 0x49823a8012600060049810280126088e00498304801260c16))))
def a9 : List (Nat × Nat) := [(3,0x7883a01820b604800d8032010), (36,0x5e02800ee070030016c09003e81e40b004901c00d8040010), (51,0x4001fa0f107703a01c20cd), (58,0x2000fa077038417c0b604801f806c010), (75,0x14e06702000fe07d03701780b604f026811407c00e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6310060c17dc018306290060c17cc0183061b0060c11e4018306130060c1144018303e90060c0e24018303910060c1674018300710060c1064018302770060c10f40183072f0060c11c4018305450060c1864018304670060c0b4c018300db0060c0264018302850060c1194018304950060c02840183067f0060c1e44018300c10062c107c018b00950062c117c018b057b0062c1bdc018b00c50064c1adc019300b70064c1934019300a50064c06cc0193040d0064c1d64019305cb01a74031605a600c5821180316080a00c582098031600aa00c58385803160c2e00c5836c8031604a600c5817c80316000200c58107803160a5e00c5818e80baa0183044d0060c02a4018300b70060c076c018300610060c1394039d00a1823380286013200a18304802860c1e00a180018028608f600a18399802860e2e00a18301802860bfe00a182318028608c200a1822b802860dfa00a182f8802860c4e00a182fa802860c5e00a18240802860f0200a1820f80286055a00a18054802860c5600a1805b8028600a60060804cc18240133060f004cc182c01330003004cc1da401330767004cc1d5c01330751004cc115c01330459004cc118401330463004cc11ec01330733004cc1c5c01330603004cc17fc013305fb004cc18c4013305f7004cc18a4013305f3004cc186c013306fd004cc17c401330627004cc17d40133062f004cc17e4013305fd004cc1804013306fb004cc11e401330613004cc11a401330683004cc19840133004f004cc01f40133041f004cc024c0f01007d8054801f60172006e803cc110400f30003003cc11ec00f30733003cc1c5c00f30603003cc17fc00f305fb003cc18c400f30463003cc118400f30457003cc1bf400f305f1003cc189c00f304af003cc12cc00f3062d003cc11fc00f30375003cc0fa40721004983ad801260ed2004983048012608a6004983a880126000e00498307801260de2004982318012608f60049832d801260c16004982208012600060049825280126080a004983a98012608c20049822b801260dfa004982f8801260c4e004982fa801260c5e004982fc801260bfa00498300801260e660049838b801260c06004982ff801260bf6004983188012608ea00498020801260dde00498024801e608e200798080801e600f2007d8223801f6040a007d808e801f60e26007d80a2801f600fa0099824e80266093e009982578026609660099800d802660b66009983168026608fe009982628026606ea00998384802660722009981c6802660da6009980908026607aa0099820c8026608d2009982d58026601260480803ec11ec00fb0733003ec118c00fb0461003ec115c00fb06fd003ec17c400fb0627003ec17d400fb062f003ec17e400fb05fd003ec180400fb075b003ec1d4c00fb0475003ec000c00fb0609003ec001c00fb060b003ec012400fb0471003ec040400fb0079003ec081400fb0713003ec071c00fb0769003ec114c00fb0751003ec183c00fb06f1003ec196c00fb0441003ec01ec00fb0419003ec0e2400fb038d003ec10f400fb037f003ec11fc00fb04e7003ec04ac0d3900798024801e608e200798304801e60e5e0079823a801e60eb6007983b4801e608a6007983a8801e6000e00798307801e60de200798231801e608f60079832d801e60c1600798220801e60006007983a9801e608c20079822b801e60dfa007982f8801e60c4e007982fa801e60c5e007982fc801e60bfa00798300801e60e660079823e801e600f2007d823f801f607ca007d8038801f60ab6007d81c4801f60722007d82a2801f60832007d813b801f608ce007d8257801f600f6007d80fd801f60902007d83c0801f60726007d8381801f60752007d813c801f60a2e0292803dc040400f70041003dc129400f70713003dc053c01490079823a801e60c1200798003801e60c1600798024801e608e200798080801e608f600798399801e608c600798230801e608ae0079837e801e60be200798313801e60bea00798317801e60bf2007982fe801e60c02007983ad801e60ea600798377801e6000600798020801e60ed200798229801e60ea200798307801e60de20079832d801e6088200798252801e60ece0079837d801e60c420079838b801e60c06007982ff801e60bf60079823c801e60c260079822c801e6089600798100801e6096600798095801e6027e00798374801e6029e007980e3801e6083e007982d4801e6014a00798319801e60832007982c5801e60cb2007981c4801e60dba0079821e801e607b6007982aa801e6037200798240801e6035206188024c11d4009304630024c11ec009307690024c1824009300070024c183c0093065b0024c000c00930049003cc11f400f3005d003cc11fc00f304b3003cc080400f30609003cc164c00f3046f003cc11ec00f30733003cc182c00f30463003cc118400f30457003cc1bf400f305f1003cc189c00f305f5003cc18bc00f305f9003cc17f400f30601003cc1d6c00f30753003cc11d400f306ef003cc000c00f30041003cc1da400f30453003cc1d4400f3060f003cc1bc400f3065b003cc129400f30717003cc180c00f305ff003cc17ec00f30459003cc16d400f3014f003cc029c00f305a9003cc029400f3041f003cc18cc00f30419003cc162c00f30659003cc16c400f30377003cc1dc400f30467003cc020408c9005d82208017607ca059c8024c11d4009306090024c001c0093060b0024c164c0093046f0024c04140093011b0024c11ec009307330024c118c009304610024c115c009306fd0024c17c4009306270024c17d40093062f0024c17e4009305fd0024c18040093075b0024c1d4c009306ef0024c000c009300410024c1da4009304530024c1d440093060f0024c1bc40093065b0024c1104009304a50024c1014009304510024c111c009302050024c16d40093014f0024c0514009301a50024c012400bb047f002ec0dcc00bb038d002ec106400bb00a5002ec127400bb049f002ec166c0abd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc9821d8032608c600c9823d803260ed200c9830480326000e00c98307803260cb600c983ad8032608a600c983a8803260de200c980248032600f200c98305803260ece00c983a98032608c200c9822b803260dfa00c982f8803260c4e00c982fa803260c5e00c982fc803260bfa00c98300803260df600c983998032608f200c9830980326019200cb81ef8032e07de00cb82408032e08fa00cb833f8032e0f2200cb80d48032e09ce00cb834b8032e03a200cb80de8032e032600cb83278032e01c207088064c03040193047f0064c05b40193043b0064c1054019304630064c11ec019307690064c1824019300070064c183c0193065b0064c1d6c019304530064c1d44019306f10064c0124019300790064c1104019300030064c1294019304050064c1164019303910064c0de4019305930064c03140193040d0064c0294019300b70064c070c019300610064c1284019301bd0064c1124019301a9003a40316060a00c5821a803160b1e00c582cc803160b9a06e68060c118c0183047b0060c1da4018306090060c001c0183060f0060c196c0183075b0060c114c018307510060c1bc4018300490060c01e4018304350060c182c018304410060c000c018304a50060c1d9c018304610060c115c018306fd0060c17c4018306270060c17d40183062f0060c17e4018305fd0060c1804018306fb0060c1884018307570060c1d4c018304590060c1ccc018307170060c180c018305ff0060c17ec0183) (ReplayFast.packedGroup 0 0x326018200c9823f8032602da))))
def a10 : List (Nat × Nat) := [(36,0x7883a01c00b604800d8032010), (46,0x3f41f20f107703a019e0cd), (60,0x1e20ee07403841a00b604800f406c010), (61,0x7043588350180080030815009e04d02080f0060019), (62,0x6002b810006e02080f807803801800bc05400e), (76,0x2000fd06002d815c09004001ac07803801b00c005a010), (80,0x8003f41800b6056024010007e03601ac07803801b00c0048010), (96,0xfd07883a016c09004000d8032010), (98,0x10007903b41c20d4068033c19a0c80628280130092), (100,0xf107402f816c09004001ac06c03001680a8032010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1782fe8005e0c020017837d8005e0c42001783ab8005e0ea60017822c8005e0e660017838b8005e0c06001782ff8005e0bf6001783188005e0bee001783148005e0be60017830d8005e08f2001783098005e08ba001780668005e09260017830c8005e0052001782388005e0b26001782378005e0bda0017800a8005e002e005180d681c22001704190005c000c001704a50005c118c0017047b0005c1da4001706090005c001c0017060f0005c196c0017075b0005c114c001707510005c1bc4001700490005c01e40017004b0005c02a4001701c30005c0684001700b70005c02bc001700b10005c03040017047f0005c1014001707670005c1184001704570005c1bf4001705f10005c189c001705f50005c18bc001705f90005c17f4001706010005c1bec001706210005c1d5c001707530005c1164001707330005c1c5c001706030005c17fc001705fb0005c18c4001705f70005c18a4001705f30005c186c001704790005c184c0017000b0028c103400a302430028c117400a300cd0028c124c00a306190028c00a400a304710028c164c00a3046f0028c17b400a300170028c06a400a304e50028c06bc00a304810028c032400a302af02354005e02da0017820a8005e037e001780de8005e0252001782508005e0e12001780308005e002e0051802a81b62001704190005c000c001704a50005c118c0017047b0005c1da4001706090005c001c0017060f0005c196c0017075b0005c114c001707510005c1bc4001700490005c01e40017004b0005c02a4001701c30005c02ec001700b70005c0304001704050005c002c00a3045d0028c00fc00a304050028c182400a300070028c183c00a300490028c118c00a3047b0028c1da400a3065b0028c1d6c00a304530028c1d4400a306f10028c01e400a300c10028c106400a3004b0028c000c00a304a50028c02a400a300b70028c02ec00a301c30028c002c00a3045d0028c124c00a304590028c15ec00a307070028c102c00a301a10028c02bc00a300b10028c11fc00a307670028c118400a304570028c1bf400a305f10028c189c00a305f50028c18bc00a305f90028c17f400a306010028c1bec00a306210028c1ccc00a307170028c180c00a305ff0028c11e400a306130028c033400a306190028c00a400a304710028c164c00a3046f0028c17b400a304030028c08ec00a3023f0028c101c00a3022f0028c18ac00a301af0028c014c0e01000b822c8002e0eb6000b823d8002e0af6000b82318002e0ea2000b83838002e082a000b823f8002e0ece000b82308002e08ae000b837e8002e0be2000b83138002e0bea000b83178002e0bf2000b82fe8002e0c02000b837d8002e0ed2000b83108002e0ea6000b830e8002e0eae000b83998002e0e2e000b83018002e0bfe000b82fd8002e0c62000b82fb8002e0c52000b82f98002e0c36000b823c8002e0c26000b83048002e08a6000b80288002e0a8a000b830c8002e02da000b80678002e0ace000b830b8002e05b6000b802a8002e0eba000b80308002e00be000b82508002e001600d380de8034e08e200d380d68034e05de061e8067c102c019f04e90067c0884019f023f0067c100c019f021d0067c1d64019f05350067c06b4019f06cb0067c10c4037d005182bd801460e0e005182058014600a200cf82748033e05f600cf81108033e0eba00cf811f8033e0a7200cf82018087200a300cb0028c15ec00a307070028c102c00a307330028c1c5c00a306030028c17fc00a305670028c185c00a300cf0028c08fc00a304070028c08bc00a302230028c18ac00a3061f0028c014401a701b103804033e0af600cf83838033e043600cf82788033e0a5e00cf817b81d720197057b0065c1c1c0197040b0065c1cac0197023b0065c0884019702230065c159c0197021b02974012e0832004b82318012e08f6004b83b48012e0c12004b80038012e0c1e004b832d8012e0eb6004b82298012e0ea2004b83788012e0092004b803c8012e0006004b82528012e0ece004b82308012e08ae004b837e8012e0be2004b83138012e0bea004b83178012e0bf2004b82fe8012e0c02004b837d8012e0c42004b823c8012e0c26004b822c8012e083e004b80258032e0c3200cb80198032e014a00cb80588032e015e00cb80d08032e019600cf822f8033e0e0e00cf82bd8033e019a00cf81218033e0e5600cf811d8033e044200cf81118033e0ace00cf810d814ba019b00c10066c11fc019b04630066c11ec019b07690066c1824019b00070066c183c019b065b0066c1d6c019b04530066c1d44019b06f10066c0124019b00790066c1104019b00030066c1294019b04050066c1144019b045d0066c124c019b00290066c11c4019b05930066c0dac019b046f0066c0e44019b059b0066c0fbc019b047d0066c139c019b011f00cc400a6026200298006800a20197041f0065c000c0197008d0065c02540197046b0065c1204019703bb0065c0f7c00e90033820f800ce0006003383ad800ce0ea20033823d800ce0e660033838b800ce0c06003382ff800ce0bf600338318800ce0bee00338231800ce08b20033822b800ce0dfa00338206800ce006600cb801f8032e08be00cb839b8032e0e0e00cb82bd8032e0e5600cb811d8032e044200cb81118032e0ace00cb810d814ba0097041f0025c1064009704630025c11ec009707690025c1824009700070025c183c0097065b0025c1d6c009704530025c1d44009706f10025c0124009700790025c000c009704a50025c1d5c009704570025c1164009704610025c1ccc009707170025c180c009705ff0025c17ec009706310025c17dc009706290025c17cc0097061b0025c1bf4009705f10025c189c009705f50025c0324009704130025c013c009700530025c0154009706330025c11ac009706170025c1b64009702850025c162c0097027b0025c11940097040f0025c1254009700010025c012c019700b50065c02940197040d0065c00cc0197045f0065c08a40e55) (ReplayFast.packedGroup 4 0x51805b80146082a005180608014608fe005183ab8014608ae0051822c8014608c200518399801460e2e00518301801460bfe005182fd801460c62005182fb801460c52005182f9801460c360051837e801460be200518313801460bea005182288014602da0051802880156037e005580de801560942005580308015600b60055820980156009e005580298015600aa005f81fe8017e01d6005f83198017e08d6005f830b8017e08e2005f82c58017e044a005f81798084200a306090028c001c00a3060b0028c1d4400a304570028c116400a304610028c118c00a3047b0028c1ccc00a307170028c180c00a305ff0028c17ec00a306310028c17dc00a306290028c17cc00a3061b0028c1d5c00a3000b0028c117c00a3065f0028c012c00a304190028c030400a3047f0028c1da400a3060f0028c196c00a3075b0028c114c00a306f10028c012400a300790028c000c00a304a50028c06a400a304e50028c06bc00a304e10028c120400a300c90028c11ac00a302ad0028c01f408d1001780018005e00160017822f8005e00760017820c8005e094a001782318005e08f6001783b48005e0c12001780038005e0c1e0017832d8005e0eb6001782298005e0ea2001783788005e00920017803c8005e0096001780548005e0386001780d08005e016e001780578005e0162001780608005e08fe001782028005e0ece001782308005e08ae0017837e8005e0be2001783138005e0bea001783178005e0bf2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5182318014608f6005183b4801460c1200518003801460c1e0051832d801460eb600518229801460ea2005183788014600920051803c80146009600518054801460386) (ReplayFast.packedGroup 0 0x17800b8014608320051800180146094a))))
def a11 : List (Nat × Nat) := [(5,0x3c41d00b6058827c12008001b00b4032010), (11,0x3c41d00b6058824010006b01b00b4032010), (20,0x11c04e01f409a03c016808003a014), (25,0x6782d812003f01b0084032010), (37,0x3c41d00b6058824010003f01b00b4032010), (101,0x1e40d406782f81440a004f8274124084)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x471002ac0c8c00ab034d002ac174400ab040d002ac175400ab00ab002ac117400ab00b1002ac124c005100518307801460b820051822680146087a0051825280146080a00518399801460e2e00518301801460bfe00518229801460a8a0051830c8014606f2005181c9801460b26005181e880146018a0051822480146053a00518206801460c56005180558014600a60051805b8014601760051803080146092e00868026c1134009b07690026c118c009b047b0026c0f2c009b00750026c0e4c009b055102a24010e089e004380018010e0ed2004382318010e08f60043820f8010e0136004382408010e0f02004383ba8010e00ea0043823f8010e0aa2004380fe8010e0a8a004381c9811f2001700490005c1d6c001707690005c1824001704530005c1d44001700070005c183c001706f10005c118c0017047b0005c196c001704410005c000c001704a50005c1ccc001707170005c180c001705ff0005c17ec001706310005c1184001704570005c1bf4001705f10005c189c001705f50005c1164001700c10005c002c0087062d0021c00740087041f0021c010c009b03890026c0f7c009b04810026c024c009b008f0026c18cc009b046b0026c162c009b0263013e4010e0882004380018010e04ee004381418010e0722004382348010e07be0043804981202003b047f000ec118c003b047b000ec1da4003b0609000ec183c003b065b000ec1d6c003b0453000ec1d44003b06f1000ec01e4003b060b000ec1104003b0003000ec1d9c003b0757000ec1d4c003b0457000ec1164003b0461000ec1ccc003b0717000ec180c003b05ff000ec17ec003b0631000ec17dc003b0629000ec17cc003b061b000ec1bf4003b05f1000ec189c003b05f5000ec18bc003b05f9000ec17f4003b0601000ec1bec003b0479000ec184c003b001d0021c1064008702770021c0a0c0087028b0021c02a4008703910021c11a4008704650021c076c008703df0021c0fbc008706830021c1984008704810021c11f4008707110021c1e440087004302dc4007608fe001d803c800760882001d83b38007608c6001d82308007608ae001d837e800760be2001d8313800760bea001d8317800760bf2001d82fe800760c02001d837d800760ed2001d8310800760eb6001d83a98007608f6001d83998007608f2001d8309800760712001d81c68007607be001d81f780076087a001d81b6800760902001d823e800760a8a001d830c800760cfe001d83c88007609ce001d821b800760352001d82dc8007603ce01bc8005c03040017047f0005c118c0017047b0005c1da4001706090005c001c0017060f0005c196c0017075b0005c114c001707510005c1bc4001700490005c01e40017060b0005c1104001700030005c1294001707670005c1d4c001704610005c115c001706fd0005c17c4001706270005c17d40017062f0005c17e4001705fd0005c1804001706fb0005c1ccc001707170005c180c001705ff0005c17ec001704790005c184c001706070005c1164001704150005c002c003b0389000ec0e34003b03df000ec0fbc003b043d000ec1204003b047d000ec19fc003b0791000ec139c003b001d0026c01dc009b00810026c18cc009b04650026c162c009b004b0026c107c009b004d0028c093c00a305450028c188c00a3036b0028c064400a304710028c073400a300630028c079400a307090028c045c0335004d820f8013608b2004d8231801360c12004d8307801360ea2004d823d801360e66004d838b801360c06004d82ff801360bf6004d82308013608ae004d837e801360be2004d8313801360bea004d8319801360b16004d83b4801360eb6004d82298013604fe004d82ed801360dbe004d82c4801360dc2004d8159801360a8a004d83b98013605e6004d827d801360af6004d818281b8a0097077102d84007608fe001d82738007608f6001d83998007608c6001d82308007608ae001d837e800760be2001d8313800760bea001d8317800760bf2001d82fe800760c02001d83a9800760eb6001d8304800760c16001d8240800760f22001d83b4800760ece001d823c800760c26001d837d800760cfe001d821e800760c1e001d800180076094a001d8310800760ea2001d838b800760c06001d82ff800760bf6001d822c80076003a004b80d48012e037a004b80e18012e014a004b8019802a2003b0609000ec183c003b062f000ec17e4003b05fd000ec1804003b06fb000ec1a6c003b0619000ec0644003b0555000ec005c003b041f000ec024c003b0633000ec162c04f9001780548005e03b601cc8005c1054001700c10005c11fc001704630005c11ec001707690005c1824001700070005c183c0017065b0005c1d6c001704530005c1d44001706f10005c0124001700790005c182c001700030005c1294001704050005c1d9c001707570005c115c001704590005c1184001707330005c1c5c001706030005c17fc001705fb0005c18c4001705f70005c18a4001705f30005c186c001706fd0005c17c4001706270005c17d40017062f0005c17e4001705fd0005c1804001706fb0005c11e4001706130005c1144001704190005c012c001700a90005c02bc001700b50005c02dc001701c30005c002c002f045f000bc00ec002f065f000bc005c003b069b000ec0134003b0285000ec1194003b0495000ec011c003b046f000ec164c003b0471000ec05cc003b06b7000ec016c003b00eb000ec1224003b01b7000ec1b64003b04a3000ec004c003b0001000e401360c12004d8305801360006004d83b4801360ece004d83ab8013608ae004d822c8013608c2004d82318013608f6004d8399801360e2e004d8301801360bfe004d82fd801360c62004d82fb801360c52004d82f9801360c36004d837e801360be2004d8313801360bea004d8317801360bf2004d82fe801360c02004d837d8013608f2004d83098013608d2004d8330801360e22004d80228013600fa004d802681b62008f00050023c0574008d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4f80248013e0016004f83ad8013e08a6004f83a88013e0de2004f82208013e089e004f81c88013e0086004f81c48013e04ee004f821e8013e0832004f803c8013e086a004f83058013e0006004f82528013e080a004f83b38013e08c2004f822b8013e0dfa004f82f88013e0c4e004f82fa8013e0c5e004f82fc8013e0bfa004f83008013e0df6004f83108013e0eae004f83a98013e08b2004f83998013e0e2e004f83018013e0bfe004f82fd8013e0c62004f82fb8013e0c52004f82f98013e0c36004f83028013e08f2004f83098013e089a004f82e08013e00a2004f82ce8013e00e2004f83c08013e0e5e004f82388013e0a8a004f830c8013e00aa004f81a98013e069e004f818e8013e081a004f83128013e0156004f80598013e016e004f80278016e0486005b822f8016e0cbe005b800a8016e026e002e8027c1034009f04670027c1174009f02490027c0034009f02b10027c1bcc009f004f023440156089a005582e580156077e005581cc80f4200a3047b0028c182400a3060f0028c116400a3075b0028c170400a304630028c1da400a3065b0028c010c00a304670028c113c00a304350028c114c00a307510028c1bc400a300030028c129400a307670028c118400a304570028c1bf400a305f10028c189c00a305f50028c18bc00a305f90028c17f400a306010028c1bec00a306210028c11e400a306130028c11fc00a301fd0028c11f400a3004d0028c014400ab036b002ac1cbc00ab) (ReplayFast.packedGroup 0 0x13e0c12004f80038013e0c1e004f82318013e08f6004f83b48013e0cb6))))
def a12 : List (Nat × Nat) := [(5,0x7883a016c09004000d8032010), (11,0x7f030010007f03b01b80bc04101f00f0070030), (14,0xfc07883a01c20c005b02b412008001f00e006c010), (33,0x1dc0ed070833c16c09004080fc06c010), (35,0x128054019c09203801800a4048019), (37,0x3c81dc0e405f02c015e0a9051024811c084), (38,0x8003fc1f20ee07683841bc0be05b024006c010), (39,0x7f83c41d00b604800d8032010), (42,0x4001fe0fd07903b81da0e707083781ba092)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x419003cc01fc00f30083003cc021400f3005f003cc18cc00f3062d003cc119400f30625003cc14bc00f30501003cc093c00f30115003cc0cbc00f30261003cc0d4c00f305170194401de0c1200778305801de0e7600778307801de0ed20077823d801de08f200778309801de08c600778230801de08ae0077837e801de0be200778313801de0bea00778317801de0bf2007782fe801de0c020077837d801de08ee007783b3801de0d2a00778001801de03f200778252801de0d9a007780bc801de0066007780c38029200bf0769002fc11ec00bf0463002fc151400bf02d7002fc014400bf0459002fc1d6c00bf000d002fc10d400bf0003002fc1d9c00bf0461002fc115c00bf06fd002fc17c400bf0627002fc17d400bf062f002fc17e400bf05fd002fc180400bf06fb002fc188400bf0751002fc1ccc00bf0717002fc180c00bf05ff002fc17ec00bf0479002fc184c00bf0609002fc114c00bf007f002fc021400bf0633002fc119400bf058d002fc1bdc00bf024f002fc0bf400bf075f002fc14cc06a5004980018012608fe00498259801260c12004983078012600a20049823d8012608b2004983ad80126001a004980038012608ee004983978012608e2004980248017e00b6005f82978017e063a05d08024c18240093060b0024c1cec0093060f0024c1da40093047b0024c11e4009306130024c118c009304610024c115c009306fd0024c17c4009306270024c17d40093062f0024c17e4009305fd0024c1804009306fb0024c11dc009307670024c1a54009300030024c07e4009304a50024c1b340093003300244016e05a6005b80018016e0ed2005b83a88016e08f6005b83998016e0e2e005b83018016e0bfe005b82fd8016e0c62005b82318016e08c2005b822b8016e0dfa005b82f88016e0c4e005b82fa8016e08b2005b820c8016e00fe005b80418016e010a005b83198016e0c5a005b82328016e0dee005b82808016e049e005b817c8016e0d1e025e8028c182400a303130028c0c540e5d000d81a080036068a052e8005c1824001700070005c182c0017073b0005c183c0017047b0005c11e4001706130005c1d9c001704630005c1184001704570005c1bf4001705f10005c189c001705f50005c18bc001705f90005c17f4001706010005c1bec001707690005c1884001706190005c1514001704810005c11dc001700030005c1294001707510005c1ccc001707170005c180c001705ff0005c17ec001706310005c11640017000b0006c10c4001b03370006c172c001b033b0006c11c4001b02d70006c1174001b00db0006c059c001b003f0006c12c4001b00510006c003400b7062d002dc012400b7007f002dc021400b70633002dc119400b7058d002dc1bdc00b706f5002dc13dc0e51004980fc801260d8e004980c380292001b01f90006c020c001b000d0024c1b1c0093018b00774002e0896000b83048002e0c16000b839d8002e0ed2000b823d8002e08c6000b82a28002e086e000b823c8002e0c26000b82308002e08ae000b837e8002e0be2000b83138002e0bea000b83178002e0bf2000b82fe8002e0c02000b837d8002e08ee000b83b38002e0902000b834a8002e0006000b80fc8002e086a000b82528002e0e66000b838b8002e0c06000b82ff8002e0bf6000b83188002e08a2000b81a98002e069e000b82068002e0016004982c9801260092005b80278016e00a2005b82b98016e08ce005b82578016e0106005b80bc8016e030e00a48028c182400a3060b0028c1cec00a307690028c11ec00a304790028c184c00a304630028c118400a304570028c1bf400a305f10028c189c00a305f50028c18bc00a305f90028c17f400a306010028c1bec00a304770028c1d9c00a306950028c000c00a301f90028c1ccc00a307170028c180c00a305ff0028c107400a3051f0028c14a400a3062b0028c119c00a3008f036a4013e0896004f821e8013e0e4a004f81e08013e0a52062c8024c11bc0093042d0024c11ec009307330024c118c009304610024c115c009306fd0024c17c4009306270024c17d40093062f0024c17e4009305fd0024c1804009307530024c1d6c009304810024c1e44009306090024c1cec009307690024c1514009304370024c11e4009306130024c1d9c009306fb0024c1884009306190024c11dc009306950024c000c009301f90024c1294009304050024c1c5c009306030024c17fc009305fb0024c18c4009304510024c142c0093050f0024c110c0093055b0024c11f4009303290024c057c009307590024c0664009301b30024c0794009301a70024c073c0093017b0024c1604009300930024c023c0093043d0024c1c94009304190024c18cc0093046b0024c18b400930263013a4002e085a000b823d8002e0e66000b82318002e08c2000b822b8002e0dfa000b82f88002e0c4e000b82fa8002e0c5e000b82fc8002e0bfa000b83008002e0ea6000b83ad8002e0902000b83048002e0c16000b83c88002e08f2000b83098002e0ece000b837d8002e0ed2000b83108002e0c32000b82a28002e08ee000b834a8002e0006000b80fc8002e0e2e000b83018002e0bfe000b83028002e08b2000b82298002e0e5e000b82388002e0646000b81748002e063a000b80b38002e08fa000b83128002e0a5e000b80c98002e0016004980248013e0a1e004f82838013e0886004f82ba8013e034e004f83638013e0832004f80428013e0cfa04648024c112c009303c50024c0f1c0093052901bd4002e0892000b81db8002e03a2000b83158002e03b6000b82568002e011e00a68003c000c000f07690003c1d6c000f07510003c118c000f04590003c11ec000f06090003c114c000f04410003c001c0017060f0005c196c001706f10005c0124001704350005c002c009f044f0027c013c00a304810028c07bc00a301f50028c11fc00a3047d0028c167400a300710028c156c00a3072f0028c151400a303230028c0eac00a303970028c14bc00a305cb0028c0d0406a5) (ReplayFast.packedGroup 3 0x4982fd8012608c6004982308012608ae0049837e801260be200498313801260bea0049803f8012600be00498319801260a5e004982c5801260b1a0049817780c320017047b0005c11e4001706130005c1d9c001704630005c1184001704570005c1bf4001705f10005c189c001705f50005c18bc001705f90005c17f4001706010005c1bec001707690005c1884001706190005c1514001704810005c10d4001700070005c11dc001704050005c000c0017075b0005c1d4c001707330005c1c5c001706030005c17fc001705fb0005c18c4001706050005c1164001706090005c183c0017000d0005c01440017000b0024c11fc009304b30024c059400930049003cc164c00f3046f003cc01dc00f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5fd002fc180400bf047b002fc1ccc00bf0605002fc116400bf0625002fc14bc00bf058f002fc103400bf0245002fc091c00bf045f002fc117400bf0095002fc005400bf0493002fc12c400bf00ad002fc02bc0bd9004980288012608f60049822c801260eb600498006801260006004983b4801260ea200498399801260e2e00498301801260bfe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x51002fc10d400bf0003002fc129400bf0405002fc1d6c00bf0753002fc118c00bf0461002fc115c00bf06fd002fc17c400bf0627002fc17d400bf062f002fc17e400bf) (ReplayFast.packedGroup 0 0x2fc182400bf0593002fc11bc00bf))))))
def a13 : List (Nat × Nat) := [(3,0x3c41d00b604800d8032010), (5,0x4001fc0ea07403841800b604800d8032010), (6,0x1e40e106f835019e092), (36,0x10007503a01c20cf06682d812007102700d8062010), (39,0x3ab1c0cbf45d108003f41e80dc03881b40cc045), (40,0x3841a20cf05b024006c010), (45,0xe807383781b60d0067832416c09003880d8062010), (47,0x2000e106b033c19a0c105b024010007f01b00c0032010), (59,0x3c01800b604801fc0d803c01b00c0032010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f5004dc18bc013705f9004dc17f401370601004dc1d4c0137075b004dc120401370473004dc1e4401370609004dc1cec01370479004dc184c01370767004dc1bec01370769004dc188401370619004dc11dc01370695004dc000c013701f9004dc187401370757004dc1d4401370459004dc1c5c01370603004dc17fc013705fb004dc18c4013705f7004dc18a4013705f3004dc186c01370179004dc078c0137018d004dc026c015707090055c187c015700bd0055c03cc015700f70055c0ffc015706830055c197c015704e30055c0394015706330055c117c015701d10055c185c015702a50055c0914015704c50055c08ac0e19009b80708026e036600868024c11ec009307330024c118c009304610024c115c009306fd0024c17c4009306270024c17d40093062f0024c17e4009305fd0024c1804009307530024c1d6c009304810024c11cc009307910024c11e4009306130024c1d9c009306fb0024c1da4009306210024c1864009306950024c000c009301f90024c1d5c009304590024c1c5c009306030024c17fc009305fb0024c18c4009305f70024c18a4009305f30024c186c009304270024c036c009301670024c0124013706c7004dc1d64013701b300434020600060081823d802060e660081838b802060c06008182ff802060bf6008183188020608c6008182308020608ae0081837e802060be20081831380206010600818040818b2010f018d0043c192c010f00f70043c03d4010f04870043c122c0db1008180018020608f600818399802060e2e00818301802060bfe008182fd8020608c6008182308020608ae0081837e802060be200818313802060bea0081820c8020600fe00818042802060c6600818232802060a220081828080206049e02608024c11c4009301670024c11cc009300db0024c18240093072f0024c11ec009307330024c118c009304610024c115c009306fd0024c17c4009306270024c17d40093062f0024c17e4009305fd0024c1804009307530024c1d6c009304810024c1e44009307690024c11e4009306130024c1bec009307670024c1a54009300030024c07e4009304350024c1294009306050024c1164009306250024c14bc0093005b0024c1c7c009302450024c0124010302ed0040c0d44010304310040c0cc40103047f0040c12cc010301a90040c06e4010301e70040c0714010301d10040c130c01ed005b823d8016e0e66005b82318016e08c2005b822b8016e0dfa005b82f88016e0c4e005b82fa8016e0c5e005b82fc8016e0bfa005b83008016e0ea6005b83ad8016e0902005b82398016e0f22005b80018016e0ece005b83ab8016e0ea2005b822c8016e0e2e005b83018016e0bfe005b82fd8016e0c62005b82fb8016e0c52005b82f98016e0c36005b823c8016e08be005b801d8016e012a005b832f8016e002a005b835e800ba0093075b0024c11640093047b0024c14bc009307330024c1814009304630024c1184009304570024c1bf4009305f10024c189c009305f50024c18bc009305f90024c17f4009306010024c1d4c009306250024c11c4009306090024c1cbc009307690024c11e4009306130024c1bec009307670024c1a54009300030024c07e4009304350024c1c7c009302450024c0d3c0093034d0024c0cc40093042d0024c0c8c0093047f0024c11f40093019300394006e0016001b823d8006e08f2001b83098006e0ece001b82318006e08c2001b822b8006e0dfa001b82f88006e0c4e001b82fa8006e0c5e001b82fc8006e0bfa001b83008006e0df6001b83b48006e0c42001b830c8006e0a8a001b80038006e08ee001b82408006e0d2a001b80018006e03f2001b821a8006e0eb6001b83a88006e08b2001b83048006e08a6001b82288006e08aa001b80068006e00a2001b80248006e0e5e001b82388006e05a6001b80b38006e0102001b82978006e00b6001b800d8021e08be008783838021e048a008781878021e0a7a034e800dc1d6c00370459000dc11ec0037052f000dc1ccc00370605000dc118c00370461000dc115c003706fd000dc17c400370627000dc17d40037062f000dc17e4003705fd000dc180400370753000dc189400370481000dc000c003704a5000dc101400370717000dc180c003705ff000dc17ec00370631000dc17dc0037003b000dc025400370015000dc04e400370087000dc15a4003701cf000dc1274003706d7000dc074c00370737000dc006c0137042d02ea4021e08f6008783998021e0c0a008782318021e08c20087822b8021e0dfa008782f88021e0c4e008782fa8021e0c5e008782fc8021e0bfa008783008021e0ea6008783ad8021e0c4a0087809c8021e00060087804a8021e086a0087822c8021e09c6008780d48021e09ca008783b18021e08fe008782e580d4a010304810040c10d4010300030040c1d4c010304630040c1184010304570040c1bf4010305f10040c189c010305f50040c18bc010305f90040c17f4010306010040c11ec010307330040c14b4010307590040c0c74010300df0040c06cc0103034d0040c0d4c010302450040c091c010304310040c117c0103045d0040c0254010301350040c008c0103063d00e74012600a20049823d8012608b2004983ad80126001a00498001801260016004983048012608a6004982288012608aa0049823c801260c26004983b38012608c6004982308012608ae0049837e801260be200498313801260bea00498317801260bf2004982fe801260c020049837d801260ed200498310801260c32004982a280126000e0049823b8012609020049834a8012603f200498252801260ea6004983a8801260e660049838b801260c06004982ff801260bf600498318801260bee004980248020600be008183ac8020605ae008180d98020600f20081822f80206012a0081809a802060076008182b480206083a00818257802060dae00818259802060c5a0081839b802060e32047e803cc10d400f30707003cc091400f3030f003cc0bf4069d) (ReplayFast.packedGroup 4 0xdc18240037060f000dc06340037017f000dc000c00370463000dc118400370457000dc1bf4003705f1000dc189c003705f5000dc18bc003705f9000dc17f400370601000dc1d4c0037075b000dc187400370757000dc1d4400370459000dc11ec00370733000dc1c5c00370603000dc17fc003705fb000dc18c4003705f7000dc18a4003705f3000dc186c003700f3000dc03dc003703ff000dc1a0c0037065f000dc123400370633000dc117c00370617000dc0a940037071f000dc09140037023d000dc101c00370221000dc08ac0037045d000dc187c0037003f000dc131c0ca5000b83b48002e08f6000b823c8002e0c26000b82318002e08c2000b822b8002e0dfa000b82f88002e0c4e000b82fa8002e0c5e000b82fc8002e0bfa000b83008002e0df6000b80038002e08ee000b83b38002e0902000b834a8002e0006000b80fc8002e094a000b82028002e0c42000b83998002e0e2e000b83018002e0bfe000b82fd8002e0c62000b83048002e08a2000b82a28002e0c32000b821b8002e0016001b800d8012608e60049839d80126010200498024802ae08e200ab82c9802ae08de00ab804d802ae02ca00ab8392802ae08fe00ab8316802ae0a4a00ab819b802ae0ae600ab8221802ae0ab600ab823e802ae02be00ab808f802ae033200ab80d3816020137047b004dc1ccc01370463004dc118401370457004dc1bf4013705f1004dc189c0137))
def a14 : List (Nat × Nat) := [(5,0x2000fe07503a01c20b604800d8032010), (13,0x171070833816c09003701780a004f02300d8032010), (45,0xfe06702d813c09004001b80ae05002680d8032010), (60,0x2000e106f034019e0cd06303141820a204f824810804e), (64,0xe8073830416c09003880d8062010), (67,0x5540b883a819c07a03701b00d605e028013c094004), (77,0x1fc0f0075038419c0c105b026012006c02480d8060010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7530057c1d6c015f04810057c1e44015f07690057c1bec015f04790057c184c015f06070057c1d9c015f05430057c188c015f06950057c000c015f01f90057c078c015f00af0063c0734018f01cf0063c0dbc018f01950063c11fc018f01ab0384403060c1200c1839d803060ed200c1823d8030608f200c183098030608c600c182308030608ae00c1837e803060be200c18313803060bea00c18317803060bf200c182fe803060c0200c1837d8030608ee00c183b380306090200c1834a80306000600c180fc803060e6600c1838b803060c0600c182ff803060bf600c183188030602f200c1803b80306015e00c1825780306096600c183168030606de047e805dc11ec01770733005dc118c01770461005dc115c017706fd005dc17c401770627005dc17d40177062f005dc17e4017705fd005dc180401770753005dc1d6c01770481005dc1e4401770609005dc001c0177073b005dc1da4017706fb005dc11e401770613005dc181c01770767005dc150c01770623005dc11dc01770695005dc000c017701f9005dc1d5c01770751005dc116401770717005dc180c017705ff005dc17ec01770631005dc17dc01770629005dc17cc0177061b005dc18140177060f005dc027c01770179005dc078c0177001b005dc1364017700c7005dc030c017701cd005dc17bc01770625005dc107c01770093005dc02540177008f005dc18cc0177045f005dc11ac0177071f005dc09140177021900124027e0c12009f83078027e0ed2009f823d8027e08f2009f83098027e08c6009f82308027e08ae009f837e8027e0be2009f83138027e0bea009f83178027e0bf2009f82fe8027e0c02009f837d8027e000e009f823b8027e0ece009f82408027e0d2a009f80018027e03f2009f83ad8027e0ea6009f83a88027e0e66009f838b8027e0c06009f82ff8027e0bf6009f83188027e08b2009f820c8027e00fe009f80418027e010a009f804f802ee0c6600bb8316802ee08ca00bb8290802ee04ca00bb8280802ee0a2200bb813a802ee0d7200bb8106802ee04c200bb82a7802ee06de00bb81b8802ee0ace00bb823f802ee08e200bb827a802ee00c600bb83b8802ee0e1200bb81528016a016b0609005ac001c016b073b005ac1da4016b0463005ac1184016b0457005ac1bf4016b05f1005ac189c016b05f5005ac18bc016b05f9005ac17f4016b0601005ac1bec016b047b005ac11e4016b0613005ac181c016b0767005ac002c016b0543005ac188c016b043b005ac11dc016b0481005ac1a54016b0003005ac07e4016b0733005ac1c5c016b0603005ac17fc016b05fb005ac18c4016b043d005ac02ac016b00af005ac02d40177060f005dc02dc01770581005dc10640177007f005dc020c01770085005dc18cc0177062d005dc119401770521005dc099401770501013a402de0ed200b78231802de08c200b7822b802de0dfa00b782f8802de0c4e00b782fa802de0c5e00b782fc802de0bfa00b78300802de0df600b7823d802de08f200b78309802de0c1200b780ab802de0d1600b78237802de08fa00b782c9802de00d200b78238802de02de047e805ac10f4016b047b005ac1ccc016b0463005ac1184016b0457005ac1bf4016b05f1005ac189c016b05f5005ac18bc016b05f9005ac17f4016b0601005ac1d4c016b075b005ac1204016b0791005ac1da4016b06fb005ac11e4016b0613005ac181c016b0767005ac150c016b0623005ac1a54016b0003005ac07e4016b0609005ac114c016b0451005ac1154016b00b1005ac02a4016b0581005ac076c016b0157005ac1344016b046f005ac0224016b0593005ac11fc016b07150238402c6087a00b18001802c60ea200b1823d802c60e6600b1838b802c60c0600b182ff802c60bf600b18318802c608c600b18230802c608ae00b1837e802c60be200b18313802c60bea00b1822c802c6083200b1803f802c6010600b18042802c60c6600b18316802c608ca00b182c5802c6070e00b18132802c60a0200b1813f802c604ea00b18139802c6049a00b18294802c60cc600b1823f802c602de04708057c02ac015f07690057c11ec015f04790057c184c015f04630057c1184015f04570057c1bf4015f05f10057c189c015f05f50057c18bc015f05f90057c17f4015f06010057c1bec015f07670057c1204015f06950057c000c015f01f90057c1294015f07510057c1ccc015f07170057c180c015f05ff0057c17ec015f06310057c1164015f06090057c114c015f04510057c061c015f00490057c1154015f00a90057c1064015f007f0057c020c015f00850057c18cc015f062d0057c1194015f058b0057c0e1c015f02650057c1404015f004b0057c09d4015f041f0057c149c015f06cf0057c00fc08b900ab8001802ae08f600ab8399802ae0e2e00ab8301802ae0bfe00ab82fd802ae0c6200ab82fb802ae08c600ab822b802ae0dfa00ab820e802ae095a00ab8258802ae096600ab8235802ae0e6e00ab823f802ae076a00ab819d80f0a015300030054c1294015300a50054c00cc015100898225802260902008980018022608f600898399802260e2e00898301802260bfe008982fd8022608c6008982308022608ae0089837e802260be200898313802260bea008980e880226039a0089822480226011200ab820f802ae012600ab8235802ae0c6600ab828f802ae04da00ab82bc802ae0a0602988024c078c0093047b0024c1ccc009304630024c1184009304570024c1bf4009305f10024c189c009305f50024c18bc009305f90024c17f4009306010024c1d4c0093075b0024c1204009307910024c1da4009306fb0024c11e4009306130024c181c009307670024c150c009306230024c000c009307170024c180c009305ff0024c17ec009306090024c183c0093001b0024c1364009300c30024c0744009301cd0024c1c24009304490024c02240093041f0024c024c009301ab0024c11ac009306330024c11fc009305190024c09b4009305790024c140c0531) (ReplayFast.packedGroup 4 0x5ac11cc016b0609005ac182c016b0003005ac1d44016b047b005ac1ccc016b0717005ac180c016b05ff005ac17ec016b0631005ac118c016b0461005ac115c016b06fd005ac17c4016b0627005ac17d4016b0459005ac1064016b007f005ac020c016b0085005ac18cc016b062d005ac1194016b058b005ac0e1c016b0265005ac1484016b0501005ac0c34016b0553013a402be0ed200af8231802be08c200af822b802be0dfa00af82f8802be0c4e00af82fa802be0c5e00af82fc802be0bfa00af8300802be0df600af823d802be08f200af8309802be0c0e00af83b3802be001600af82a1802be0c4600af821d802be000e00af823b802be090200af834a802be000600af80fc802be0eb600af83a8802be0e6600af838b802be0c0600af82ff802be0bf600af8318802be08b200af8304802be08a600af8228802be0e7600af805a802be017600af822a802be001a00af8028802be018200af820c802be00fe00af8041802be010a00af8319802be0c5a00af8232802be0b1600af81c3802be04ca00af8280802be009600af813f802be083e00af8126802be0ace00af817d802be0dee00af80578031e02f600c780ab8031e0d1600c782378031e08fa00c781708031e0a2e025a8057c11ec015f07330057c118c015f04610057c115c015f06fd0057c17c4015f06270057c17d4015f062f0057c17e4015f05fd0057c1804015f))
def a15 : List (Nat × Nat) := [(36,0xb884001fc0ec075838419c0b604802000dc05002780d8032010), (68,0x2fc10007f03f41d80eb05b0240100076037017806c010), (79,0xfe07583a019c0b604801b00bc05001b00c4032010), (84,0x50019e0c005b024010003c01b00c0032010), (85,0x10007603ac1c20b604800f406c010), (87,0x2000fe074038416c09002780d8032010), (88,0xeb06782d812007103680d8062010), (90,0x1d60de06802d812007102700d8062010), (91,0x10007403841820b604801c40da06a034819c06c010), (93,0x7f03ac1d00e106702d812006c02780d8032010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f822b8017e0dfa005f82f88017e0c4e005f82fa8017e0c5e005f82fc8017e0bfa005f83008017e0df6005f83b38017e0d2a005f80018017e03f2005f83a88017e08b2005f81ff8017e0e0e005f82c58017e08be005f82348017e0076005f804a8017e00fe005f82d68017e0d22005f805c8017e0d36005f833c801ba008b07690022c11ec008b04790022c184c008b04630022c1184008b04570022c1bf4008b05f10022c189c008b05f50022c18bc008b05f90022c17f4008b06010022c1bec008b07670022c1204008b06950022c000c008b01f90022c1294008b075b0022c1d44008b04590022c1824008b060b0022c11cc008b02bf0022c0fb4008b03f30022c092c008b000d0022c0144008b047f0022c11f4008b04b30022c139c008b0045002fc1c1c00bf058b002fc117c00bf0469002fc00ec00bf0095002fc01fc00bf00ad002fc01b400bf01c3002fc1a6c00bf0165002fc06a403790045823f8011608fa004582738011608e600458001801160902004580fc80116080a004583ad801160ea6004583a88011608c6004582308011608ae0045837e801160be200458313801160bea00458317801160bf2004582fe801160c020045823d801160e660045838b801160c06004582ff801160c0a0045822c80116008a005f802f802be0c4a00af8384802be026a00af822f802be004a00af8065802be0c5600af822e802be007e00af8249819ba00bf0473002fc118c00bf0461002fc115c00bf06fd002fc17c400bf0627002fc17d400bf062f002fc17e400bf05fd002fc180400bf0753002fc1d6c00bf061d002fc11ec00bf0733002fc116400bf04bb002fc10ac00bf0139002fc130400bf061f002fc117c00bf023b002fc1cac00bf021d002fc150400bf04f101874011608fe0045823e8011609ce004583b48011608f60045823c801160c26004582318011608c20045822b801160dfa004582f8801160c4e004582fa801160c5e004582fc801160bfa00458300801160df6004583b38011609020045834a801160006004580fc80116094a00458310801160e660045838b801160c06004582ff801160bf6004580228017e0326005f808b8017e0336005f80f28017e039a005f80e88017e0126005f80d48017e0c66005f806081862008b047f0022c139c008b00030022c12cc008b04730022c07e4008b07670022c118c008b04610022c115c008b06fd0022c17c4008b06270022c17d4008b062f0022c17e4008b05fd0022c1804008b06fb0022c1da4008b06210022c1d6c008b07530022c11ec008b07330022c1814008b04790022c184c008b06250022c1c24008b01ab0022c011400bf005f0057c0c2c015f058d0057c155c015f04690057c1864015f00930057c1774015f01650057c079c0379005f82398017e0ed2005f82318017e08f6005f81848017e05ae005f806381512008b075b0022c118c008b04610022c115c008b06fd0022c17c4008b06270022c17d4008b062f0022c17e4008b05fd0022c1804008b07530022c11ec008b07330022c1c24008b01ab0022c1814008b06250022c11cc008b07690022c11e4008b06130022c1bec008b07670022c1a54008b00030022c1d5c008b07510022c1164008b07170022c180c008b05ff0022c17ec008b06310022c17dc008b06290022c17cc008b061b0022c181c008b030f0022c0c34008b04210022c0b5c008b02d90022c1634008b06230022c17bc008b04690022c0554008b01910022c011400bf0093002fc190c0bb9000b83b48002e08f6000b823c8002e0c26000b82318002e08c2000b822b8002e0dfa000b82f88002e0c4e000b82fa8002e0c5e000b82fc8002e0bfa000b83008002e0df6000b80038002e08ee000b83b38002e0902000b834a8002e0006000b80fc8002e0eb6000b83a98002e0e66000b83028002e0c0e000b822c8002e0c12000b80058017e0a86005f83118017e015e005f83058017e08e6005f80068017e00a2005f805a8017e0182005f82348017e0126005f80558017e00da005f80638017e0192005f82ab8017e03b6005f81878017e00be00cd80e680336088a00cd80ca80336032200cd83128033608fa00cd8298803360a2a03a2802fc014400bf047b002fc116400bf075b002fc003400bf0435002fc182400bf0453002fc033400bf042b002fc04e400bf005f0067c117c019f072f0067c0914019f02df01a640336086a00cd83ad803360ea600cd82318033608c200cd822b803360dfa00cd82f8803360c4e00cd82fa803360c5e00cd82fc803360bfa00cd83008033608f600cd8399803360c0a00cd8312803360e1200cd829880336026a00cd81a680336048a045e8036c000c00db04810036c11a400db00930036c129400db075b0036c1d4c00db07510036c118c00db04610036c115c00db06fd0036c17c400db06270036c17d400db062f0036c17e400db05fd0036c180400db047b0036c1ccc00db04590036c0ffc00db07070036c117c00db003b0036c02b400db00b90036c076c00db006d0066c136c019b01cd0066c04e4019b01350384402ae000600ab823d802ae0e6600ab838b802ae0c0600ab82ff802ae0bf600ab8318802ae08c600ab8230802ae08ae00ab837e802ae0be200ab8313802ae095e00ab8259802ae015600cd83168033606de047e8064c11cc019300510064c11ec019304590064c1d6c0193000d0064c10d4019300030064c1294019307330064c1c5c019306030064c17fc019305fb0064c18c4019305f70064c118c019304570064c1bf4019306090064c114c019300c70064c155c0193054f0064c0c3c019300ab0064c02b40193040d0064c00fc0193034d0064c0d3c019307370064c0b7c0193033903974031e08e600c783a88031e08c600c7822c8031e0c1200c781868031e061600c7817d8031e05e200c782b38031e05aa072e8060c11cc018307510060c118c018304590060c18240183058b0060c0e1c0183030b0060c0c34018302fb0060c0bc4018305670060c0b540e5d) (ReplayFast.packedGroup 3 0x378017800de08fe0037822e800de02620037801b8034e096600d3824981aa2019f00030067c1204019f045f0067c0254019f07690067c11ec019f04790067c184c019f04630067c1184019f04570067c1bf4019f05f10067c189c019f05f50067c18bc019f05f90067c17f4019f06010067c1bec019f04770067c1d9c019f06950067c1d44019f06070067c1164019f04cf0067c188c019f00cd0067c1064019f00850067c1194019f024f0067c012c019f05db01594033603f200cd82d680336030e00cd80ed8033602f200cd826f8073a015f01f90057c105c015f007f0057c16b4015f06910057c02e4015f069b0057c19e400dd005f83b48017e08f6005f823c8017e0c26005f82318017e08c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37801d800de0ed2003783ab800de0ea20037822c800de0c62003782fb800de0c52003782f9800de0c360037820c800de010600378042800de0c5a00378232800de04ca00378280800de00960037813f800de056600378126800de0a36003782b3800de0bde0037813a800de0d7200378333800de0026003781b7800de07fa00378109800de08e2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x37838b800de0c06003782ff800de0bf600378231800de08c20037822b800de0dfa003782f8800de0c4e003782fa800de0c6600378001800de09020037822f800de012a) (ReplayFast.packedGroup 0 0x37823d800de0e66))))))
def a16 : List (Nat × Nat) := [(5,0x10007f03a01c20b604800d8032010), (27,0xfe07703ac1cc0c005b027812008e038817806c031017006402000e), (34,0x2020fe07082d812007102700d8032010), (47,0x67830016c09004781fc0e205e02800d8032010), (54,0x1fc0cf05b02b812008f04001b80ce03c01b00c0032010), (85,0x8003ac1c20b604800f406c010), (87,0xeac70306001fc0e206e03201780a004101f00bc04000e), (96,0xeb06f034016c0af048013806c010), (99,0x1dc0eb06f034016c090047013806c010), (100,0x280100075838416c090047020009c03e01b00c0032010), (102,0xfe07803000fe07103701ac0bc05002080f8060020), (103,0x3f81e00ee06002d815e09e04802380d605e02800d8040010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x182f9800060c36000182298000608a20001822a8000600be0001801b80006000200778069801de081a0077801f801de0e6e00778065801de00ee008f820b8023e0d06008f803f8023e0f26008f806a8023e056a008f83488023e0e4a008f82388023e045e008f828e8023e0c5a008f819c8023e042e0232803bc11ec00ef0459003bc118c00ef0751003bc1d6c00ef0007003bc11dc00ef000b003bc011400ef0037003bc000c00ef04a5003bc182400ef073b003bc1ccc00ef0461003bc115c00ef06fd003bc17c400ef0627003bc17d400ef062f003bc17e400ef05fd003bc180400ef0753003bc120400ef0791003bc114c00ef0451003bc115400ef005f003bc000400ef00d3003bc103400ef0717003bc180c00ef05ff003bc17ec00ef0631003bc17dc00ef003f003bc1cdc00ef00cb003bc1da400ef0479003bc184c00ef06fb003bc1d9c00ef0695003bc07e400ef0607003bc18cc00ef058d003bc0aac00ef062b003bc12b400ef00770047c1a6c011f06230047c06d4011f01cf0047c076c011f01d90047c02a4011f04190047c020c011f00850047c18b4011f04650047c1404011f05270047c093c011f02610047c09fc011f05050047c145c011f04130047c0fdc011f07010047c0cfc011f0407011a401de08f600778399801de0e2e00778301801de0bfe007782fd801de08c600778230801de08ae0077837e801de0be200778313801de0bea00778319801de0ed20077823c801de0c2600778317801de0bf2007782fe801de0c020077837d801de0ece00778240801de0d2a00778001801de03f2007783a8801de0c6200778303801de08b200778304801de08a20077821b801de0a8a0077803b8023e08ca008f80478037e083200df80418037e0c5a00df81328037e0a0200df82938037e04fe00df835c8037e049a00df81098159a011f04ad0047c07e4011f06a70047c005c011f01870047c13440b0100778042801de0e5a00778353801de030e05808000c001c000304770000c002c000300450000c00dc0003040b0000c1204000306090000c1cec0003047b0000c1ccc000304630000c1184000304570000c1bf4000305f10000c189c000305f50000c18bc000305f90000c17f4000306010000c1d4c0003075b0000c1e44000300030000c114c000304510000c11540003005f0000c0144000304590000c0034000307690000c1d44000307170000c180c000305ff0000c17ec0003041f0000c024c0003008f0000c18cc0003046b0000c163400030001003bc10dc00ef0545003bc09b400ef06db003bc195400ef040f003bc095c00ef04eb003bc13cc00ef04ef003bc1bdc00ef023b003bc0bc400ef0349003bc1cbc00ef0423017540006000e0001823b8000609020001830480006001600018022800060e760001823d800060e66000182318000608c20001822b800060dfa000182f8800060c4e000182fa800060c5e000182fc800060bfa00018300800060ea6000183ad800060f22000180018000608a6000182288000608aa0001802f80006083e0001838b800060c06000182ff800060bf600018049800060c66000183b4800060b1a0001806d80006011e0001823580006006e000183b3800060ea20001837d8000608f200018309800060c0e0001822c800060c460001806e80006000200778140801de08ce00778257801de0e4a00768000c001c000304770000c118c0003047b0000c1da40003058d0000c036c0003040b0000c0144000304590000c1d6c0003000d0000c1014000307570000c1d44000304570000c1184000307330000c1c5c000306030000c17fc000305fb0000c18c4000305f70000c18a4000305f30000c186c000306090000c1194000302910000c09bc000306db0000c1534000302530000c1bdc000305670000c17bc000305850000c0bcc00030001006fc1cac01bf072f006fc083c01bf0349006fc108c05d500dd82d88037604fa00dd81298037604d60566806dc000c01b70769006dc1d4401b70463006dc116401b7047b006dc106401b70085006dc012c08c900d383b48034e08f600d3823c8034e0c2600d382318034e08c200d3822b8034e0dfa00d382f88034e0c4e00d382fa8034e0c5e00d382fc8034e0bfa00d383008034e0df600d3823b8034e0ece00d382408034e0d2a00d380018034e03f200d383998034e0e2e00d383018034e0bfe00d382fd8034e0c0e00d380698036e099e00db80668036e0c4600db820c8036e00fe00db80428036e0c6600db82328036e0b1a00db81278036e0bb600db83158036e095a00db80da8036e0d9e00db80ed8073a01a707690069c11ec01a704790069c184c01a704630069c118401a704570069c1bf401a705f10069c189c01a705f50069c18bc01a705f90069c17f401a706010069c1bec01a704770069c1d9c01a704810069c1a5401a700030069c07e401a706210069c1d4401a707330069c1c5c01a706030069c17fc01a705fb0069c116401a7069b0069c186401a700cf0069c106401a7007f0069c021401a700b10069c18cc01a704650069c163401a7004b0069c0aac01a7062b0069c12b401a706cf0069c061c01a701db0069c05ec01a704d100e64033e03f200cf82d68033e030e00cf80ed8033e0b0200cf826880732006f0477001bc1204006f0609001bc1cec006f047b001bc1ccc006f0463001bc1184006f0457001bc1bf4006f05f1001bc189c006f05f5001bc18bc006f05f9001bc17f4006f0601001bc1d4c006f075b001bc1e44006f0003001bc114c006f0451001bc1154006f005f001bc1da4006f0479001bc184c006f06fb001bc1d9c006f0695001bc07e4006f0621001bc1d5c006f0751001bc1164006f0717001bc180c006f05ff001bc17ec006f0631001bc17dc006f0629001bc17cc006f061b001bc117c006f003b001bc0254006f065f001bc02bc006f0633001bc1634006f00cf001bc1a6c006f0619001bc10dc006f00370069c16b401a701870069c076c01a705810069c13440399) (ReplayFast.packedGroup 3 0x733003bc118c00ef0461003bc115c00ef06fd003bc17c400ef0627003bc17d400ef062f003bc17e400ef05fd003bc180400ef0753003bc1d6c00ef0481003bc1e4400ef0767003bc11e400ef01e3003bc006c00ef01cd003bc13640b710001823d800060e66000182318000608c20001822b800060dfa000182f8800060c4e000182fa800060c5e000182fc800060bfa00018300800060ea6000183ad800060902000180038000608ee0001800580006008a000183c8800060c120001839d800060ed20001823c800060c260001837d800060ece0001834a800060006000180fc80006094a000183ab800060ea20001822c800060e2e00018301800060bfe000182fd800060c62000182fb800060c52))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x769006fc11ec01bf0733006fc1c5c01bf0603006fc17fc01bf05fb006fc18c401bf0463006fc118401bf0457006fc1bf401bf05f1006fc189c01bf05f5006fc01fc01bf0083006fc021401bf0081006fc18cc01bf062d006fc119401bf0545006fc099401bf0501006fc02ec01bf043d013a4023e02f2008f82c08023e02ca068a803bc11ec00ef) (ReplayFast.packedGroup 1 0x1bf000b006fc000c01bf0609006fc000401bf060f006fc0b0c01bf02c7006fc001c01bf0477006fc011401bf))))
def a17 : List (Nat × Nat) := [(0,0xfe074038419e0b604800d8032010), (27,0x1fc0f006782d813c09002780d8032010), (59,0xb883f81c20ce05b024010007d03c81b80a004f01f00d8032010), (71,0x3ab1c0c2e00f007202000fa07903881b80a0030), (103,0x7f03000fe071037019c0bc05002080f8060020), (105,0x3f81e00cf06002d813e09004701780a003e01c00d8040010), (109,0x1dc0be05b02bc12008e03880d8062010), (110,0x3b81ce0be05d82c015e0a2049023810802e), (111,0xfe074038416c09001b00c4032010)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4590011c14bc0047061f0011c0d1c004703510011c1034004702450011c091c0047045f0011c1174004704930011c12c40047002303504021e0c12008782c98021e08e2008782318021e08c20087822b8021e0dfa008782f88021e0c4e008782fa8021e0c5e008782fc8021e0bfa008783008021e0df60087823d8021e08f2008783098021e0ece008782398021e0d32008783078021e07c60087821a8021e0ed2008783108021e0ea6008783ad8021e0c3a008783ab8021e08b2008783998021e0e2e008783018021e0bfe008782fd8021e0c62008782fb8021e0c52008782f98021e0c36008782248021e075e008781d68021e0a5e0087830f8021e0c320087818e8021e068e008780708021e02ce008781a88021e010e008b81228022e0266045e8029c11fc00a705250029c000400a703e30029c001c00a704770029c000c00a704a50029c116400a7047b0029c182400a7046f0029c1cbc00a703370029c014c011700610045c11f40117003d0045c168c011703af02e640186088e006180af80186023e01988029c11fc00a707670029c118c00a704610029c115c00a706fd0029c17c400a706270029c17d400a7062f0029c17e400a705fd0029c180400a706fb0029c1da400a706210029c11ec00a707330029c1c5c00a706030029c17fc00a704790029c184c00a706090029c114c00a7049f0029c128400a704430029c19a400a7076d0029c0f0400a705730029c18ac00a703ad0029c10f400a704670029c018400a70053030c4002e0392000b80c48002e08c6000b82308002e08ae000b837e8002e0be2000b83138002e0bea000b83178002e0bf2000b82fe8002e0c02000b837d8002e08f6000b823c8002e0c26000b83b38002e000e000b823b8002e08e6000b834c8002e0c12000b839d8002e0002000b83078002e07c6000b82268002e0006000b83b48002e0c42000b83998002e0e2e000b83018002e0bfe000b82fd8002e0c62000b822c8002e0016008b823e8022e0a2a008b8045802ee02ca00bb80b7802ee02e200bb834d802ee0c3200bb8238802ee0c5a00bb805b802ee0b2600bb8237802ee017e00bb800d802ee086600bb805d802f60a1e00bd805e8030e074600c382168030e0b9a00c3806b8030e077200c381fd8030e000a00c381e78030e08ca00c3815d8096a017b0433005ec1824017b060f005ec0f8c017b0473005ec10d4017b075b005ec1d4c017b0463005ec1184017b0457005ec1bf4017b05f1005ec189c017b05f5005ec18bc017b05f9005ec17f4017b0601005ec11ec017b0733005ec1814017b0459005ec0e54017b039f005ec1894017b052f005ec04dc017b032f005ec117c017b024501a8402ee08de00bb821b802ee08fa00bb828a802ee031200bb81d4802ee074200bb8222802ee085a00bb8322802ee01ae00bb8207802ee07f600bb8002802ee08ca00bb814480972011706090045c183c011700070045c11dc011700010045c11cc0117073b0045c118c011704610045c115c011706fd0045c17c4011706270045c17d40117062f0045c17e4011705fd0045c1804011706fb0045c11ec011704790045c184c011707670045c1a64011701c90045c002c0117047d0045c14540117017d0045c0f8c011700030045c1294011704050045c1da40117075b0045c1d4c011707330045c1814011706070045c1164011700bb0045c11c4011705930045c11bc0117008b005ec128c017b0443005ec0ea4017b03a1005ec0e4c017b0395005ec1734017b0545005ec188c017b0625005ec10bc017b0343005ec0ee4017b032f005ec0bd4017b00c3005ec0cb4017b001b005ec04dc017b04c1005ec117c017b05ed005ec088c017b003f022e4022e0006008b82598022e0896008b80e48022e030a008b82318022e08c2008b822b8022e0dfa008b82f88022e0c4e008b82fa8022e0c5e008b82fc8022e0bfa008b83008022e0df6008b823d8022e08f2008b83098022e0ece008b82398022e0d32008b83048022e0c1e008b81f18022e089a008b83b48022e0ea6008b83ad8022e0c3a008b83ab8022e0ea2008b822c8022e0e66008b838b8022e0c06008b82ff8022e0bf6008b83188022e0bee008b83148022e0be6008b830d8022e037a008b80db8022e0892008b82648022e0e12008b830f8022e017a008b81a18022e0036008b809b8022e08be008b81548022e00ea008b81e78022e0e42008b82a48022e08d2008b82a28022e0d06008b82ac8022e0eaa008b804581e120177047d005dc145401770003005dc12cc0177044b005dc0f8c01770435005dc1d6c0177047b005dc1ccc01770717005dc180c017705ff005dc17ec01770631005dc17dc01770463005dc116401770457005dc1bf401770609005dc109c0177072f005dc0c8c017703a1005dc0e8c01770443005dc0e54017701b7005dc14bc01770431005dc04c401770343005dc1cdc0177024701a84002e0006000b82598002e0896000b81f18002e086a000b82318002e08c2000b822b8002e0dfa000b82f88002e0c4e000b82fa8002e0c5e000b82fc8002e0bfa000b83008002e0ea6000b83ad8002e0c3a000b823d8002e0e66000b838b8002e0c06000b82ff8002e0bf6000b83188002e0bee000b83048002e0d12000b82738002e08de000b82c98002e08e2000b80b78002e037a000b80db8002e0862000b80988002e0992000b839b8002e0c3e000b81238002e0686000b81a78002e05da03508000c001c000304770000c000c000307670000c118c000304610000c115c000306fd0000c17c4000306270000c17d40003062f0000c17e4000305fd0000c1804000306fb0000c1da4000306210000c11ec000304790000c184c000306090000c1204000301f90000c1a540003000b0000c01140003073b0000c00040177060f005dc0fb4017703f3005dc11fc0177047d005dc12cc017704e7005dc037c01770689005dc023c0177046f005dc072401770593005dc11c40177016f005dc02ec01c701bd0071c06a40c31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6270005c17d40017062f0005c17e4001705fd0005c1804001706fb0005c11ec001704790005c184c001707670005c001c001704770005c11cc001706990005c18240017073b0005c00040017060f0005c0f8c001700030005c1d5c001707530005c1164001707330005c1c5c001706030005c17fc001705fb0005c18c4001705f70005c18a4001705f30005c186c0017017f0005c060c0017018d0005c069c0017000b0011c11fc004700530011c164c004700690011c11c4004700230043c10c4010f05cb0043c0cec010f07590043c1174010f00d90043c00fc010f04930043c12c4010f06530043c1694010f04cb0043c1b64010f001b0043c121c01e9002383048008e0c1e0023823f8008e0a4a002380bf8008e08c6002382308008e08ae0023837e8008e0be2002383138008e0bea002383178008e0bf2002382fe8008e0c020023837d8008e08f60023823c8008e0c26002383b38008e08e60023834c8008e07c6002383ad8008e0ea6002383998008e0c0a002380438008e078a002380118022e0886008b804581892004706090011c164c004704710011c14b40047031d00114022e08fa008b80d38022e08e6008b80018022e094a008b82f18022e022e008b800d8022e0986019a8011c0f8c004704350011c000c004704630011c1184004704570011c1bf4004705f10011c189c004705f50011c18bc004705f90011c17f4004706010011c1d4c0047075b0011c18740047047b0011c1ccc0047) (ReplayFast.packedGroup 0 0x5c118c001704610005c115c001706fd0005c17c40017))))
def a18 : List (Nat × Nat) := [(0,0x7f03a01c20b604800d8032010), (5,0x5c41d00e106702d812008001b00c0032010), (48,0xbc02000f20740388124070019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f0017c02c402f5002782028009e010e002780378009e0876002782318009e08c20027822b8009e0dfa002782f88009e0c4e002782fa8009e0c5e002782fc8009e0bfa002783008009e0df60027823d8009e08f2002783098009e0ece002783048009e0c160027834c8009e0ed2002782e78009e0006002783ad8009e0eae002783a98009e0ea20027822c8009e0e660027838b8009e0c06002782ff8009e0bf6002783188009e0bee002783148009e0be60027830d8009e08be0027832f8009e004e002f81eb800be07ba002f823f800be08fa002f8259800be0d16002f8009800be083e002f8048800be0c66002f806d800be0152002f80c381602004f06090013c182c004f07510013c115c004f04590013c1184004f04630013c11ec004f07330013c1c5c004f06030013c17fc004f05fb0013c18c4004f05f70013c18a4004f05f30013c186c004f07570013c117c004f065f0013c1134004f00030013c1d6c004f07530013c1bf4004f05f10013c189c004f05f50013c18bc004f05f90013c17f4004f06010013c02ac004f00130013c107c004f008d0013c01d4004f03bb02354004e094a001380538004e01660013800a8004e0e12001380998004e0062001380178004e004e0013800981b62011704350045c0d4c0117034d0045c08dc04910015809b80056002a002e8043c0144010f047b0043c1164010f075b0043c0034010f04630043c1da4010f05cf0043c1134010f04350043c000c010f07530043c1184010f04570043c1bf4010f05f10043c189c010f05f50043c18bc010f05f90043c17f4010f06010043c1ccc010f06050043c113c010f02030043c07fc010f047d0043c11fc010f055b0043c1e04010f03ad0043c0f44010f03950043c1894010f052f0043c172c010f04bb0043c0bdc010f05870043c0d3c010f032d0043c14ac010f040d0043c08e40491006f83b4801be08c6006f8230801be08ae006f837e801be0be2006f8313801be0bea006f8317801be0bf2006f82fe801be0c02006f837d801be08f6006f823c801be0c26006f8303801be0ece006f82a1801be0c46006f8304801be0c16006f834c801be08b2006f83ad801be001a006f82e7801be089a006f8001801be0ea2006f81ff801be0e0e006f82c5801be08be006f8234801be0076006f8048801be00b2006f8227801be0406006f80ff801be08fa006f823f801be0f02006f81d6801be056e006f81e8801be0b92006f81ca8172a00b3007f002cc16b400b30739002cc061c00b304d502c04014e0016005380288014e08f60053822c8014e0eb6005380068014e08c6005380008014e0ed2005382e78014e089a005380038014e08ee005380018014e094a005383b38014e0eae005383a88014e08ae005382308014e0e660053838b8014e0c06005382ff8014e0bf6005383188014e0bee005383148014e0be60053830d8014e0dfa005382f88014e0c4e005382fa8014e0c5e005382fc8014e0bfa005383008014e0df60053823c8014e0c26005383038014e0c12005382298014e08a20053822a8014e07c6005380118014e00a60059802c801be0a86006f8055801be0182006f8063801be0c46006f8234801be07fe006f8383801be02ea006f822f801be0076006f8048801be015a006f805c801be0f0a006f8235801be0546006f81dd801d200b30007002cc11dc00b3047b002cc116400b3075b002cc002c00b3000d002cc014400b30003002cc182400b30453002cc114400b30455002cc014c00b30001002cc008c00b30463002cc1da400b305cf002cc129400b30767002cc118400b30457002cc1bf400b305f1002cc189c00b305f5002cc18bc00b305f9002cc17f400b30601002cc1bec00b30621002cc1d5c00b30753002cc1d4400b30733002cc1c5c00b30603002cc17fc00b305fb002cc18c400b305f7002cc18a400b305f3002cc186c00b30605002cc11e400b30613002cc151400b30619002cc10dc00b30087002cc0c2c00b30311002cc0ffc00b30707002cc162c00b304f9002cc117c00b30469002cc159c00b30617002cc00ec00b30091002cc1a8c00b304ed002cc016400df03550037c01bc011704450045c0e4c011703990045c02e40117019f0045c11f4011706250045c02b4011701170045c127c0335008781f18021e00a20087823d8021e08b2008783ad8021e001a008782318021e0ed2008782e78021e089a0087821a8021e0006008783048021e05ae008782a58021e05a6008782978021e0796008783978021e057a058e8029c1da400a704630029c11ec00a700810029c02d40a89000b80008002e089a000b80038002e08ee000b80018002e0ed2000b823d8002e0e66000b838b8002e0c06000b82ff8002e0bf6000b83188002e08c6000b82308002e08ae000b837e8002e0be2000b83138002e0bea000b83048002e0c1e000b81f18002e0046000b80058014e08320053803f8014e0106005380428014e0102005383198014e0c5a005382328014e0a8a005381538014e070a005381328014e0a42005382808014e00ea005382a8809d2004703e30011c000c004704590011c11ec004702030011c07fc0047047d0011c11fc0047003d0011c156c004705250011c161c0b99000b82318002e08c2000b822b8002e0dfa000b82f88002e0c4e000b82fa8002e0c5e000b82fc8002e0bfa000b83008002e0df6000b823d8002e08f2000b83098002e0ece000b80038002e08ee000b82398002e0d32000b83048002e0e76000b80008002e0c1e000b81f18002e0e66000b838b8002e0c06000b82ff8002e0bf6000b83188002e0016002380bc8008e0b02002380118014e02ca005380b38014e02d20053823f8014e08e2005383168014e0a4a005382c98014e066e005382b98014e08de005382ad8014e02be047c8011c1d9c004704630011c1184004704570011c1bf4004705f10011c189c004705f50011c18bc004705f90011c17f4004706010011c1bec0047047b0011c11e4004706130011c02dc0d35) (ReplayFast.packedGroup 3 0xa50046c1b3c011b06330046c107c01b500318231800c608c20031822b800c60dfa003182f8800c60c4e003182fa800c60c5e003182fc800c60bfa00318300800c60df60031823d800c608f200318309800c60ece0031823b800c60c1200318305800c60d320031839d800c60ed2003182e7800c6000600318399800c60e2e00318301800c60bfe003182fd800c607ae003181ee800c608fe0031823e800c6096600318017800c6030e003182d4800c6014a00318319800c6056200da8017c10ec005f047b0017c11e4005f06130017c1da4005f04770017c118c005f04610017c115c005f06fd0017c17c4005f06270017c17d4005f062f0017c17e4005f05fd0017c1804005f06fb0017c1a2c005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91823d802460e660091838b802460c06009182ff802460bf6009182318024608c20091822b802460dfa009182f8802460c4e009182fa8024600fe0091831980246056200da8046c000c011b047b0046c1ccc011b07170046c180c011b05ff0046c17ec011b04630046c1184011b04570046c1bf4011b05f10046c189c011b05f50046c16a4011b) (ReplayFast.packedGroup 0 0x2460006))))
def a19 : List (Nat × Nat) := [(5,0x74038419c0b604800d8032010), (9,0x70435895501a80c004f02000a804f02080f807802000f806401c004), (10,0x11e04f015c09e03e010007c03200e), (17,0x1fe0e8070830416c09004081c406c010), (19,0x1fe0eb070833c1800b604f02400e205001b0080032010), (23,0x17007803ac19e0b604802000fa079037014006c010), (24,0x8083fc1e00eb070833c1800b604f824011c08001c00d8040010), (41,0x7403841820b604800d8032010), (44,0x6002b8100071037019c0a004101f00bc04000e), (55,0xff075838419e0c005b024011e07102800d8032010), (67,0x7f83ac1c20cf06002d813009004081c406c010), (69,0x2000e106f03601a00c004f0260120020), (70,0x140077030016c09004702000e203c01c00d8040010), (72,0x1fe0ee05b027c12008e03880d8062010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2780548009e00f6002780a78009e08e2002782da8009e0b26046e8005c18240017060b0005c11ec001704630005c1da4001705cf0005c001c001704770005c000c001700010005c11d4001702070005c01040017075b0005c1d5c001707530005c1d44001704570005c1164001704610005c1ccc001707170005c180c001705ff0005c17ec001706310005c17dc001706290005c17cc0017061b0005c1bf4001705f10005c189c001705f50005c18bc001705f90005c17f4001706010005c01fc001706330005c162c001700db0005c02440017041f0005c0ab40017045f0005c18ac0017065f0005c12b40025000180038000608ee00018001800060ece000182318000608c20001822b800060dfa000182f8800060c4e000182fa800060c5e000182fc800060bfa00018300800060df6000183b4800060c42000183ad800060eae000183a9800060ea20001822c8000608f600018399800060e2e00018301800060bfe000182fd800060c62000182fb800060c52000182f9800060c360001823c800060c2600018304800060002000b80058009e0b9e002780068009e00a6002783058009e004e003b82a2800ee0c32003b801f800ee0062003b803f800ee0c66003b82c5800ee01b6003b8048800ee083e003b8156800ee08be003b8315800ee00760075832f801d6095a00128018c118c006304610018c115c006306fd0018c17c4006306270018c17d40063062f0018c17e4006305fd0018c1804006306fb0018c11ec006304790018c184c006307670018c11dc006306090018c182c006306990018c1cec006300030018c1d6c006307570018c1d4c006307510018c1164006307330018c1c5c006306030018c17fc006305fb0018c18c4006305f70018c18a4006305f30018c186c00630031003ac029400eb045f003ac197c00eb00a7003ac01d40167041f0059c004c016705ad0059c1074016704ad0059c12c4016704b30059c061c0167046b0059c1cdc0167047f0059c05e4016703b10059c0cec0167043d01e14029e08c600a782308029e08ae00a7837e8029e0be200a783138029e0bea00a783178029e0bf200a782fe8029e0c0200a7837d8029e08f600a7823c8029e0c2600a783b38029e08ee00a783048029e0c1600a7834c8029e0e7600a780018029e0ed200a781eb8029e07ba00a7823f8029e08fa00a782598029e011e00a780c3802a2014b04770052c00c4014b04630052c1184014b04570052c1bf4014b05f10052c189c014b05f50052c18bc014b05f90052c17f4014b06010052c1bec014b047b0052c11e4014b06130052c1d9c014b06090052c182c014b06990052c1cec014b07690052c173c014b00030052c1294014b07510052c1164014b07070052c015c014b00750052c0f5c014b03dd0052c11fc014b047d0052c12cc014b008f0052c061c01190075823d801d608c6007583b4801d60b9e00758226801d6000600758252801d60eb6007583a9801d608c20075822b801d60dfa007582f8801d60c4e007582fa801d60c5e007582fc801d60bfa00758300801d60e6600758302801d60f02007582d7801d600ea00a5823f80296088a00a581c980296073200a5822480296096600a580b28029608fa00a5831280296022e066a802bc118c00af0461002bc115c00af06fd002bc17c400af0627002bc17d400af062f002bc17e400af05fd002bc180400af06fb002bc11ec00af0479002bc184c00af0767002bc182400af060b002bc1a6400af0003002bc1d5c00af0751002bc116400af0733002bc1c5c00af0603002bc17fc00af05fb002bc18c400af05f7002bc18a400af05f3002bc186c00af041f002bc0abc00af02b1002bc16b400af062b002bc11a400af00b9002bc1a0c0f09003f8226800fe0006003f822c800fe08f6003f8227800fe0406003f80ff800fe08fa003f823f800fe0726003f82ad800fe07a2003f81d5800fe075e05cc8018c118c006304610018c115c006306fd0018c17c4006306270018c17d40063062f0018c17e4006305fd0018c1804006306fb0018c11ec006304790018c184c006307670018c18240063060b0018c1a64006300510018c11640063075b0018c0034006304350018c000c006304a50018c1d5c006307510018c1ccc006307170018c180c006305ff0018c17ec006306310018c17dc006306290018c17cc0063061b0018c10340063003f0018c00ec006300330018c1cdc0063045f0018c032c006302af0018c0ac40063062b0018c11a4006304ad0018c015c006306830018c01f40063044f0018c07fc0063034f0018c0cec08fd002782318009e08c20027822b8009e0dfa002782f88009e0c4e002782fa8009e0c5e002782fc8009e0bfa002783008009e0df60027823d8009e08f2002783098009e0ece002780038009e08ee002783048009e00a6002783058009e0d320027839d8009e0002002783b48009e0016002782e78009e0006002782528009e080a002783ad8009e0eae002783a88009e08b2002783998009e0e2e002783018009e0bfe002782fd8009e0c62002782fb8009e0c52002782f98009e0c36002780378009e010e00278013800c6081a0031801f800c6007600318019800c60e6e0031822f800c6012200318065800c6055e00318158800c60c5600318234800c60d4e00318341800c6017207848013c1014004f00070013c11dc004f00010013c002c004f00530013c021c004f06090013c182c004f073b0013c01bc004f07690013c118c004f04610013c115c004f06fd0013c17c4004f06270013c17d4004f062f0013c17e4004f05fd0013c1804004f06fb0013c11ec004f04790013c184c004f06070013c1d9c004f05430013c188c004f06990013c173c004f00030013c1294004f04510013c009c006300310052c02ac014b008d0052c061c014b00910052c1604014b01790052c0554014b01570052c1cb4014b047d0052c11bc014b04650052c164c014b03230052c145c014b04710052c0e84014b016f0052c156c08fd) (ReplayFast.packedGroup 3 0x3f823e800fe023a05b2801dc11ec00770733001dc000400770475001dc118c00770461001dc115c007706fd001dc17c400770627001dc17d40077062f001dc17e4007705fd001dc18040077075b001dc1d4c007706ef001dc1bec00770479001dc184c00770767001dc001c00770477001dc1a6400770609001dc1cec00770003001dc081c00770041001dc11440077014f001dc1b0c007705b5001dc11c40077059302374009e08f6002783998009e00020027823a8009e08c6002782308009e08ae0027837e8009e0be2002783138009e0bea002783178009e0bf2002782fe8009e0c02002783ad8009e0ea6002783048009e0c16002783778009e000e0027823b8009e0006002781038009e0082))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb82528002e0ea6000b82308002e08ae000b837e8002e0be2000b83138002e0bea000b83178002e0bf2000b82fe8002e0c02000b83998002e0c12000b83058002e0e76000b83778002e0016003b8013800ee093e003b8256800ee0966003b8235800ee08fe003b81d8800ee0076003f82d6800fe083e003f83c0800fe0792003f81e9800fe088a) (ReplayFast.packedGroup 1 0x2e08f6000b822c8002e0eb6000b82e08002e08c6000b83b48002e0b9e000b82268002e000e000b823b8002e0006000b80008002e08ea000b81038002e0082))))
def a20 : List (Nat × Nat) := [(0,0x3a01c20b604800d8032010), (5,0xff074033c1800b604800d8032010), (19,0x1d00cf06002d812003c01b00c0032010), (24,0x1fe0f0073838419e0c005b024010006b01b00c0032010), (43,0x7f830017e0b604f824010007101b00c0040010), (83,0x10107f83c01c20cf06002d812008001b00c0032010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7170007c180c001f05ff0007c17ec001f06310007c17dc001f06290007c17cc001f061b0007c1824001f04510007c105c001f00d50007c0ffc001f076b0007c117c001f000f0008c00440db1007b823f801ee0a4a007b83b4801ee08f6007b823c801ee0c26007b8231801ee08c2007b822b801ee0dfa007b82f8801ee0c4e007b82fa801ee0c5e007b82fc801ee0bfa007b8300801ee0df6007b823b801ee0ece007b834a801ee0e66007b83ad801ee0ea6007b83a2801ee00a6007b8001801ee040e007b83ab801ee08b2007b838b801ee0c06007b82ff801ee0bf6007b8318801ee0bee007b8314801ee0be6007b830d801ee0c12007b8228801ee083e007b815d801ee007e007b8005801ee095a007b8257801ee0dae007b8235801ee0c5a007b839b801ee053e007b8150801ee0e32007b8234801ee08be007b8238801ee01aa007b8007801ee002206d8801fc1494007f0003001fc1da4007f047b001fc1ccc007f0717001fc180c007f05ff001fc17ec007f0631001fc118c007f0461001fc115c007f06fd001fc17c4007f0627001fc17d4007f007f001fc020c007f0085001fc0204007f0633001fc18b4007f0465001fc1514007f0265001fc0dbc007f0501013a4002e0ed2000b823d8002e08f2000b83098002e08c6000b82308002e08ae000b837e8002e0be2000b83138002e0bea000b83178002e0bf2000b82fe8002e0c02000b837d8002e08ee000b83b38002e0d2a000b83998002e0eb6000b83a98002e0e8a000b80298002e0006000b81038002e0c12000b82288002e015a000b80a78002e030e000b83618002e0ade000b82c08002e08e2000b80688002e0b26046e8002c001c000b04770002c000c000b00010002c11d4000b02070002c0104000b04a50002c1da4000b07670002c1d6c000b07570002c115c000b04590002c1184000b04630002c11ec000b07330002c1c5c000b06030002c17fc000b05fb0002c18c4000b05f70002c18a4000b05f30002c186c000b06fd0002c17c4000b06270002c17d4000b062f0002c17e4000b05fd0002c1804000b06fb0002c11e4000b06130002c1134000b05cf0002c1704000b000b0002c00ec000b0005001fc11fc007f03d9001fc1dfc007f0781001fc18ac007f041f001fc0aa4007f02a7001fc117c007f0469001fc1a8c007f007f001fc02b4007f00b9001fc1e14007f000f001fc00440db10005823d8001608c6000583b4800160b9e0005822c800160eb6000582e08001600160005801d80016089a000580038001608ee000580008001608ea000580298001600060005810380016008200058252800160ece000582308001608ae0005837e800160be200058313800160bea00058317800160bf2000582fe800160c020005837d8001608f200058309800160c0e0005830480016007e000582a2800160c460005803d8001608e2000582c98001608de000580ab80016000a00a5833880296083e00a581538029600ea00a5823480296016200a5835180296015a00a580c381602000b00070002c11dc000b06090002c164c000b046f0002c055c000b00010002c11d4000b011b0002c014c000b00030002c081c000b04a50002c1014000b047b0002c1ccc000b07170002c180c000b05ff0002c17ec000b06310002c17dc000b04630002c1184000b04570002c1bf4000b05f10002c189c000b04510002c11f4000b066d0002c1b94000b06b30002c069c000b01a30002c1cdc000b062d0002c00bc000b03710002c135c000b06930002c035c000b00050232401ee0896007b801d801ee089a007b8003801ee08ee007b8000801ee08ea007b8029801ee0006007b8103801ee0082007b8252801ee0ed2007b83ad801ee08c6007b822c801ee08f6007b8095801ee02de007b803a801ee0ce2007b823e801ee023a007b8273801ee0276007b80e3806da00eb0003003ac118c00eb0461003ac115c00eb06fd003ac17c400eb0627003ac17d400eb062f003ac17e400eb05fd003ac180400eb06fb003ac11ec00eb0479003ac184c00eb0609003ac114400eb041f003ac0a9c00eb0469003ac01fc00eb0723003ac061c0159005383048014e0212005380858014e08e2005382c9811ba007f047b001fc11e4007f0613001fc1d9c007f0463001fc1184007f0457001fc1bf4007f05f1001fc189c007f05f5001fc18bc007f05f9001fc17f4007f0601001fc1bec007f0769001fc1884007f0543001fc1864007f0007001fc11dc007f0165001fc0204007f003b001fc000c007f0001001fc11d4007f0207001fc0104007f04a5001fc1824007f0451001fc00fc00a7041f0029c0a9c00a700ad0029c11a400a701870391400fe08f6003f8399800fe0e2e003f8301800fe0bfe003f8231800fe08c2003f822b800fe0dfa003f82f8800fe0c4e003f82fa800fe0c5e003f801f8014e0c560053823c8014e0c26005383b38014e0bf2005382fe8014e0c020053837d8014e0ed2005383108014e0a860053830c8014e035e005380038014e08ee005380b28014e0076005382268014e0006005380008014e08ea005381038014e0082005382528014e0eb6005383a98014e0c0a0053822c8014e0ce2005383938014e08fa005383128014e023a005383528014e0cd6005380e38014e097e013c801fc001c007f0477001fc0204007f047b001fc11e4007f0613001fc1d9c007f0463001fc1184007f0457001fc1bf4007f05f1001fc189c007f05f5001fc18bc007f05f9001fc17f4007f0601001fc1bec007f0769001fc1884007f0543001fc1864007f003b001fc1134007f0003001fc0004007f0475001fc081c007f0041001fc1294007f075b001fc1164007f0609001fc0a8c007f077f001fc19c4007f047f001fc11f4007f0165001fc0474007f04e7001fc00fc00a7046f0029c164c00a704710029c04ac00a701090029c179400a704e102d0400fe0cda003f80af800fe0216003f80d3815b20077044d001dc000c007704ad001dc12cc0077046b001dc1dfc08fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x95823c802560c26009582318025608c20095822b802560dfa009582f8802560c4e009582fa802560c5e009582fc802560bfa00958300802560df6009580038025608ee009583b380256000a00958240802560d2a009583998025600020095823a802560eb6009583a9802560e8a00958029802560006009581038025600820095825280256080a009583a8802560e2e00958301802560bfe009582fd8025608b2009583048025608a2009580058025601260095804a8028e0c6600a3822f8028e0b1600a383b58028e08ba00a382498028e013a00a382388028e0b2600a382378028e023600a3809e8028e028a00a380c78028e0b360580804ec081c013b0041004ec177c013b0147004ec063c013b05b7004ec03b402f10011823f800460a4a00118001800460c12001182298004608a20011822a800460ea20011823d800460e660011838b800460c06001182ff800460bf600118318800460bee001182318004608c20011822b800460dfa001182f8800460c4e001182fa8004608b20011825680046095e0011836b8004601460011804e8004608d600118316800460e6e0011838c8004608e200118007800460c66001182c58004604c605c68007c1da4001f047b0007c11e4001f06130007c118c001f04610007c115c001f06fd0007c17c4001f06270007c17d4001f062f0007c17e4001f05fd0007c1804001f06fb0007c1d9c001f06950007c1d6c001f07570007c1d44001f04590007c1ccc001f) (ReplayFast.packedGroup 0 0x9583b48025608f6))))
def a21 : List (Nat × Nat) := [(2,0x7f83a019e0b604800d8032010), (5,0x7802d812007f03080f807803801b00c0040010), (7,0xcf06082f816c09d04802000fe07102f014009a03e01b00c005e010), (8,0x3b819e0c105f02d812008003f81f00e205e02800f406c010), (29,0xff07703781820b604800f406c010), (31,0x1fa0e806082d816009003880d8062010), (41,0x2d8120071030814406c010), (58,0x1fe0c105f82d812008003881b00a003c01c00d8040010), (61,0x1e00e806082fc16c09003f81f00c204e01c00d8040010), (74,0x3a019e0c105f02d812003c01b00c0032010), (78,0xf007001c40dc06102f014009a04502080c003a019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb83018002e0bfe000b82fd8002e0c62000b82fb8002e0c12000b82298002e08a2000b822a8002e0022000b82c68002e08d2000b80498002e00fe000b80058003e083a000f82578003e0dae000f82598003e0c5a000f839b8003e08fe000f803d8003e0e32000f8007811c20023047b0008c1ccc002304630008c1184002304570008c1bf4002305f10008c189c002305f50008c18bc002305f90008c17f4002306010008c0004002304750008c1d6c002307530008c0014002304810008c1d14002300070008c11dc002300030008c081c002300410008c1da4002307510008c1c5c002306030008c17fc002305fb0008c18c4002304590008c0044007f04b3001fc00fc010704190041c01fc010700830042c0214012b0081004ac18cc012b062d004ac1194012b0545004ac162c012b0521004ac012c012b0501004ac0994012b029f004ac09d4012b062b004ac0dc4012b06c90238400fe000a003f8240800fe0006003f8000800fe08ea003f8020800fe000e003f8252800fe0016003f820f80252002300030008c1824002304530008c1144002304550008c11ec002307330008c118c002304610008c115c002306fd0008c17c4002306270008c17d40023062f0008c17e4002305fd0008c1804002300010008c11d40023075b0008c1d4c002300050008c1204002307450008c001c002304770008c014c002302070008c0104002304a50008c11fc0023007b0008c0044007f0095001fc1064007d) (ReplayFast.packedGroup 0 0xb83b48002e0e2e))
def a22 : List (Nat × Nat) := [(5,0x1c10ba257f07903c01d00cf06082d814409004001fc0e206102f014008203801b0080032010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<974 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 26, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<974 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<90) : outRef i%2≠0 → outRef i/2<974 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<90 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<90 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<90 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<90 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<90 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<90 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<90 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<90 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<90 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<90 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<90 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<90 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<90 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<90 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<90 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 14, newAt (960+i.val)<90 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<974) : newAt i<90 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_8 : i<512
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
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
      · by_cases he10_11 : i<704
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
    · by_cases he12_14 : i<896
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
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6937 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 26, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6937 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<90) : outRef i%2=0 → outRef i/2<6937 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2.H1 := by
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
