import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3144c4e0760c4d3040ae505381152d4c1142d301112d24a3511288bd116073f26b845c22b5a2367bc9ad09b05cd09ec2730b04605160021207f85b807447ae07387ac1eac1cd67b4135182810c17f412404941ed04b80c20b2010003f41c30ae02b20ac40fa094024708e023306e016d else 0x69a5a5368dda2968499f527b4de027e49ee28e4e1528a8a2928b4e082898a30289ca323834a283f6ceb636fc9c637149b83df09c33709a521e3c7bc31787b717586162d64c0f11b0d1711bcc0836f04733028d0e6999a5067c828c2c942970a4828e2d3da4f0850aef08641dd315c1db) else (if page < 3 then 0x25889ce27509d6275d1e8495527f23488d423608d1465d23f235c8d0235927d465476e44b476a48f076c44b125244ac3dc464511f1219a7768e99f80a910c50a942a90aa02e369ada2b466118f089c25242b025142a50a8078d14a4508188428909c04750d743350cc429da896a05a74 else (if page < 4 then 0x4ce5ae96b7da986a39a7a6960eee3bacee83b9cec93b2d2593b28ecc496d3156b79a9769e4df637b8df337c4def4874dcd3754dd73760dd437591f334b0d2934c119e466530034a0d2f4674d2e4670c1d3070c2344d52fd30851344c3dac16a59a8c69b5a3b68b52082858a142849269 else 0x17d96af5a9d4c25a916a3530042d10bd578570d57408a02295625532056d50953f54f752b94ad419106541bd06641b107041cdaee6bb5aeb6b85ac56a69a9069f1a5a68fd29c3f40fca3f20fc74a9daec6ba9ae06b11a9969eda303ea8fa73e98fa44a48f823e10f884a08f833e29284))) else (if page < 8 then (if page < 6 then 0x57197f53408cf433c4cf2564d7d7310cc4455457dd5f617d55f50bf82fc8bf45e157842cf57a15e70a185b455f55b216c757a972957e96ce5b355ec5c296c45ca8997266099f267499a5aa88912278892224d6f55bd954755196f15bb96ed550d6d21c6871b1ca871c1c8c71e5aa16a2 else (if page < 7 then 0x62c551662b58ac53598c763190ba42fd745413905c421d08b420908f424108a3f517305cd180e5cd98105cb98405cc980b604572f610980c5cd58695ba8f5d3e44f943e5cf903e4cf955a78ea23a60e993b50ed83b4ced73b58df85f0d7f45ef16055eed8095efd7f15ee980a36c4daa else 0x64bd95365b929e5cfd73d6491960659d2885c6171e5c5d9106505716643d71c657990e49dd95649856e35ba16e263a56e464f96e75b856e6652524d58918e364298dd588991e638190656ad1d247211c947351cc47e518856658bb565d8b856598b5555d8f3445951954618b4545d8b2)) else (if page < 9 then 0x4f513d14f413cd4f3d3ce65619924ebd3ae611984b653d845612994e613195166353a64e193834df93814e0137f60ad93364d1936663981c64ad99d5ff58005ff180364617ff644d802645d80164599964cb53185f317cb5f498f05f297d15f418ee661d2e24b6d2e14b7d2dd4b71759 else (if page < 10 then 0x467d1373fa8fbf3c08e21376cd31318cc242d78b1a2b84a4627648d91f0877018705c315b048a0b9c25b079819150ed439627989f628997662818a365dd97966958a465e99a6669d9b550c542f50b942d50b142b65cd40e503540b5031968667d99e61b5871658d86c61c1872659599b else 0x1be468d0ec83af0eb83c00eb43ab0e9439f0e6c39a0e5037f0dbc35e0fa43b70d283350c80308108c420107041610384040fec3f20fa03d80ed42f00e3037b0d543410cb031541858a9426944750d54164f893d94ed53ac4e4935a4d3133a4ca93164c1d2ed4ab12984a152744971223)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x44050fa43c90ea3fd4f1b3674d693294bb9255c85020706db1a753e34ef93a04dbd36c4d9d3614b292c04ad91bc46c918145c110e4400da43684d9c3660d923624ce33380cd63340cc532e8cb12b7c5682b54560156c5442a3c51b2a04991263098825f890f23ac88721d880a1c4c701 else (if page < 13 then 0x4c0d2fb1f047bd1f007bf49f914e49f061b43710da17052543ee08c9347cf783468f763be4c143accc113ac45c22c645bb3ef45be3bfc5bd16f0e312c48b0e2c30a7416cc1d4071c1c506f01b304040ff03f00ed02581c9041c0f7028009101e5b486d15b416cf1b31443d10d4429106 else 0x5b7583d5b6d7c560f16815a657945a4187d5a517906175693615578d5e257875dd17735dc57705a3d68b5a2566a58f963658d553e54ed53354b14bc52d94ac52a164c5531541532d4be523d48649113044ea939c4e59153318533745453332d713134c38b184c04b174bf92fc4c51311)) else (if page < 15 then 0x5129777416cfce27f11216519985651598466c59aa5fa18ff63618d7662d7b166217935db977f5df977d662577c660197c63f970365858fd5c0995d5ae96bc5aed94a634d9485a5d8be64f563059f967a59e594b59e194064f14695c517f961e57135fe18675c497f661996de5f1d6d7 else (if page < 16 then 0x590072727a95e623189c916241ca49b54101dd167f3b1111726ad5a1346d79654a53842bc4cf34b398de5d996824b65768075d45f08013cc173872637c8a152fd87221c6562950194041c802152c993f8266d3fb4fdd4085008a133f2cdf03ba57804b50ea05a717794df577b5b4d5e7 else 0x6c91b226c85b206c75b1c6c6c0363f114e35b0873758594683bb0f7b5d2048b3b941eb3ea08b73710cf65294af2539190258b563358c986f58ad76f58bc7251e2d2f3304d7ec12813ed27f566f569d66b59f54df597167c593d382501591559c98ed596cbf74d913ea23149f027cd5e2))) else (if page < 20 then (if page < 18 then 0x6a0d433a9cea636c8d053410bfa3da0a612981275492d2274899250475d2f24c352f94be127b49e927948dd23546282e812ec43b4e253884cc533000c0043033511a4e51395624500947458633da583a3aa14335055b466cf9b356cd1b336cc9b306cbdb2d6cb1b2b6ca9b296ca1b25 else (if page < 19 then 0x3ea477533e92f43f3c5de3768d1137453210130d2d123405047bd35b4bbc29f3dd00cb2c85400080c0ad027801208401ec5d814e51de1783515cdc95c4004f08201515db18205f0569b1cd09db27fd2fa3b88ee02b8c8b1282552a651c4a1296801a30e8b3b1e8079d17bc5f31674599 else 0x56948a83ab0d0d2ca48b915e0fa207548bb3db88c822d403222517f216151cb342579726ccedb1d28de726f92d51cac26b2bb427f60780400188a0827f8b244ee804107eceda6214e373e193c23770ddd26d0b203dccdfd5e816d464e4dd237a0fa53b012f13098dd933b4df52a44283)) else (if page < 21 then 0x7a53d85ff878c62f473c27813f928e8a2527714125119665578505a5965644090d66661a8c225958741597d7cd34616715e0964d559541f59c13ec466d65a64e993b0ba581d2ff4fe04bc0aeb6ce569515e546c300162c26a88a6298c8dc47809e561894a05f015643b64d1d41895aa else (if page < 22 then 0x9e0df436a03bc58b83935160ddf51943570df829662483b35da40720ee09e80e60ee30ea8fc24a191e20ea137c0ec54290ec03a90efc3a7539976251643bd48a00010e903b40e643a648a43a120a59a80c243bb0c118383064eef265889a58a96fe51a9b3a0a3c8b662f0e33489545e else 0x1b490ee43ba0e783440d1838f01803a00d156cb0eb0395589c3900ef81ee0e883b60c6439d4b692de4b414130e718610e596314b3c04d0e443a3)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x3a018402d80770016022c0398131006e011c055814501c602fc038802500ba0104026802b021602440958051026e04fc0ad813b0146019c0a68093016e00ec00180a9001e006c03a80cf0252010c035807f008a04d4099814b011a01f40688063007a00a400080230136036404280b100d2012401c8015 else (if page < 2 then 0x28204f402f814301d603dc06b80c301b6037c08a80c1007e046401880e901c201ec073806502c203b406e811100a600d401680c90226045c00c80c5018e0044002800d000e034c084816302d204b40a480ad004e049409c815701e204bc087804b00b2015c009804f011e047c04a80cd029e007c02a8033 else 0x23a02040178107021a029408d812701e603bc05780e50042021c004812301aa032c0af809f013a048407e8083))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x5000e01b809800f001900e403102600980054003008806c003003e01f402f00f404b0128041019c028012002d013000200d8013005802e01cc00b007800100dc0660100071025406500b000a014c030002008b010803f00680610260000012405e006c05c00ec089016c05d0074009 else 0x260081026009801e8098023c04f023806a01ec07001b408c00cc06f01d806901dc00601e4087016800d00600440218064017c06001e007400c80980260098007c0980260004023405400d401c0260092008c0980210083001c0980260045008002a011c00f00e809802280050200096) else (if page < 3 then 0x260098026009802600980260098026009802600570260098016006b0214098009409801400980260098010c0210040055026003401f007f009807e0090051009c0120044038013805600a401702400520220082011809702440720188075018c068013409300ac05902500980260098 else (if page < 4 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098))) else (if page < 8 then (if page < 6 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else (if page < 7 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098)) else (if page < 9 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else (if page < 10 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else (if page < 13 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098)) else (if page < 15 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else (if page < 16 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098))) else (if page < 20 then (if page < 18 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else (if page < 19 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098)) else (if page < 21 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else (if page < 22 then 0x2600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098 else 0x980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098026009802600980260098)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0xd603b01680af580bc05a02bbc05a02b005f602f01680af881a40620299402a00d003801800a404c0249402a00d003801800a4048008ce02f013801f380dc05e027dc05e027003e701b80a404f780a404e007dc05e029013c081840820218202100c80470810404201d8202100e80460808403a019c2041010807e0808403e0118202100f80763e11d8f8446080fc04201f8f027807c02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00ebe01f00b803ef807c0360178e02700b803c01000740340148e02700b803c010007403400c8e02700b803c010007402800cba01d00d8056d807c03600bb603b00e806fb00e806c0176c03e01d00df601f00e806fe01d00d802e321118c02600b00380100064028008ae03700f805eb807c02e007dc03e01900bc40120030010004401c00c004440120050010004401c00c004440120050018008002200e006440120050018008002200e00443811c04e00f004001e00a0034f017807c01f3c05e00f003de01f007801ef00f803c0173c05e011007cf00f804401f7807c02200fbc02200f003ed02680b401b3405a01d006cd016804401b3403a011006da01d006802e48064022009,0xe540e260df80dcb0d9e0d700d0c0ca80c7a0c4c0c1f0bf10bc40b970b680b3a0b0c0ade0ab00a820a540a260a1009fa09cc0968090408a0083c080e07e0077c071806b406860658062a05fd05cf05a20576056004fc04ce04a00473040f03ab034702e3027f0251022301f601c9019b016d0140011300e500b70089005b002e0000) else (0x141096d042534108fd0423b4108cd0422340060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e004140060020008203c01c00c004182081020808704102041018e081040620218102080c40438204101c808704082039018c101c80c40438204101e8086080f4062021c102080fc0438204101f80c6080fc0620218103f810407ffc07e03b01bfe03b01b80bff810407e01ffe04101f80be080fc05e01ffe04101f80ee080fc07601f8203f01d80be761299d02e80f403e01e00ec06401abb03d80ec0377607b01d80aeec07602b00dcd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04fc4082031014c101880a4023c4082031016c101880b40230406202d014f102080c405f0406202f008c101880bc0530406202f016cbc25b2f094cbc2232e05700f806002f015009801d2e05701b807c03001780a804d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801dbc05e02b013cb42532c05600f006002d01500900192c05601b007803001680a80492c05601b00780300168090019ac07602b005eb01d80bc057d80bc05600b,0xd790d630d4d0d370d210d0b0cf50c910c2d0bc90b650b360b070ad80aa90a7a0a4b0a1d09ee09c0099109620934090508d708aa087c084e082007f207c407960780071c06ed06be068f062b05fc05cd059f05710543051504e704b9048b045d042f0419040303ed0389032502c1025d01f901cb01b5015100ed0089005b002d0000)) else (if page < 3 then (0x2bc0de030017c0b4056027007bf817c09e01ffe05f02b807ff817c0b601ffe06102f807ff81840be04ffe06102f815ff81840be05bfa05d0268077e81740aa01dfa06102e80770817409a01dfa06102e8137e81840ba055fa05d02d8076e816c09a01dc205d02d8077e81840ba05bc205d02d8137c81840b2019f206102c8127c81640aa019f206102c8157c81640ae019f205902b8127c81840b2057c205902b8126a00d0038014409c04c0240043881840a204de205102681270814409e011a784be9e11fa784469c06e02f014009e04a023003a9c0ce03701780a004f025011a9c0ce02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0a204f007d3425b4d08efd036817409b840ba051026d3019806c02e014009a04a00651026811401bb40a204d022cd025811401b7409a04b022d1026812c08b6c09e04b005eb02d813c097ac09e04d025d10248114013640a2049022d9024811c08b5c09e047003e702b813c08f9c09e049023d7027812408f8a06502481168213ba084de8212f,0xc720c0e0be00bb20b840b560b280afa0acc0a9e0a700a420a1409e609b8098a095c092e090008d208a408760848081a07ec07be0790076206fe06d006a20674065e0648063205ce056a050604a2043e040f03f903e303b50387032302f502c70299026b023d020f01e101b301850157012900fb00cd009f00710042002c00160000) else (if page < 4 then (0x3f81f40f606bbc85c6f2161bc8506f213bbc84bef2129bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038fe07702b80dff81dc0ce037fe077033815fc81dc0ce037fe07903b80dff81e40ee057fe07903b819ee2161b88506e212fb803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030e206d0348147f81bc09e02ffe06f03380bff81bc0d602ffe07103780bf881bc0ce02fe206f03580bf881bc0d604ffa06d03280b7881b409a02dfa07103680b7e81c40da04de206d0328137e81c40da065da06b02680b7e81b40d602dfa06d0358137881b40d602de206d0358137c81a4092029e206902480a7c81c40d2029f20710348127c81c40d2065f206903380a7c81a40ce049f2071034819ec214fb08506c213bb084b6c211fb08476c00e004001840bc05c02c0142c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc05802800830817c0ba059,0xcd60ca80c920c7c0c660c500c3a0c240bc00b5c0af80a940a660a380a0a09dc09ae09800952093c0926091008ac084807e40780071c06ee06c0069206640636060805da05ac057e0550052204f404c60498046a043c040e03e003b203840356032802fa02cc029e02700242022c0216020001ea01d401be015a00f60092002e0000) else (0x1ac0b604f025c12408600b6b82dc13e097d705b826412fae09904b821f5c13e09904bdb827c1320979f04c825c10fa00b004882381180880086802c01400910470220021620a104882373c15e09f047d0827412208dac04e024011a08a042003330158090046822810800ccd056827411b9a09d046822ea01300900448218108008c90548264113920a90488226a4132091044e48264112087a904c822410f020790308106040fa061020c081f40f20418103f81840830207f0388106040fe079020c081fc0fa041bf85f6fe179bf85c6fe161bf853efe141bf84eefe12fbf84a6fe11fbf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe07b037817efa179be85c6fa161be853efa141be84befa11dbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfa0750368177d81ac0b603bfe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfe07d03d80eff81f40f605b,0xcd50c7f0c500c210bf20bc30b940b650b0f0ab90a8a0a5b0a2c09d609800951092208cc089d086e083f081007e107b207830754072506f606c706980682066c06560640062a061405fe05e805d205bc055804f40490042c03c8039a0384036e03580342032c03160300029c023801d401700142011400e600b8008a005c002e0000)))) else (if page < 8 then (if page < 6 then (0x2bc1560a7047f883b41620adec05e02c015a0aa05200b3b01780b005682a811802cec05e02b41540a404600b3b01780b0056829011802ced05882b411bda0b105682afa815c0ac055828811402aea05d02b01560a204500abac15e0ab045f582ec15e0abeb05d82b4157d60af05682aeec15e0ad055f402e01600a90530290051d00b805482981480880147402e01600a90520220051d20a90538296c41520a7052f302b81500a7051021804dce0b7054829edc15e0a9053e0028413c09c04c0240041c20c105082678414209d048f0828413a099c105082741334209d04c8247841820a104ff0828413e091e1050827c133820a104f82668413e099048e0828413e09da104f8274133c20df050827ef814009f04d025811c01ede050027c134096047007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01ebf04f826c12fb80a004e826812808c00e6e02f014009d04d0250039b80bc04e826812808c00e6e02f014009d04a02300397e0bb04f826f6c17609f04ded827c13608bbb04f826c117b60bb04e826f6c13e09d04ddd827c13a09b9f04e826c117c20d90508266e014009904b0250110018d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c028013209404400636417209904bd0827c132097,0xfb60f870f580f020eac0e560e000dd10da20d4c0cf60cc70c980c690c3a0c0b0bb50b5f0b090ada0aab0a550a2609f709a109720943091408e508b608870858082907fa07cb079c076d073e06e80692063c05e605900561050b04b5045f040903da03ab037c034d031e02ef02c002910262020c01b60160010a00b4005e002f0000) else (if page < 7 then (0x1b20d106483172418e0c5044f4832418e0c5d9064831c18bae0cf063821f9c19e0c9063eb833c1920c7c9062821408baa0c90628116000c105f02f01700b00506082f81780b805802800810006082f81780b80580102020c10508106020c10588107041620a1020c041820bd020c041820bf020e082fc162041fe06002fc1740ae04f00fbfc17e0af04fff82fc16e09fff05f82dc15ffe0bf05d827ffc17e0bb057df82ec15e09fff05f82ec16f7e0bb05b827efc1760b7057ff830417e0afc105f82bc13ffe0c105f82df0417e0b7057e082fc17609fff07d82fc177f40be05e02ec1640aa04d7d02f81780bb0550268075f60bb04d80efec1760ab01dfd82fc17603bbf05d826c0777e0bb05580eefc17a0bb01dfb02f81700b7059029812dec0be05c02dc1640a601b7b02e016e0b2053025806dec0be05b82c814c09601b7b82dc14e037f705f82dc06f7e0b705380dfdc1720b701bdf82e416e037c005882b81580a804800c3c41820b1054f883041620adf105882b4153620ad0548247041620ad054f883041620aff105882bc153e20b105782b6c415e0ad054f883bc1620afee05f02c015e0aa05300bbb81600af055029811c02e,0xdc10d920d630d340d050cd60ca70c780c490c1a0bc30b6d0b160ae60ab60a870a570a2709f809a209730944091508e608b708880859082a07fb07cc079d076e073f071006e1068b0635060605d705a80579054a051b04c5046f041903c3039403650336030702d802820253022401f501c6019701680139010a00db00ac00560000) else (0x3841be0dd068f0837c1ba0d98083fc1c20dffe070037c1ac0ce04f017bfc1be0cf04fef836c19e09fff070837c19ffe0e106f836e020fd0708377f01ba0da06a033013805cfd06e833413bfa0e106e8277841ba0cd04efe83841ba0cdfd07083741abba0db0668277f41ba0db066f083741b609dfd07083741b7c20dd06d8337e81bc0dc06d832813405a8083e41c20d9f806c83581a80c804c0163e41b20c904cfc83841b2099e106c8324133f20e106c8327841b20d504cfc83841b20d5f906c835c133b20d70648267841b20d704cfc83841b20d7f606f03601ae0c604b015bc41c20d1048f883841a20c9f1070834419be20d10668327841a20cf048f883841a20cff1068833c193e20d10678337b81bc0d0067832818c08eee06f034019e0ca063013b781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013b7c19e08f027f603701a00cd0650230099da0cd0628237b41ba0cd062e8833418a08ddd068833418b9a0cb06282374419a0cb062ed833c19608bdb0678334197d00d8068032418c08802474832418a089d90648314113d20d90648317441920c5044f483441920c5,0xdbe0d8f0d600d300cda0cab0c7c0c4d0c1e0bee0b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f109c2096c093c08e608b708880859082a07fb07cc079d076e073f071006ba068b065c062d05fe05cf05a00571054204ec0496044003ea0394033e030f02b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000))) else (if page < 9 then (0x10007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907b83a41b3f20f707a83a7f81f00f7079035816c076fe07b83c81cc0d605b01dbfc1ee0d705bff83dc1ce0b7ff07b839c1aff20f706b82dfe41ee0e705bfc83dc1ce0d7ff07c83dc16ffe0f907b835ffc1f20f7073fe03e01ea0f207203500e90007883b81d80e806801c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec0740340160070f107683a4163e20ed0748347c41de0e9068f883bc1da0d1f107783b41d3fe0f107782bffc1e20ef067c041fa0f1076fe83b419a0adfd076839415be20ed06682b7f41e20ed056fe83c41da0cdf1076839415be20ed0728337f41da0eb056fe83b41d60cdf107683ac15be20ed0758337f41e20ed075fd03b81d80eb06502a80d5f00e907303901900a80347c83a41920a9f10748324153f20f107482a7e41e20e9064f4839c1920a9f9074839c153e20e907382a7c41d20e7064fc83c41d20e78003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00307083741b20a1,0xf510efa0ea30e4c0df60d9f0d480d190cea0c940c3e0c0f0be00bb10b820b530b240af50ac60a970a4109ea0993093d08e6088f0838080907da07ab077c074d071e06ef06bf069006610632060305d405a505760547051804e904ba048b043503df03b003810352032302f402c502960267023801e1018b013400dd0086002f0000) else (if page < 10 then (0x19a04dc9024df80fef407b72039b1018d780beb405b5602ba9014d3809e9404b46023a1010cf807e7403b3601b9900ccb805e5402b2601391008c7803e3401b1600b89004c041fc0fc07c03c01800808083f81f80f007003001010107883841830107c83841830107c83c41830107c83c41c30107e83841830107e83c41830107e83c41c30107e83e41c30107e83e41e30107f83c41830107f83e41c30107f83e41e30107f83f41e30107f83f41f30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07eff07d83dc1bf0007e83e81e80dc05e01f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f41ea0ed06ec041fa0f5076fe83ec1ea0edff07d836c177fe0fb07582effc1f60eb06dfe83ec1b60bbfd07d83ac177fe0fd07d82effc1fa0fb06dff83f41f60eb,0xb090af40adf0aca0ab50aa00a8b0a760a610a4c0a370a220a0d09f809e309ce09b909a4098f097a09650950093b0926091108fc08e708900839080907d907a907790749071906e906b906890659062905f905c90599054204eb0494043d03e603900361030a02b3025d020601d701a701780149011a00eb00bc008d005e002f0000) else (0xe004c024c0c0018ac04c024c058018fe05b02400fc0360087e02d812007c01b0043e016c09003c00d8021e60b604800d80216c09003980d8021e00b604801c006c010e005b02400c00360086702d812004e01b00433016c09002600d8021900b6048012006c010ba05b02400740360085b02b81200360170042d815809001b00b00216c0a804800d8050010c80518240090010b6051824006c010b604800d8046010b604f024006c01e0085b027012003600e0042d813009001b0060021fc09304801f8021f809304801f0021f009304801e0021260900398043c01260900380043801260900300043381260900270043301260900260043201260900240043001260900200042d812609001b0042d81200360098042b81260900170042b012609001600424c1200230084f024c12001e0084e024c12001c0084c024c12001800867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afa2051,0xc380bfc0bc00b770b2e0ae50aa90a6d0a2409db09920949090008b7086e082507dc07a00764072806df0696064d061105d50599056a052e04f204b6047a043e040203c6038a034e031202e302a7026b022f01e601d001ba01a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x3c01900a30380123801900a30300123381900a30270123301900a30260123201800a30240103201740a302400ebe015c0a303c00bb2015c0a302400bb201580a302400b3201500a302400a32014609e024007b2014609c0240072b814609c0170073201460980240062b81460980170063f81f809303f01f3f81f009303f01e3f812607e039ff03c012607e0387e03c012607c0387c03c012607803878024c0e6070fe070024c0fc060f8070024c0f0060f0070024c0e0060f8067024c0f004ef0067024c0e004efe066024c0fc04cf0066024c0e004cfe064024c0fc048f0064024c0e0048fe057024c0fc02efc057024c0f802ef8057024c0f002eae04981cc05de00ae04981c005dc00ae049818005dfc0ac04981f8059f80ac04981f00595809303980b3c015809303800b38015809303000b33815809302700b33015809302600b3f812607e011fe028c0f8013f004981c0047e00a3038004f80146060009e4028c090013ae04980b80475c0a3017004eb012602c011ff027812607e00f7e027812607c00f7c027812607800f78027812607000f56027812602c00f4f024c04601efe04e024c0fc01cf004e024c0e001cac04e024c05801cfe04c024c0fc018f004c024c0e0018,0xe4a0e0e0dd20d960d5a0d1e0ce20ca60c6a0c2e0bf20bb60b7a0b3e0b020ac60a8a0a4e0a1f09e309a7096b093c090008c40888084c081007d40798075c072006e406a8066c063d060105c50589054d051e04e204a6046a042e03ff03d003a103720343031402e502b60287024b020f01d30197015b012c00f000b40078003c0000) else (if page < 13 then (0xe6065ce065f605b00ddb025806ef816c037740b601bf605d02ddd02d812ef81740b7dc0ae017ee057023d902b811ee815402b6c0aff408203d8203d00ec101e80b7e80f4077e80ec05b0407a03bf204101cc101c80a7c80e406fc80dc05304072037ea015ea0259402bd407be8057a80e7900ae6015e40679405a025ca029012da029012d6023e806402b2c03600b9600f005d600f005cb006802fc01a00b8e00f003ce00f003dc01e007f004801ea00d002cc0173003d801e6005b002f002f6a3abf40396f16381eec36ce98342ff032014607e0247e032014607c0247c032014607802464028c0e6048,0x7540740072c070b06ea06c906a80687066606450624060305e205c105ad058c056b054a0529050904e804c704a60485046504440430041c040903f503e203ce03bb03a803950374035303330320030102e002bf029f027e0260023f021f020001e201c301b1019f018e017c016b015b0143012b011300fb00e300a7006b002f0000) else (0x6082e4133f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094f504afa82969412bea0bdbd04ade8297d417372095bd05cf282b414bca0a9052d682a414b660a3ab051d3828e94147aa09d04aea826412b3a09904ad9824e6c1272e09395049d5823c1173608f045d582341171e08d045e3823c10f2e08f043cb822410f1e089043d1824e8c1172608ba3043c9821e8c10b26085f207502af903a8197e81e40ebec0e7d40e7ec0d604bde06b015fb03781af681ac097bc0da06bde067013f7037819f781a40cfb40ca025ea06d032e90328097a81a40cbb40d2065e6067d6067,0x727070506e306c1069f067d0634061f060a05f505e005cb05b605a1058c057705550533051104fc04e704d204bd049b047904570442042d0418040303e103bf039d037b03590337031502f302de02c902b4029f028a02750260023f021e01fd01e901d501b40193017201510130010f00ee00cd00ac008b006a0049002800140000))) else (if page < 15 then (0xa2049022810c084d506282f01700a3e106082f81780b80580102fc0fe04001fc0f406903380fbe01c008003c81d00d006102f01600a003801071409a049fd07a8357f41ea0e5f907a8357e41ea0e5fd07c83d7dc1e7f60eb055f683ac197ee0e7063f7839c18fee0ef073f4839c14fee0e9073f6839414be40ea0730390145e60a3eb051f3828fac1cfca0a3eb072f38397ec1b60cbdf06d826fec1be0dbdf06d832f741b609bdf06e836f5c18e097df06b825f641ae097f706c835f641ae0c7df06c835f641aa095d906a8317741b20d5f206d03581a8092f3049ed824f5c127b60d7d5049ed83575c1abc80d4066032018a084fd05e8277f417a0adfd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe4172099f905c82a6e4152099,0x93808fc08c0086a0806076f074c072a070806e606c406a2068d066b06490627060505e305c1059f057d0541052c0517050204ed04d804c304ae048c046a04480426040403e203c0039e037c035a0338031602f402d202b00274025f024a02350220020b01f601e10198017601540132011000ee00cc00aa00880066004400220000) else (if page < 16 then (0x1fa0e104f8274127b00b804c824c122018a0030010004101e00e005e020e1067827c126091be02000fa07402d80f007601db002000fa061027813408201f8e02700f605b01e008003a0148e02700b803c010007402800bdb46af04981e40c2059fd07d03e41b80c103e5841f809c04001f40f405c01e008003a01aaa8093c105b810406ff20e706c034019e0c90440122c0080030817009e04d010007ef814009f049823af80fc04001f40e806102680f005bea0e805802a414dd40da066032c1150007e83c41dc0e806783340e12c03881b007803b01780b4049d80c105682a411802c8003c81c20d4067833418209904901838a0cd064f903bc1d20e4055828bd01820bb05b829012900070836c1a00cf06682800c1e40ef072033c15e0a29702b80dc03e01800bc04c00bcf057828812408f0424700fa06101e008003a0140064001f20f607a03241700788f017807c02000f806802db00c105b827c13208800c5c010007103701a00a0030b002000c205e02e0140041e20c905c02b41520880147082e013a09904b0220031820b804f826412c0940440063c81be0d4067827c1250007e83e81e80ec05d81f2000fd07d03d01b80bb03e5c028013a09904b02200312c01e00c005a02a01200325c06e01f00c005e02a0134001fa0f407883701780ad03e7082f813e09a04b023803d0007f83f41e80dc05e02ec0f90007e83d01b80cd05e02b40f90007e83d01e20dc06682f00f90007e83d01d80dc05d81f2c008003081780b00500105f810007f03d01d80bc03eb802000e206c03401400617804001e40ec06802c00e3a01c5c1470007083781a00cd0518280132060d906b82e016e0a301b6f02f814009f04d025bc41c20d406883141470007e83c41dc0cf06682c00e1f80f807a8350147c20da06c828c133520a004c8258128091,0x14f514b91470140c13d0136c130812a4124011f411ab1120110810d9107610120fd60f650f290eed0e890e250ddc0d5e0d3b0cf20ca90c450bfc0b980b4f0aeb0a940a3d09e70990093908e3088d082a07e1078a073306dd0686062f05cb0575051104ad044903f2039b034402ed02960271020001b7016e012500c1008500490000) else (0xc645f7bf45d3bf05d1bec5cfb9c5a7b50581b4c57faa808604200180097e04001fc0f407602780fae013e09d04c8258111b80c104e82681331e04f017807c037010007c0340198003c41d80d006782bc123bc0cf05f02ec1440a004f826c132084bc03e010007903b01c40ca038bf02000fe07d037017807c03b8003fc1c20dc06783341417808e03e01b808003e01e40ec07203001680ac03c01c008003a01a00a004af00f804001e40e805f02b80e22007102680bc0400110070032f807f03e81e80f205c01e5801c008003881840bc04d0100076fc07f03e81e80e205e01f00bfc419a0c105682a811802ce606b032018e086a082ec10007d03a01b007803b01800b4049700b005482981480888003f01c20de06d03601a80d00667f83e41ec0f2070837c170092f907903841b40d90497e83c81c20dd06b024a000fd07d03e41b80bbff079037c1a809f0497f83c81e20ef072028bfc1e40df06a033c125b00c104e82641100189d01e807c03c01d80a8035d00e0606a0325e00fa07903a0184092038014fe03b41ce0cc0565f81fc08003f81f40f207203701980c805e02a00f80440128083f81f80f1060824c0f9f008003c81d80e806102f01600a00380107483941780b8049f702f81600af053023ba41ce0be05c02dc127fc0fc07d83a8127c20b704c824c1110007f83e81c80be05d82dc15e0ab049fe03e01ea0e4049f202b01500a5049c001ee0f1076039c1600708003f41e80f107582ec0f9c50728337e41da0e505e024f8a0e5064f502b81580ab049d4024c0510007e83e41e20ee07283841760b803e01e00e10007e83e81e80e605f02ec15e0a504981f2740ba03f816c07c03c01d80c803bc00c004001840bc05c028010407c03001050018008002080f8060020dc05e0274126091,0x148c1474145c1444142c141413fc13e413a5134e130512c9125812011184112010bc10650f720f0e0eaa0e530de20d7e0d280cec0c610c180ba70b440afb0ab20a680a1f09d6098d094408ed08bb0857081b075c0705067b063f05f605ad0571053504b7047b043f03e80391036e0332030f02d302b10219018e011d0093003c0000)))) else (if page < 20 then (if page < 18 then (0x23e08a02500a803400e006002f1c17e416c0ae01b00bb1c17ec16c036c6c5f905b00db1a17dc15c02ebf45d105600b2fc173c15802cbf05cf05400a33018dc17403aba45a9051008ae8169c144022e086d907003680c005add86c106d03580b4056db86b106b03500ac054db46af06b03500ac054db06c306b015b571a6419c04ee5c70307303900cc064e58717073019b961c0c1c8064e2c6ed0720193821b6c1b405ae046d906d016b761b0c1b405adb46b106a0153611a641a8054d5c6850660132c015541240900090042bf1554124012afc5550480043ab1d041e0070e5e0f003875639683a80d5d00e2e0ea03557e045021810800a0030012aa022810800a0025540450218014006d0c65b0640123b51d041e4072eae0f203971419c0c0e28138081c5060013b880bae200eb880b6e200dbb583f80fddac1f807ceac72fe086ddd80699d6468bd60689d5c687d14661d1065fd0c65dd0865bcc0639cbc637cb8635cb4633c685f9,0xb520aee0aa20a700a3e0a0c09da09a809760944091208e00894084807fc07b0077e074c070006ce069c066a0638060605d405a20570053e04f204c0048e045c0437040503d3037a033b02fc02ca029802730250022d020a01f401de01c801b2018d0168015001380120010800f000d800c000a80090007800600048003000180000) else (if page < 19 then (0x17c04001f40f407103280f38813608f015c070026010007c0359a0bc05682a815209101675638183900fe0710378192fc08003f81cc0dc03ee204d80fe06701f00e005e016eac71707503980e206f017cb00e206501d80bc05bd58e060e403881bc0c802feac70307201e40e206a034d4405e02200f804801e004eac70307201c40da066016de010007903a01c80d006002d015009003800c004aaa021009e02f0078013ab1c0c1c807f037819009fd042020f206081f80e4070eac70307201a80cc064ae04001fc0dc069033817807c030017803af808003e81d00e206b01e00ef901a80cc02d012808802400a0037c02a010007903b0194070030014809a000fd07d03e419a0bb03e5601b00bc03e01d80c005a02000f807402c00c9602b007803001680a803a0058e027007802000e8068022005e4071036819805a022009002800c004bc82b007803001680a804001d00d00322009002480c00400110070033c81cc0e406682f01760b00568290145ce0c905c02dc1520a40447f027810007f03b013c07c02f010007c035ce0c705c02c01520a4ee05f02bc15a0a9051024811c084eac70307201bc0c804f017f883341600ad0548276aa021009e01f0078012e815803e01d80c005a02a012008003a01a0064a015006801800a404c008f207883bc1c80cf0517c83c41dc0ec06802c3c41d80e7068033c1600a9d805c027c13a09904b47013805c020808003a01a00ce002b00d804101d80e005e02d0120082800c005d820008203b01075638183cc0c97807c02000f207603a01240717807c02000fa07903881600920389402a009203801800a404c0249d01fc0fa03e01e00ec05e02d00f8076c00e004001fc0c20580278124041d40da066032c115fc0f807b83981adc80d406603201680ac054011004abe07203501980c802287808802400a0030012820ea03d01b80d806b02500aafe0e603b01b80d0067023009afa0da03d01780b805b025006ac20da03d01780b805b025006ac20d603b01780b0057023005afe0d603b01780b0057023005af207401e00e006402400a5040e803c01c00c8048014,0x183d17e61775171f16c6167c161815bf1575151c14c3146c1413136e132212c912701224119a113610c7104a0ff30f5c0ef80e940e180d9a0d360cb90c630bd90b900b200ac70a7e0a32099b094408fb08b2085c081307af073206db06a9064505d4057004f2048104450409039a0350030602a2023e01da0176011200ae00570000) else (0x3b817c0af055029811d55018009e02f013c08203c01d80e006002d010007c03b7807c01fc0fa07902480e006fc403f81f40e203001780b78813602f815c082026b0038010007d03081780b002000ec6013005801c00dc04001f00c8052f80fc04001f40d806102a80f28203c01d80c005a02000e802ef813a07e02000fa07a03a00f807803b015008403b7c07e02000fa074030816c07803bbe03f010007d03d015407801dbe047013808003e816c07803b0100076aa002800c004e106682f013a0990460073c41d80e8068033c15e0adaa811c04502100b803c016808003a014ee06f033c19a0c6047013b8812e038819c07c03001780b73c17c0b005782a814d800ae04001b809e04101f00f006e02f014807ff81f007f03e81e40ec05e02c010407c03b01c6002000f207602c010407c03c01b807c0337004001fc0e206c02781340617e07f02000fe07a02b80f806e01f8003841bc0d00648304132060c9062830417009d04c82580311f07f033810007f03901b80c805e02a014009e04d01f008802400e9602b009a04501e00c005a02a01247813c05e01f00ec04001f00e803bc41d80e807083401820b0a704b819c07203701780a8050027812407c02f00d805c01c00a0025540a7047819c08a04201b80bc05002780f804001f00258010006102f01700920450104001e40ec07403081780b805801c00825c0ae02780f806002f015009bb5840418207c03c72035019006e02f013808802400a00247013805c01e007c03a0140067141820b701bf101820bfe200cef808003f81f40e206501dff03e41ec0f007403801b00c005c02000f140060020008203e01d80dc06140060020008203e01d80e0061c407002b810007e038818006002f00fca015007103280e00600290135f010007d03c81b00d603c01df803a01800b805702b01520a605200c3c81d40e405b82a414ffa0d505e02e01640a404ceec34c83681ac0d4eac70303881bc0c802fb802000e206e03401340617c04001f40e806c02e00f2fc08003f81e80e206701f00dfab1c0c0d40660324b00e206501e00c005a02aeac71707281c40de02fec05e02b415209104600b2e008003a81c40dc0650184b80dc03e01800bc047c40a082b80f6030017808003e00e,0x19b6196d18b9185517fe17b4174316d2166e160a156514f41490141213e0138a133412b4125e11fa11b1111a10830ff90f950f240ec00e5d0d840d130ca20c4c0b730abf0a5b09de097a093b08bf085b082b080807f2079b071106ad064905cb056705030486043d03e703a8035c030502ae024a020b01b40168011200bb00710000))) else (if page < 21 then (0x220071030810403e0110070033fc1fa0f106002fc16e0ae04081e6000fd07a03c41b80ad9d02e80f403e01d80a80350007083781aa0d0062c7013805c02080ec04001f00e8067201800ba05702b013806c026810407c03801800b40520208003f41f40ec05c81f27013009304801040435809c04c024c08202c010e342e7830015c0ac03601040760380120082000fd07d03c41c20cd03e710126081ff07582f81760ad049fe03301780ad04e824c123c408003c41820b805681038810007f83e41780a9049f083341780ad04e824f000e804101f00f0070032018009003a01b006fc839c17c0b7057824e000fd07a03c41c20cd05df5638183900f206a03480a6000f1076039c1a00be05c02dc150093c003a010407c03c01c00c806002400e8067f81f80ea05f02f01760ae056024e000f107703b01a00a9ae0498240082031016f783ac17c0bc05d824fc41d00b705782a4149fa0f905d82e0148093fd07082f013a0930467102000ff07b03901780a904981fbb41d60be05e02ec127c408003f41f20f707a039017809303e7140ca04de203e81820bc055024f811abc1b40d606a6d835783581a95f81200120087101fa0f106082f81700b0f107382dc15a0a901471008203fe806ed03501980c92805401c40ce03701800a4049c08d63c80cc064031412b1804c016006e02000f8064029e20e406a034419e0c50424b80dc03e01b80c005e02a014ff83e81f20f207082f816e092b002000c2058027812404001fb4c09c00e5ce051008ae8028813c02200f70435883500c205f02a013f821ac41f80e006a01f40f206102a013c09a03c0168083f81f60f20750368175ac09e04c025c10de20ed05b82bc153b80bc04e824c119c506002dc06f7c07e02000fa07a03280f005bc40bf03f80fe07d02c815c083dc0be05802bc15408e,0x14ee148a141a13d01379132f12be120011b6116d1117108a103310100fc70f710f1a0ec30e7a0de30d9a0d430cea0c6c0be20b720b280adf0a960a4d0a0409bb094a090108830860081607d707a50773071c06d306b00671060d05f505b9055504ff049b043803d403af038a034b02f2023e01f501b9017d0141011100ad00490000) else (if page < 22 then (0x23c09e02b813c07c02000f806401dd58e06170078039010007d03c81c40dc05001877039c17c0bb05802bc144092047021005dc20d106782d81200360087903841be0d4067824bf01e20e8070830016c0ad048020007c03801b0043c81dc0e405f02c015e0a9051024811c084fe06002000fe076037017808203e01e00e0061e40d406782f81440a004f82741240848003f41800b6056024010007e03601ac07803801b00c00480108003f41800b6057024010006b01e00e006c03001680430015c080037010407c03c01c00c005e02a0074001fa0f907403841920c18003a01c20c906082d812008103f80d8021e40f1077839015e0a2eac7032aa058419c08404001fc0dc06402f014009e04d02080bc0090007883b81d00cd06082d815209001b00428007f030810407803801800bc0416c09002000d8021d58e060f807202000fe07d03c81d80e206e02f01600a004d01c4001fa0eb074033c16c09003800d80210007f03e81b80d805e02d813407d7c07e02000fa07a0360173821ac41a807f02f815009f0007703b419a0c105b02a412007001b0042000f1077034019a0c105681c2000fd06782f816c09003f00d8021fe0fd07703781820bb03f4001ec0ee06782f816c09003f00d8021dc0ea074033c1980b605802b012007001b00439416c09001b0042d812006501b0043e41d00e1067832418c088eac72d07b03c81dc0ea074039018c0a60517903c41c80de06a033c1940c6062828811c084d505b024006c010e086b106b81680a96c09001b004000b6c09002a80d80216c09004280d8021820b604e826412008b02080d80216107e83e01920c105b024010007f03c81c40c203600870435883500fe06102f81538a0f005b02400a204f01b0042e915fc16c0a204e00d8039c141e5820b6050827c06c0180087141980c805b024006c010b6048022410e0360140060021c4059f2e38183ac0e206902280a6f008003e81e40ec06801c79035019e0be050027c134092047007bc81c80d606a032018a0bc050027c13a0940490073c81c20df06a027c125f80fb07903a817409bfd07a83301900c5042704359e002b810006e02080f807803801800bc04c00ee086b10b0035010006102a013c09a02000ec001fe0e106a834019e0c5be03f010007d03d0170067c10d620d402d01580a99e0a204f824811e084,0x1ac21a5119b7192d18d7188e17ea176016c9164c158014ce143713e01355130c123111a6113510f9102b0fad0f3d0ee60e8d0e020d9e0d2d0cd70c590bc20b860b4a0af40a6709d009940955091908dd08a10831077f072606c20669065105fb05a40541052b04d2047b03fe035a031102c8027f026701d0014300ec009500490000) else (0x1fe0c105b02b812008403500d806002d0087f830416c0b104800d8021fe0c906082d81200360087f830416c09002700d80216007002d812007d02780d8040010ff05b024006c03101080425c0ff06002d814009f04e824006c03000870435895501a805400f80740360170025b02400c205102780d80216007002d812008003e81780a00360100042000c105f02c013a099ff05b02400e203600853c1c00b604f024010005002780f806c0108003fc1fa0f907903b81c80de06a033417e0a204c824ae00cf06482d812008003881b80a00360188043fc1c20b604800d80213c09c02f017007c03c010007c03a01a0070032e00f006782d812008003e81e40dc06802800d80210007c83841bc0d105c02d814009001b0042d812003600c8042e00c105b024010007103701a00a004d01b00438a10107c83841bc0dc06682800c1f20e106f03701a00a00307141e40f107083701b00d406802801240608003f41f40ec06e01f2e00bc05b02c012008003881b80d005002680d8021f60f207503841ba0cd05d4001f20e906f02d812007e01f80d8021fe0f2070837c1a80928003e41e40e106f034019a0a00490182aa00bc03e00f0027703ac17c0b6057824011c0360188042d8120071030814406c010,0xe790def0d990d430ced0c7c0c260b9b0b1b0ac50a3a09f009a7091c086a07d2078906f2064d05c2058604ee047d0427039c035202ad025701d90190011200d300560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1441 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6985 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank) i else 0x8000000000000002004040000001001000000400000000000041200000010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6986 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6986 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6986 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6986 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6986 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6986 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6986 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6986 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6986 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6986 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6986 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6986 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6986 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6986 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6986 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6986 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6986 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6986 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6986 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6986 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6986 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6986 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 33, refAt (1408+i.val)<6986 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1441) : refAt i<6986 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6986, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1441) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6986, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1441
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x382b98000e0aea000385608000e0aba000382ad8000e0a7a000385198000e10e6000384758000e10f60003847c8000e110e000384478000e112a000385138000e15860003846c8000e0c1e000385958000e12c2000382b88000e107a0003855c8000e156a000385588000e0a7e000385528000e151a0003844b8000e1122000384448000e11f60003843e8000e11da0003843a8000e11920003803e8000e068e000380018031609a600c5849c80316140200c582ac80316154600c5841f8031606da00c5825280316056200c58383803160e2600c583b382a4200070b1b0001c1554000705270001c15cc000705750001c2b040007055d0001c156c0007053d0001c28cc000708730001c23ac0007087b0001c23e4000708870001c223c000708950001c289c00070ac30001c23640007060f0001c2cac000709610001c2cfc0007007d0001c0d1c00070b2d0001c155c000704f30001c2b6c0007065f0001c13c4000708a30001c2cf400070aa10001c2cec000705710001c20f400070b230001c22c40007089d0001c0464000700030062c1a04018b05150062c1a54018b06990062c1a6c018b08dd0062c00e4018b05790062c10cc018b08190062c1154018b04a90062c1d74018b04850062c209c018b03030062c1b1405d9003982b7800e615b600398030800e61662003982ba800e6154a003982ae800e60ab60039829e800e6146600398439800e611d60039843d800e611f200398443800e6111e0039844a800e6157200398559800e6142600398292800e604a200398597800e602d6003981108084a00070b230001c15bc00070adb0001c2c6c000705550001c149c000705730001c15d400070ac10001c15740007055b0001c14f400070a330001c21cc000708eb0001c21ec000708f90001c221c0007088f0001c225400070a270001c2b0c000708d90001c183c00070b2b0001c258400070b3f0001c01f4000703470001c2cb4000705570001c01840007065f0001c228c00070b3d0001c2a84000705690001c14b40007052b0001c2cec0007052f0001c2cc400070aa50001c2ae400070ab30001c284c000705710001c20f4000708cf0001c2a34000708970001c2244000708b10001c2634000708bf0001c042c000704270001c1144000703910001c0e54000701410001c1494000702510001c2cbc0007016b0001c062c000701950001c04dc00070003001cc148c0073048d001cc122c007307eb001cc23bc00730039046a4000e0aea000382b98000e1162000385608000e0aba000382ad8000e0a7a000385198000e10e6000384758000e10f60003847c8000e110e000384478000e112a000385138000e15860003846c8000e117e000385918000e0ade0003856d8000e00c20003832f8000e09e2000385958000e0ae20003841e8000e0a4e0003855c8000e156a000385588000e0a7e000385528000e151a0003844b8000e1122000384448000e11f60003843e8000e11da0003843a8000e1192000382528000e08460003841f8000e09de000381758000e05d2000382ac8000e1172000384ef8000e11de00038001803160c6200c5832480316018a093680a0c15e4028304810588404661646011982b78046615b60119858d804660aaa01198293804660ae6011982ba804661582011982ae804660ab60119829e804661466011984398046611d60119843d8046611f20119844380466111e0119844a80466144e011985618046611b201198307804661656011984b080466167e011981a380466165a011982ab8046600c20119845180466167a01198550804660ad201198296804660a560119859d804660a5e0119859880466154a0119855c80466156601198509804660ae20119841e8046611620119808c80506131a0141845f805060216014182138050602660141822880506032a014181ca805061672014182bc8050609020b10808cc2c8c0233056f008cc2b6c02330b1b008cc155402330527008cc15cc02330575008cc2b040233055d008cc156c0233053d008cc28cc02330873008cc23ac0233087b008cc23e402330887008cc223c02330895008cc289c02330ac3008cc23640233060f008cc2cac02330961008cc2cfc02330347008cc2cb402330557008cc0184023304f3008cc228c02330b3d008cc2a8402330569008cc14b40233052b008cc2cec0233052f008cc2cc402330aa5008cc2ae402330ab3008cc284c02330571008cc20f4023308b1008cc227402330681008cc1454023308dd008cc032402330195008cc2ce402330579008cc10cc02330819008cc1154023304a9008cc1d7402330485008cc209c02330303008cc13bc023306c5017640326026600c9809a80326021200c9808c82a0a00fb0b3d003ec15a400fb0adb003ec228c00fb052d003ec14ac00fb0b3b003ec14bc00fb0b23003ec15bc00fb0b31003ec15d400fb0aa5003ec157400fb055b003ec14f400fb0a33003ec21cc00fb08eb003ec21ec00fb08f9003ec221c00fb088f003ec225400fb0ab9003ec2acc00fb0a13003ec2b0c00fb0ac1003ec2ad400fb0ab1003ec14fc00fb0a8d003ec225c00fb0891003ec222400fb08fb003ec21f400fb08ed003ec21d400fb08c9003ec289c00fb0573003ec22c400fb0565003ec24f400fb0965003ec2d0400fb007d0064c030c019301330064c04d4019301090064c0464150500c385588030e156a00c3859d8030e0a7a00c3829f8030e0ab600c382ae8030e0aea00c385528030e151a00c3844b8030e112200c384448030e11f600c3843e8030e11da00c3843a8030e119200c382b28030e12ca00c385608030e146600c384398030e11d600c3843d8030e11f200c384438030e111e00c3844a8030e144e00c385618030e0ae600c384588030e127a00c385958030e0ae200c3841e8030e164600c382938030e15b600c3855c8030e032a00c380a08030e012a00c3806c8030e019200c3806182b2616720ac982ac82b260ace0ac982bc82b26107e0ac885a0c2ac41681) (ReplayFast.packedGroup 4 0x7d8561801f6107a007d8293801f60ae6007d8560801f610f6007d847c801f6110e007d8447801f6112a007d8513801f611b2007d8307801f612c2007d8566801f6072e007d817c801f609de007d83ea801f60ac2007d82b4801f615b6007d8295801f61676007d8297801f61646007d82b7801f61662007d855c801f61566007d8509801f6156a007d8558801f60a7e007d843e801f611da007d843a801f61192007d8458801f6113a007d83a7801f605ca007d846e801f60aca007d8085801f6127a007d84b2801f60146007d8061804ca00070b3f0001c228c00070b3d0001c2a84000705690001c2c8c0007056f0001c2cec00070b310001c15d400070aa50001c15740007055b0001c14f400070a330001c21cc000708eb0001c21ec000708f90001c221c0007088f0001c225400070ab90001c2acc00070a130001c149c000705730001c2b0400070a270001c2b0c000708d90001c183c00070b2b0001c2584000705710001c20f400070adb0001c2ac400070a8d0001c225c000708910001c2224000708b10001c22740007053f0001c14b4000704f10001c000c00fb0b37003ec03a400fb00e1003ec028400fb00a9003ec23f400fb0561003ec0d1c00fb0af3003ec2b3c00fb0adf003ec134c00fb0451003ec104c00fb041b003ec046400fb0395003ec1d5c00fb08dd003ec15dc00fb0141003ec1a4400fb0157003ec1a8c10550003859f8000e16760003858d8000e0aaa0003837f8000e0a4e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7d82ba801f6154a007d8546801f6112e007d8448801f61112007d847d801f611ea007d8387801f61656007d82b8801f61146007d859e801f61542007d821b801f60a5a) (ReplayFast.packedGroup 0 0x7d859f801f60006007d82ae801f60ab6007d829e801f61466007d8439801f611d6))))
def a0 : List (Nat × Nat) := [(1,0x3fc1820b604800d805a010), (28,0x38016c09003e81e80d804f01e00d803a010), (62,0x3fc1d60c105b024006c010), (100,0x70435885381a80ce03701ac0bc054028013c09200e), (160,0x2000ff07603ac1b80b604801f006c010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x895009bc289c026f0ac3009bc2364026f08bf009bc01f4026f0563009bc06b4026f0b23009bc15bc026f0adb009bc0944026f065f009bc14fc026f0ab9009bc228c026f0003009bc22bc026f083b009bc2acc026f08cf009bc2a94026f06a3009bc267c026f0211009bc085c026f0567009bc1424026f015d009bc148c026f08d5009bc0e34026f029901eb4031615b600c5803e803160ac600c5832f803160aea00c582b980316116200c58560803160aba00c582ad803160a7a00c585198031610e600c584758031610f600c5847c80316110e00c5844780316112a00c5851380316158600c5846c80316117e00c5829f80316157200c5845180316000600c5845780316107600c58595803160ae200c58591803160ade00c5855980316119e00c5855280316151a00c5844b80316112200c584448031611f600c5843e803160a5200c5825880316095e00c582bb803160af200c5835180316035a00c58062804de15420137808c804de0422013784cf804de042e01378284804de02d6013780ae804de0ace01378291804de154e0137846a804de0532013781c680f5a023308a3008cc000c023308ab008cc2c8c0233056f008cc2b6c02330575008cc2a9402330a8d008cc225c02330891008cc2224023308fb008cc21f40233055d008cc14f402330a33008cc08840233021b008cc2ce4023304e5008cc016c02330061008cc2cdc02330559008cc2cd4154d00c58595803160ae200c58257803160af200c58258803160aee00c583518031615b600c5832b803160a5200c5803e803160ac600c5832f80316158600c582ba803160aba00c583ab80316114600c5800180316115e00c5845580316107a00c58591803160ade00c5855c80316156600c5855880316154a00c5854680316112e00c5844880316111200c5847d8031610fa00c582ad803160a7a00c585198031610e600c584758031610f600c5847c80316110e00c5844780316112a00c5829f803160fa200c58208803160ad600c5856280316142200c583ef8031609ea00c582728031600b600c5803080316043a00c58078803160ab200c585538031609f60aee803ec15d400fb0573003ec22c400fb0ac1003ec157400fb055b003ec14f400fb0a33003ec21cc00fb08eb003ec21ec00fb08f9003ec221c00fb088f003ec225400fb0a27003ec2b0c00fb08d9003ec22fc00fb0757003ec2ae400fb08a3003ec14b400fb0ab1003ec2cac00fb0571003ec000c00fb08af003ec288400fb053f003ec20ec00fb08ab003ec20f400fb0b23003ec15bc00fb0b1b003ec155400fb0adb003ec2acc00fb0aa5003ec226c00fb007d0062c15a4018b07d10062c1044018b03750062c15ac018b00e10062c15e4018b02510062c198c018b01670062c06ac018b00e90062c12c4018b05770062c0314023306a3008cc14140233014d008cc0844023308e5008cc088402330467008cc0ef4023307f5008cc09dc0ab100e9822b803a605fa044e8070c12bc01c30435022b40316164600c582b78031615b600c5812980316114600c5800180316115600c58598803160aea00c58552803160aba00c582ad803160a7a00c585198031610e600c584758031610f600c5847c80316110e00c5844780316112a00c5855c80316156600c58509803160af200c583318031602ce00c5835180316035600c580c480316044202108061c2c6c018705550061c1584018707010061c09740f6d007d8561801f60aea007d82ae801f60eae007d855c801f61146007d8296801f61562007d8595801f60ae2007d8001801f6115e007d8510801f609fa007d8550801f6086e007d803e8030e0ac200c38189824ba00fb0b2b003ec15c400fb08a3003ec13f400fb0aa1003ec10dc00fb0b23003ec15bc00fb0003003ec22ac00fb0b31003ec15d400fb0aa5003ec157400fb055b003ec14f400fb0a33003ec21cc00fb08eb003ec21ec00fb08f9003ec221c00fb088f003ec225400fb0ab9003ec2acc00fb0a13003ec22bc00fb0adb003ec2ac400fb0a8d003ec225c00fb0891003ec222400fb08fb003ec21f400fb053f003ec195400fb007d0061c14a4018704b10061c12bc018705770061c15e4018701570061c0694018706630061c1a8c018708330061c1ddc018701f90061c13940187005b0061c018401870b370061c03c4018705590061c2a9c018704fb0577401f60aea007d82b9801f61162007d8560801f60aba007d82ad801f60a7a007d8519801f610e6007d8475801f610f6007d847c801f6110e007d8447801f6112a007d8513801f61586007d846c801f6117e007d83ab801f61572007d8451801f60a5a007d8558801f61656007d82b8801f60006007d8457801f61442007d829f801f61076007d8455801f6107a007d8591801f60ade007d8293801f615b6007d855a801f6154a007d8546801f6112e007d8448801f61112007d847d801f610fa007d8476801f610ea007d8464801f608a2007d822b801f609ea007d8184801f60eb6007d8207801f60aca007d8563801f60956007d82bb801f6127a007d84b2801f609f6007d819e801f604a6007d8477801f60cb2007d804182ba20007055d0001c2b0c000705750001c2cac000705710001c20f400070b230001c15bc000705270001c2b6c00070ac10001c156c0007053d0001c28cc000708730001c23ac0007087b0001c23e4000708870001c223c000708950001c289c000708d90001c183c00070ab90001c2acc00070aa50001c2a34000708970001c2244000708890001c23ec0007087d0001c15cc000708a30001c14b4000709610001c2cec00070a130001c2cc400070b3d0001c15a400070aa10001c2cfc00070003003ec23d400fb070f003ec2b3400fb0437003ec0e5c00fb0395003ec115400fb07d5003ec0bd400fb0513003ec158400fb06ef003ec1bc400fb0655003ec29ec00fb0579003ec094400fb007d0061c1d5c0187040f0061c15dc018701570061c1a8c018707770061c1394018700610061c0a8c154d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x13782ba804de0ae601378458804de1582013782ae804de0ab60137829e804de146601378439804de11d60137843d804de11f201378443804de111e0137844a804de144e01378561804de11b20137845f804de0eae0137829f804de157201378451804de000601378457804de107601378455804de1656013782b8804de107a01378591804de0ade01378293804de0af201378128804de035a0137808c804de03120137809b806ae02d601ab801c806ae042201ab8291806ae0d4601ab8255806ae08b6057680c4c03140313007d00c4c2b0c0313057500c4c15740313075700c4c2ae4031308a300c4c14b403130ab100c4c2cac0313057100c4c000c031308af00c4c28840313083d00c4c2a840313083100c4c104408ad0137858d804de0aaa013782ae804de0aea01378552804de151a0137844b804de112201378444804de11f60137843e804de0a7a01378519804de154e01378367804de018a01378561804de0eae0137855c804de114601378296804de156201378595804de0ae201378001804de115e01378510804de0a7e0137841d804de107a01378293804de026e018982bb806260e0a018982078062608b60189822b80626158e0189823e806260956018981cc8062607360189837680626067a0189854880a92026f0579009bc0464026f0575009bc15cc026f08b1009bc2b04026f055d009bc156c026f053d009bc28cc026f0873009bc23ac026f087b009bc23e4026f0887009bc223c026f) (ReplayFast.packedGroup 0 0x4de018a0137856d804de00fa013782b1804de0cbe))))
def a1 : List (Nat × Nat) := [(1,0x1fe0c105b024006c010), (62,0x3fc1d40b6056824006c010), (97,0x78832416c0ad04800d8050010), (98,0x4041fe0ea05b024006c010), (112,0x7f83f41e20ee074034015a070), (116,0x4001e20ee074034015a070), (140,0x5f41fe0b604801f406c010), (155,0x3fc1f80ea05b024006c010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc382b78030e000600c384558030e166200c382ba8030e154a00c382ae8030e0ab600c3829e8030e146600c384398030e11d600c3843d8030e11f200c384438030e111e00c3844a8030e157200c385598030e142600c384578030e158600c385958030e0ae200c3841e8030e15b600c385588030e151a00c3844b8030e112200c384448030e11f600c3829f8030e0a5200c382588030e095e00c382bb8030e0af200c3832b8030e0d4600c383318030e023200c383ef8030e11ea00c380618045e022e0127859b8049e0146012785978049e11fa012780c98049e0f8a012780778049e09f60b02808bc2c8c022f056f008bc2b6c022f0575008bc2a94022f0a8d008bc225c022f0891008bc2224022f08fb008bc21f4022f055d008bc14f4022f0a33008bc049c022f0061008bc045c154d0127856d8049e1656012782b88049e095e012782bc8049e0cc6012782588049e0aee0127832b8049e0a52012785918049e0ade012784518049e0006012784558049e1662012782ba8049e154a012782ae8049e0ab60127829e8049e1466012784398049e11d60127843d8049e11f2012784438049e111e0127844a8049e1572012785598049e1426012785978049e032600ec808bc2b6c022f0b2b008bc15c4022f04af008bc15e4022f0663008bc12c4022f0577008bc195c022f0529008bc228c022f0003008bc22bc022f0b23008bc15bc022f0ab9008bc2ac4022f055d008bc14fc022f0575008bc1394022f005b008bc1564022f0b35008bc2bbc022f0101008bc13ec01e100c58561803160aba00c582ad803160a7a00c585198031610e600c584758031610f600c5847c80316110e00c5844780316112a00c58513803160aea00c582b980316116200c5844e80316158200c5803e803160e9e00c5846e80316164600c582b780316114600c5800180316115600c5859880316154a00c5855c80316156600c5850980316165600c582b88031615b600c5854680316112e00c5844880316111200c5847d8031610fa00c583e8803160ad200c580628045e0af2011781288045e022e012782588049e0aee0127832b8049e0332012783518049e02ae012783bb8049e03d6012782728049e00b6012780308049e166e012780fa8049e0ab20127859a82a9a022f0adb008bc0314022f0579008bc198c022f0b23008bc15bc022f0251008bc2cac022f0571008bc01f4022f0427008bc228c022f07d1008bc1d3c022f0ab9008bc2b0c022f052d008bc2ac4022f0003008bc22bc022f0a21008bc15d4022f053f008bc20ec022f08ab008bc1574022f083d008bc149c022f0aa5008bc2a34022f0897008bc2244022f0889008bc23ec022f087d008bc14f4022f0a33008bc115c022f0451008bc2934022f0513008bc13d4022f0561008bc1084022f0655008bc2c2c022f00f1008bc0404022f0193008bc2ce4022f04e5008bc016c022f0061008bc1564022f0b35055340316165600c582b88031600fa00c5821380316114600c583e8803160e9e00c5855c80316158600c5829680316156200c5800180316115e00c58510803160aea00c5829f80316107600c582ae80316107a00c5829380316163600c582aa80316095e00c58565803160fb200c5852680316164e00c582898108200fb0575003ec14fc00fb0ab9003ec228c00fb0003003ec22bc00fb083b003ec157400fb0ac3003ec2cac00fb0571003ec20f400fb0b23003ec15bc00fb0527003ec2c6c00fb0555003ec2b6c00fb0aa5003ec2a3400fb0897003ec224400fb0889003ec23ec00fb087d003ec14f400fb0a33003ec01f4018b05630062c197c018b00c5008bc04dc022f0525008bc2b2c022f04fb008bc045c024f0aa70093c1c5c024f01270096c1f44025b03eb0096c1e1c025b04330096c1f64025b0b270096c15a4025b04970096c13d4025b05130096c15dc025b051d0096c094c025b06570096c055c025b00f10096c07e403d50127809b8049e018a0127856d8049e00fa012782b18049e0cbe012782ba8049e0ae6012784588049e1582012782ae8049e0ab60127829e8049e1466012784398049e11d60127843d8049e11f2012784438049e111e0127844a8049e144e012785618049e11b20127845f8049e0eae012784518049e0006012784578049e1656012782b88049e107a012785918049e0ade012782938049e1542012782b58049e0822012780d78049e158a0127827a8049e024e012d8129804b60cae012d8576804b615d6012d831b804b6061605608093c04dc024f00c50093c2b0c024f05750093c1574024f07570093c2c6c024f05550093c15dc024f07050093c1dac024f045b03e04045e15b60117803e8045e0ac60117832f8045e0aea011782b98045e1162011785608045e0aba011782ad8045e0a7a011785198045e10e6011784758045e10f60117847c8045e110e011784478045e112a011785138045e15860117846c8045e117e011783ab8045e1646011782b78045e1146011780018045e1156011785988045e115e011785958045e0ae20117841e8045e09c2011780308045e0312011785508045e0ad6011782088045e022e012780d78049e02d2012780048049e158a01278093804b609ea012d8096804be025e01ab801f806ae0c92008680c4c2c8c0313056f00c4c2b6c0313006100c4c228c0313000300c4c22bc0313052700c4c03140313013700c4c2b2c0313007d00c4c158c0313065f00c4c2ae403130ac300c4c14b403130ab100c4c2cac0313057100c4c28840313057500c4c14fc0313083b00c4c2a940313055d00c4c156c0313053d00c4c28cc0313087300c4c23ac0313087b00c4c23e40313088700c4c223c0313089500c4c2acc031308ab00c4c284c0313083d00c4c2c6c0313055500c4c2a340313089700c4c22440313088900c4c23ec0313087d00c4c23b40313087500c4c23240313078700c4c10cc03130b2700c4c13d403130a4d00c4c15dc0313031900c4c195c0313035100c4c0d64031308ef00c4c27f40ab1) (ReplayFast.packedGroup 3 0x11982928046604a20119808c8049e02ce012785978049e100a012780c98049e09f6012780768049e094a012783218049e0a460214808bc030c022f00c5008bc15ac022f08a3008bc2a84022f007d008bc2ae4022f0ac3008bc14b4022f0ab1008bc2cac022f0571008bc000c022f08af008bc2884022f08ab008bc1574022f0575008bc20f4022f0b23008bc15bc022f0adb008bc2acc022f055b008bc14f4022f0a33008bc21cc022f08eb008bc21ec022f08f9008bc221c022f088f008bc2254022f0aa5008bc13d4022f0b37008bc1144022f044f008bc1094022f0429008bc1064022f0579008bc158c022f0577008bc198c142100c380628030e0ad600c384518030e154200c3803e8030e1646))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11982b5804660aea0119829f804661572011984518046600060119845780466107601198591804660ade0119845580466166201198552804660aba011982ad804660a7a011985198046610e6011984758046610f60119847c80466110e0119844780466112a0119855980466142601198561804661656011982b880466107a011982938046615b6) (ReplayFast.packedGroup 0 0x466022e0119806180466018a))))
def a2 : List (Nat × Nat) := [(62,0x1fe0ea05b024006c010), (97,0x2020ff05b024006c010), (98,0x1fe0cd05b024006c010), (139,0x1fe0b604800d8062010), (140,0x7f82d812007d01e00d8040010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5550062c2b6c018b0ac30062c2b04018b0ab90062c2acc018b055d0062c156c018b053d0062c28cc018b08730062c23ac018b087b0062c23e4018b08870062c223c018b08950062c289c018b05750062c2a94018b089b0062c15cc018b08b10062c14fc018b08a30062c14b4018b06e30062c13dc018b06ff0062c1c14018b09e30062c22ac018b08af0062c15dc018b02630062c0e5c018b09630062c2b44018b0af70062c0924018b05630062c102c018b065f0062c0f04018b0af10062c077c11c900c181f3803060d9e00c18270803060a5a00c1854980306018600c18060803160dc600c5854a8031613c600c581e080316072e040a8061c1b3c018704e10061c09cc018702770061c1dfc018707290061c09840187029d015440306152600c18271803060d9e00c18270803060a5a00c1849680306078200c1839480306152a00c1814b803060e2200c1815980306150208ae803ec139400fb0003003ec15ec00fb0b1b003ec155400fb0adb003ec2b0c00fb0ab9003ec2ad400fb0ab3003ec2ac400fb053d003ec14fc00fb055b003ec157400fb0575003ec2a9400fb0a8d003ec225c00fb0891003ec222400fb08fb003ec21f400fb08ed003ec21d400fb08c9003ec28cc00fb0873003ec23ac00fb087b003ec23e400fb0887003ec223c00fb0895003ec228c00fb052d003ec093400fb005b003ec018400fb0559003ec2a9c00fb06cf003ec01f4018306ff0060c038c018300d90060c2abc018307110060c1dfc018308b90060c09cc0183092d0060c21b4018309cb0060c1414018304cd0060c1adc01830a9f0060c0954018305690060c2a5401830ab70060c1cc4018303c50060c0abc018302b30060c15dc0183033f0060c0d14018304df0060c0694018308ef0060c15940183020b0060c020401830a790060c0304018701f70061c01cc0187064b00f5401f61636007d82aa801f60aba007d82ba801f6154a007d8546801f6112e007d8448801f61112007d847d801f610fa007d829e801f61466007d8553801f60d9e007d82ac801f60ab6007d8439801f611d6007d843d801f611f2007d8443801f6111e007d844a801f60006007d82bd801f61572007d8559801f61556007d856d801f6049a007d8561801f61582007d8558801f6144e007d82b9801f61162007d829f801f61146007d8296801f61156007d8457801f612c6007d83d8801f61502007d8577801f609f6007d8032801f61542007d803e8030e018600c581398031604ee00c58155803160efe00c583948031604c200c581f080aa2018705750061c14fc0187055d0061c2ac401870ab90061c1564018708a30061c22bc01870aef0061c13ec01870a810061c1ec401870ac30061c2b04018705730061c22c40187055b0061c14f401870a330061c21cc018708eb0061c21ec018708f90061c221c0187088f0061c225401870a270061c000c0187057b0061c22ac018709630061c2c6c018705550061c2b6c01870ab30061c233c01870aa50061c2a34018708970061c22440187086d0061c0acc018702950061c0a5c018702930061c23bc018708d50061c1dfc0187020b0061c2a7c0187022b0061c19540187023b04d2401f60d9e007d8443801f6111e007d844a801f6154a007d8546801f6112e007d8448801f60dc6007d827b801f6152a007d855b801f604ee007d8159801f6052a007d8477801f60416007d84d2801f60476022a8032c15d400cb053f0032c157400cb0ab10032c2ae400cb05590032c228c00cb08af0032c2bbc00cb04fb0032c2a0400cb07b10032c2b0c00cb0ac10032c15cc00cb08b10032c156c00cb053d0032c28cc00cb08730032c23ac00cb087b0032c23e400cb08870032c223c00cb08950032c289c00cb00030032c15ec00cb08ab0032c258c00cb0b1b0032c155400cb06cf0032c2a9400cb0ab30032c2aac00cb0adb0032c093400cb050d0032c2ad400cb0a8d0032c225c00cb08910032c222400cb08fb0032c21f400cb08ed0032c21d400cb08c90032c226c00cb052d0032c019400fb0577003ec01f4018700c30062c0314021f04db0087c09cc021f02770087c21c4021f08e50087c043c022f01df008bc0534022f09050114403160d9e00c5815980316051a00c581498031604ae077e8061c0f0c018702830061c1ca4018702970159401f600fa00c382828030e078600c381c38030e11ca00c381478030e03be00c3826d8030e04e600c381148030e10e200c380878241200fb0285003ec0a2c00fb0257003ec136c00fb0277003ec21c400fb08e5003ec043c00fb01df003ec053400fb09050114401961502006583d8801960a42006583828019607a200658142801960516006581c48019604ae006581be8019607060065813b801960efe0065839480196071e0065855d801960756006584d4801960a3e006583af811b200070b1b0001c155400070adb0001c2ae400070ab10001c15d400070aa50001c2a34000708970001c2244000708890001c23ec0007087d0001c15740007055b0001c14f400070a330001c21cc000708eb0001c21ec000708f90001c14fc000708a30001c2c8c0007056f0001c000c00cb08af0032c031400cb0aa10032c045c00cb007d0032c139400cb005b0032c0194018700610061c156401870aa70061c1b3c01870b350061c2bbc018701010061c13ec018703530061c23bc018709a50061c13dc018706550061c195c018705610061c15dc0187025d0061c0f440509007d856d801f600fa00c383318046200fb0117003ec030c00fb08a3003ec031400fb0aa1003ec01f4024f0b230093c15bc024f00030093c22ac024f0b310093c15d4024f0aa50093c1574024f055b0093c14f4024f0a330093c21cc024f08eb0093c21ec024f08f90093c221c024f088f0093c2254024f0ab90093c2acc024f0a130093c22bc024f0b2b0093c15c4024f05270093c2b6c024f05790093c2b2c024f04250093c2b5c024f04fb0093c0504024f04190093c1424024f05770093c094c1009) (ReplayFast.packedGroup 3 0x1190093c1384024f04e50093c2b6c024f052d0093c0374024f07110093c045c024f039704f14046615ee011983a28046610d608ae808bc15bc022f0003008bc15ec022f0b1b008bc1554022f0adb008bc2b0c022f0ac1008bc1574022f055b008bc14f4022f0a33008bc21cc022f08eb008bc21ec022f08f9008bc221c022f088f008bc2254022f0a27008bc15d4022f0aa5008bc2a34022f0897008bc2244022f0573008bc22c4022f08a3008bc101c022f040b008bc2c54022f0529008bc1414022f0577008bc195c022f01df008bc043c022f04bf008bc21ac022f0579008bc0a64022f09d504774043e1156010f84b182bc2018b056f0062c0f9c018b04e10062c000c018b057b0062c2c6c018b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e5008bc21ec022f08f9008bc221c022f088f008bc2254022f0ab3008bc2ae4022f08cf008bc14fc022f08a3008bc1994022f08d5008bc0464022f0127008bc045c025f0af90457404b609c2012d827c804b60cbe012d84f1804b604c608f48093c228c024f05750093c14fc024f0ab90093c2c6c024f05550093c01f4024f056f0093c0f9c024f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x873008bc23ac022f0575008bc2a94022f0a8d008bc225c022f0891008bc2224022f08fb008bc2b6c022f0b1b008bc1554022f007d008bc15bc022f012d008bc0f9c022f) (ReplayFast.packedGroup 0 0x22f055d008bc156c022f053d008bc28cc022f))))))
def a3 : List (Nat × Nat) := [(1,0xff05b024006c010), (50,0x1920c005b028013a09003080d803c010), (62,0x2d812006101b00c0042010), (96,0x7141e40e4070835019a0c8051028013e09d04c8248108060), (97,0x7903701a80cd051028013e09d04c825c124084), (98,0x3341720b6050027412006001f00d8060010), (135,0x3ab1c0c38a0fe072030010007f03b01900bc04101f00f0070030), (139,0x33416c09d04801780ae03e01b00c0042010), (150,0x2fd17441c20cd04e826408203d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f8115804be0476012f8122804be01e2012f83218085201c70a810071c142401c70aef0071c2a5c01c7073f01f64031600fa00c582b78031609ca00c58001803160af600c5858d803160aaa00c5856d80316157200c58558803160aea00c5855280316151a00c5844b80316112200c58444803160aba00c582ad803160a7a00c585198031610e600c584758031610f600c5829f80316114600c580628038e0aae00e3802b8038e0ab200e385498038e01c6012f827d804be018e012f8065804be01b2012f82b3804be11fa012f8457804be10ca012f83e280ac201c705750071c14fc01c7007d0071c15bc01c70ab90071c2b6c01c700c50071c155c01c700570071c156401c70a930071c228c01c70aa10071c139401c70b1b0071c155401c70ab30071c2ac401c7055d0071c156c01c7053d0071c28cc01c708730071c23ac01c7087b0071c23e401c708870071c223c01c708950071c2a9401c7089b0071c038c025f08e50097c2a0c025f03c10097c09dc025f01270097c03ac025f012f009bc15b4026f0a81009bc1f4c026f035f0157404be15b6012f8330804be0ade012f8001804be0af6012f8561804be1582012f82ae804be0ab6012f829e804be1466012f8439804be11d6012f843d804be11f2012f8443804be111e012f844a804be144e012f82ba804be0ae6012f8458804be1146012f8296804be12c6012f8097804de0a02013781ca804de076e01378204804de0ae20137858b804de097e013782bb804de0af201378351804de15fa01378100804de02c60137811180852025f0ac30097c2b04025f05750097c15cc025f08b10097c1574025f055b0097c14f4025f0a330097c21cc025f08eb0097c21ec025f08f90097c221c025f088f0097c2254025f0a270097c000c025f057b0097c258c025f056f0097c228c025f040b0097c1014025f05090097c0fbc025f04c50097c131c025f05790097c15dc025f05710097c2aa4025f02010097c215c025f0223057e4049e0aea0127829f8049e0ade0127855c8049e0ab2012785498049e15b6012783308049e0006012782bd8049e1586012785608049e1566012785588049e0aba012782ad8049e0a7a012785198049e10e6012784758049e10f60127847c8049e110e012784478049e112a012785138049e154a012785468049e112e012784488049e0ae6012784588049e1146012784558049e115e012784b18049e15a20127857c8049e1502012782058049e080a012781578049e0566012782848049e07de012782948049e0542012782bc8049e11de012781008049e10c20127811c8049e048a012785428201a01c70adb0071c031401c705570071c015c01c706610071c01f401c704e50071c000c01c7057b0071c2c6c01c705550071c2b0c01c70ac10071c2ae401c70ab30071c157401c7055b0071c14f401c70a330071c21cc01c708eb0071c21ec01c708f90071c221c01c7088f0071c225401c70a270071c15d401c70aa50071c15cc01c708b10071c228c01c701190071c2b4401c700e30093c13dc024f06ff0093c1c14024f05770093c0924024f01df0087404660aea01198552804660aba011982ad804660a7a011985198046610e6011984758046610f60119847c80466110e0119844780466112a0119855980466157201198467804660cca0119846a804660a060119829f804660ade011982ac804661526011984518046615420119858d804660aaa0119856d80466156201198455804660ada0119857c804661502011981c6804660f96011981d3804660746011981af804660ec2011981578046604e6084e8071c228c01c70aa10071c01f401c7056f0071c15d401c70aa50071c157401c7055b0071c14f401c70a330071c21cc01c708eb0071c21ec01c708f90071c221c01c7088f0071c225401c70ab30071c2ae401c708cf0071c199401c708d50071c0f6401c7053f0071c2b6c01c700c50071c155c01c700570071c156401c70a930071c198401c705690071c139401c700030071c15ec01c70ac30071c2b0401c70a270071c15cc01c708b10071c038c02330407008cc102c02330b15008cc14a402330505008cc15dc02330657008cc077c0233010f008cc131c023304bf008cc15c402330579008cc25e402330921008cc090c045100e384518038e154200e3803e8038e0ade00e382ba8038e154a00e382ae8038e0ab600e3829e8038e146600e384398038e11d600e3843d8038e11f200e384438038e111e00e3844a8038e156600e3855c8038e119e00e383328038e11aa00e381ec8038e0a7e00e3856d8038e018a00e382ab8038e00ae00e382ac8038e152600e382b48038e09ca00e380018038e0af600e385618038e158200e385138038e0ae600e384588038e0a0200e3857c8038e076e00e384578038e0ada00e382b88038e01d600e380718046612c60119808b8046608120119858e804660a0a011982bb8046603be011980cf80466045201198121807b2022f0571008bc15bc022f0575008bc2a94022f055d008bc156c022f053d008bc28cc022f0873008bc23ac022f087b008bc23e4022f0887008bc223c022f0895008bc2acc022f0ab9008bc233c022f0665008bc2354022f03d9008bc2b0c022f0a27008bc15cc022f08b1008bc228c022f0b17008bc12fc022f0577008bc15e4022f014f008bc2bf4022f01fd049040316114600c585508031600fa00c582b78031609ca00c58001803160af600c5858d803160aaa00c5856d80316158600c5855c80316156600c58558803160aba00c582ad803160a7a00c585198031610e600c584758031610f600c5847c80316110e00c5844780316112a00c582ba80316154a00c5844d803160a7e00c581f380316018200c582ac8031600a200c580628045e0232011784728045e02f60116808cc2c6c02330555008cc1b3c0233056f008cc2b6c02330ab1008cc15740233053f008cc228c023303c1008cc0a2c02330739008cc09e40233040b008cc1dfc02330af9008cc2abc115d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb1b000cc155400330adb000cc2ad400330ab1000cc14fc00330a8d000cc225c00330891000cc2224003308fb000cc21f4003308ed000cc21d4003308c9000cc156400330a81000cc038c003304fb000cc04bc003301ff000cc263400330203000cc159c00330201000cc0d3c003302a1000cc2a0c003302b3000cc07940033010d000cc09cc00330871000cc000c0033057b000cc15d400330aa5000cc15740033055b000cc14f400330a33000cc21cc003308eb000cc21ec003308f9000cc221c0033088f000cc225400330ab3000cc2ae400330ad1000cc2b0c00330ac1000cc15cc003308b1000cc289c00330963000cc08a400330511000cc1594003300190038c257400e300710486404be0cc6) (ReplayFast.packedGroup 2 0xcc15e400330509000cc15d400330aa5000cc15740033055b000cc14f400330a33000cc21cc003308eb000cc21ec003308f9000cc221c0033088f000cc225400330ab3000cc2ae400330003000cc15ec003308a3000cc22ac00330ad1000cc2b0c00330ac1000cc15cc003308b1000cc289c00330963000cc22bc0033))))
def a4 : List (Nat × Nat) := [(12,0xfc06f03741980c005b028012008001b00c003c010), (98,0x32016c09001b00c0042010), (113,0xfc07903741a80cf06602f81440a004f824810801e), (139,0x2020f006f03341820b6050024010006e030015c0a004901c00d8060010), (140,0x1900b605002400c005702700d803c010), (147,0xd806002d814009604801800b603e01b007803a010), (151,0xfe07e030010007f03e81e80dc05e02e010407c030)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe50028c036c00a308ab0028c22bc00a309630028c2b4400a300510056c15bc015b005b0056c0184015b0b310056c1564015b0aa70056c2a04015b07b10056c0194015b05690056c2a84015b00710056c1ca4015b08d50056c0214015b0277015940216110e0085844780216112a008585138021609be0085814a8021605260085847780216117200858105802160236008581158021604720085811e80216106e00858042802b60c5a00ad84c6802b60216013a8038c0f8400e302970038c030c0565005182ba80146154a005182ae801460ab60051829e801461466005184398014611d60051843d8014611f20051844380146111e0051844a8014615660051855c801460006005182bd8014611460051856d801460032005180738014611560051856880146158600518560801460ae60051845880146144e005184b180146115e0051806f8014601ca0051806a8014609ca0051858d801460aaa0051844d801460a7e005182868014615f200518028801c60a0a007181e6801c60782007181e7801c60ad200718550801c611ca00718394801c60aee007180ef801c60f9600718114801c6048600718491801c60f2600718351801c6033e007182bc801c6097605708028c228c00a30adb0028c006400a300e70028c22bc00a30af90028c15d400a3053f0028c2ae400a30af70028c143400a300d50028c139400a30b1b0028c155400a3055d0028c156c00a3053d0028c28cc00a308730028c23ac00a3087b0028c23e400a308870028c223c00a308950028c2acc00a308cf0028c2a9400a3040b0028c014400e30aa10038c0f6400e303e70038c1ca400e308d50038c155c00e300570038c156400e3027700934014609ca005182868014611460051856d8014600320051807380146115e005180868014615f2005182ba801460a7e0051855c8014615ee005182058014607de005180728014609ea00518001801461636005182aa80146154a0051854680146112e005184488014611120051847d801460aba005182ad801460a7a005185198014610e6005184758014600a200718038802b60ae200ad8265802b6016200ad8056803160e0a00c582b08031611ea00c5820f803160dba02dc8038c139400e3050d0038c228c00e30adb0038c006400e300e70038c22bc00e3010d0038c2be400e305750038c14fc00e30ab90038c2bdc00e3040b0038c0fbc00e300510038c13f400e305790038c142400e30aa50038c157400e3055b0038c14f400e30a330038c21cc00e308eb0038c21ec00e308f90038c221c00e3088f0038c225400e30ab30038c000c00e3057b0038c22ac00e30ad10038c2b0c00e30ac10038c15cc00e308b10038c289c00e309630038c036c00e300df0038c039400e300d50038c13d400e3089d0038c146c00e309330038c130400e305770038c1a8c00e300710062c0e2c018b04530062c0dd4018b05170062c2374018b02110062c0774018b02450114401c60a2600718208801c611ba007180ee801c604520071812182a6200a30adb0028c006400a300df0028c039400a300d50028c039c00a30b1b0028c155400a305750028c2a9400a30a8d0028c225c00a308910028c222400a308fb0028c157400a3055b0028c14f400a30a330028c21cc00a308eb0028c228c00a3052d0028c097400a303890028c158400a300b10028c02a400a305710028c2bd411e90019858d800660aaa0019856d80066157200198558800660aea0019855280066151a0019844b800661122001984448006611f60019843e800660aba0019829f800660a7a001985198006600fa001982b780066018a001981e680066003200518028801c61526007182ac801c600ae00718553801c6107200718557801c604ae077e8028c2b0c00a30ac10028c15d400a305730028c22c400a3055d0028c156c00a3053d0028c28cc00a308730028c23ac00a3087b0028c23e400a308870028c223c00a308950028c289c00a300030028c15ec00a304e50028c01f400a3056f0028c2c6c00a305550028c031400a303cd0028c006400a30adb0028c03ac00a300dd0028c036400a300710028c043400a3056d0028c258c00a306ff0028c228c00a307d10028c15ac00a30ab90028c2acc00a30aa50028c14fc00a3052d0028c102400a304050028c0e0c00a303b90028c2c7400a308390028c0a1c00a305710028c15dc00a305570028c0144026f0057009bc15e4026f0559009bc09dc1085010d82b7804361572010d829f804360aea010d857b8043615f204048038c228c00e307d10038c15ac00e3056f0038c2c6c00e305550038c0f3400e304fd0038c000c00e3057b0038c2b0c00e30ac10038c2ae400e30ab30038c157400e3055b0038c14f400e30a330038c21cc00e308eb0038c21ec00e308f90038c221c00e3088f0038c225400e30a270038c15d400e305730038c22c400e3089d0038c2a9400e3053f0038c131400e304c70038c12fc00e305770038c15c400e305790038c1a8c00e309790038c06d400e300510038c15b400e30af70038c2be400e3040b0038c142400e302110038c088c00e309930038c144c00e301a10038c065c00e305610038c237400e3025d0038c0dd40715005180da8014615a2005184e88014615aa00518120801461506005184178014603ca0228800cc01f40033056f000cc2c6c00330555000cc0314003303cd000cc228c003307d1000cc139400330003000cc15ec00330adb000cc2b0c00330ac1000cc15740033055b000cc14f400330a33000cc21cc003308eb000cc21ec003308f9000cc221c0033088f000cc225400330ab3000cc2ae4003308cf000cc289c00330575000cc2a9400330a8d000cc225c00330891000cc2224003308fb000cc21f400330573000cc22c40033053f000cc22ac003308af000cc258c00330ad1000cc2bdc00330af9000cc102c00330405000cc1424003303ef000cc14a400330579000cc006400a300510038c015c00e3012f0038c2a9c00e302010038c0f7411a9) (ReplayFast.packedGroup 3 0x8ef0028c1dfc00a308b90028c082c00a300510040c08ac010305190040c258c0103056d0040c0ddc13b90051832c8014609f60051811d8014604720051805f80146106e0051831e8014601020051807780146068a08fc800cc000c0033057b000cc2c6c00330555000cc2b6c00330ac3000cc2b040033055d000cc156c0033053d000cc28cc00330873000cc23ac0033087b000cc23e400330887000cc223c00330895000cc2acc00330ab9000cc233c00330ab5000cc2ac40033053f000cc15d400330aa5000cc2a3400330897000cc224400330889000cc23ec0033087d000cc23b400330875000cc232400330a27000cc15cc003308b1000cc228c003304e5000cc006400a300e70028c035400a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8950028c2acc00a308cf0028c235400a300030028c15ec00a30aab0028c2b6c00a3024d0028c006400a30ac30028c2b0400a30ab50028c2ac400a30a8d0028c225c00a308910028c222400a308fb0028c21f400a308ed0028c21d400a308c90028c289c00a305730028c22c400a302af0028c0acc00a304fb0028c137c00a302950028c0a4c00a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x53f0028c15d400a307290028c156400a302770028c2a9400a3055d0028c156c00a3053d0028c28cc00a308730028c23ac00a3087b0028c23e400a308870028c223c00a3) (ReplayFast.packedGroup 0 0x28c2c6c00a305550028c2ae400a3))))))
def a5 : List (Nat × Nat) := [(12,0xb604800d8042010), (40,0x6f036819a0b6050027412008e03080d803c010), (56,0x1e40de06d835019a0a2050027c13a099049023810801e), (66,0x75633018dcaa80fe04f827413608404001fc0dc06402f016c0a004f02480f8078004), (134,0x10006c033c16c0a0048018006c010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1811f802c6032a00b18021802c60fe600b18040802c609be00b18115802c609f602b48028c15d400a30aa50028c157400a3055b0028c14f400a30a330028c21cc00a308eb0028c21ec00a308f90028c221c00a3088f0028c225400a300030028c15ec00a30ab90028c2acc00a30aab0028c2b6c00a3024d0028c006400a30b1b0028c155400a30a8d0028c225c00a308910028c222400a308fb0028c21f400a308a30028c14ac00a300510058c26f40163015f0058c2a9c016306cf0058c0a2c016306ff0058c1c14016308ab0058c15dc01630157050d4014615b600518001801460af60051806680146049a0051800c801461636005182aa801460326005180fd80146015a005183678014605160051827b801460dfe00518380801460e0a00518077801460ac2005182bb801460c8e005180d28014602ae01ea801dc15d400770aa5001dc15740077055b001dc14f400770a33001dc21cc007708eb001dc21ec007708f9001dc221c0077088f001dc225400770ab3001dc2ae4007708cf001dc235400770003001dc15ec00770aab001dc2b6c0077024d001dc15a400770019001dc2c6c00770555001dc2b0c00770ac1001dc2ad400770ab1001dc14fc00770a8d001dc225c00770891001dc2224007708fb001dc21f4007708ed001dc21d4007708c9001dc289c00770573001dc22c4007708a3001dc14ac00770051001dc138c007700cd001dc02c4007704d3001dc02fc007709bd001dc06340077023f001dc02b40077004b001dc00ec018b067b0062c22e4018b022b0062c2abc018b09630455402fe09a600bf856d802fe000600bf82bd802fe019a00bf8271802fe0aea00bf8552802fe0aba00bf82ad802fe0a7a00bf8519802fe10e600bf8475802fe10f600bf847c802fe110e00bf8447802fe112a00bf855c802fe156600bf8555802fe049a00bf800c802fe163600bf82aa802fe158200bf855a802fe156200bf829f802fe151a00bf844b802fe112200bf8444802fe11f600bf843e802fe11da00bf843a802fe119200bf8513802fe0ae600bf8458802fe0a1200bf80ae802fe02be00bf833a802fe0ce200bf8339802fe0af200bf8553802fe009600bf838b802fe0d9e00bf8119802fe054e00bf8151802fe045600bf83cb802fe0d8600bf8268802fe0d2200bf845c802fe11fe00bf834d8263201630adb0058c000c0163057b0058c0144016300cd0058c15d401630aa50058c15740163055b0058c14f401630a330058c21cc016308eb0058c21ec016308f90058c221c0163088f0058c225401630ab30058c2ae4016308cf0058c23540163053f0058c1ca401630aab0058c0934016308a30058c2a84016305690058c006401630b1b0058c155401630ac30058c2b0401630a270058c2a34016308970058c2244016308890058c23ec0163087d0058c15cc016308b10058c14b40163052b0058c02fc016309bd0058c14240163015d0058c057c016306750058c19cc016305790058c2a9c016300b10062c1c5c018b06cf0062c08cc018b02a30062c08ac018b03930062c0e5c018b05190062c258c018b03a302b6402fe15b600bf8001802fe0af600bf8066802fe0aea00bf8552802fe0aba00bf82ad802fe0a7a00bf8519802fe10e600bf8475802fe10f600bf847c802fe110e00bf8447802fe112a00bf8559802fe157200bf8467802fe11aa00bf829f802fe0e5200bf8555802fe049a00bf858d802fe0aaa00bf8561802fe158200bf855a802fe156200bf8546802fe112e00bf8448802fe111200bf847d802fe10fa00bf8476802fe10ea00bf8464802fe144e00bf82b9802fe116200bf8451802fe031a00bf811f802fe015a00bf8058802fe007600bf833d802fe117200bf8115802fe155e00bf84b1822aa01630adb0058c000c0163057b0058c0334016304e30058c006401630ac30058c2ad401630ab10058c14f40163053f0058c156c0163055d0058c15d401630aa50058c2a34016308970058c2244016308890058c23ec0163087d0058c23b4016308750058c232401630a330058c21cc016308eb0058c21ec0163004b0058c0134016309390058c2c14016306230058c15b4016308fd0058c21c4016303770058c1f2413b900ad80c6802b6031600ad856d802b6000600ad82bd802b6019a00ad8271802b60aea00ad8552802b60aba00ad82ad802b60a7a00ad8519802b610e600ad8475802b610f600ad847c802b6110e00ad8447802b6112a00ad855c802b6156600ad8555802b6003200ad855a802b60a7e00ad8546802b6112e00ad8448802b6111200ad847d802b610fa00ad8476802b610ea00ad8464802b60aae00ad8330802b602be00ad801a802b6008200ad8025802b6009a00ad8314802b60c4609e48028c15d400a30aa50028c157400a3055b0028c14f400a30a330028c21cc00a308eb0028c21ec00a308f90028c221c00a3088f0028c225400a30ab30028c2ae400a308cf0028c235400a3053f0028c1ca400a300030028c15ec00a30aab0028c2b6c00a3024d0028c228c00a30aa10028c15a400a300190028c2c6c00a305550028c2a3400a308970028c224400a3052b0028c156400a302770028c0144015b05570056c1984015b015f0056c26f4015b018b0056c0644015b01950056c0204015b02af0056c0acc015b04fb0056c137c015b02a10056c010c015b08ef0056c18fc100d008182ba80206154a008182ae802060ab60081829e802061466008184398020611d60081843d8020611f20081844380206111e0081844a802060006008182bd80206157200818559802061556008185618020615820081855880206144e008182b98020611620081829f8020609a600818540802060ada008184b180206166200818099802060192008180858263200a30b1b0028c155400a30ab90028c14fc00a305750028c1ca400a305590028c09dc00a30adb0028c2ac400a3055d0028c228c00a306cf0028c014401030a810040c22bc010306ff0040c1ecc01030aaf0040c1adc0efd) (ReplayFast.packedGroup 4 0x1cc065400730ab9001cc15740073055b001cc14f400730a33001cc21cc007308eb001cc21ec007308f9001cc221c0073088f001cc225400730ab3001cc15d400730aa5001cc141c00730a83001cc052c00730721001cc000c0073057b001cc2aac0073050d001cc2c6c00730555001cc2b6c00730ac3001cc2b0400730ab5001cc14fc00730a8d001cc225c00730891001cc2224007308fb001cc21f4007308ed001cc21d4007308c9001cc289c00730573001cc22c4007308a3001cc0fd40073073d001cc1d0c00730745001cc22bc0073056d001cc21ac00730963001cc2cc400730109001cc155c00730133001cc04e400730661001cc18bc007309e5001cc188c00730907001cc077c007301e5001cc15dc0073098d001cc1a7400730697001cc00e400a307ed02bc400ee0aea003b8552800ee0aba003b82ad800ee0a7a003b8519800ee10e6003b8475800ee10f6003b847c800ee110e003b8447800ee112a003b8001800ee0af6003b855c800ee1566003b8555800ee15b6003b8126800ee0ad2003b800c800ee1636003b82aa800ee1586003b8560800ee119e003b8513800ee0ae6003b8458800ee0a7e003b8451800ee0a56003b8394800ee11aa003b801d801460e620051839c8014600a200b182ac802c60f6200b18457802c60ada00b1837f802c612c600b18496802c6051600b182ab802c609b200b18330802c602be00b184de802c60316))
def a6 : List (Nat × Nat) := [(28,0x2c20df06d82d813e090030812406c010), (29,0x6d032016c0a0048018406c010), (64,0x14e05b027c12008f030812406c010), (86,0x16105b027012006102d80d803e010)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5844b80316112200c584448031611f600c5843e8031611da00c5843a80316119200c5855880316156a00c5856080316158600c58001803160af600c5800c8031615b600c5812680316157200c5855980316155600c5828380316150600c5806680316016200c582b680316071a00c5811480316045600c580f2803160cda00c5829180316131a00c583df8031603fe00c5826f803160af200c581ef80f5a016304e30058c258c016309390058c08a40163066d0024400c60076003183a1800c60e7a00318028800c6047e0031856d800c60006003182bd800c6007200318066800c61572003182ae800c60ab60031829e800c6146600318439800c611d60031843d800c611f200318443800c6111e0031844a800c61566003182ba800c6154a00318283800c6150600318555800c6049a00318561800c6158200318513800c60ae600318458800c6006200b182b8802c612f200b18114802c6045600b180ef802c603ca00b182bb802c6131a00b180ff802c60fda05788018c2b6c0063003b0018c1d140063073d0018c2c6c006305550018c21ac006305570018c1984006307410018c1d0c006300390018c138c006300030018c15d400630aa50018c15740063055b0018c14f400630a330018c21cc006308eb0018c21ec006308f90018c221c0063088f0018c22540063057b0018c2ae400630ab30018c2aac006307210018c1434006303f90018c0144006302210018c062c0063024d0018c228c006305690018c1dd400630aa10018c006400630ac10018c289c00630ac30018c236400630ab50018c2ac40063053f0018c2a34006308970018c2244006308890018c23ec0063087d0018c23b4006308750018c2324006305730018c22c40063052d0018c24cc00630a210018c0204006305790018c05ac006300310058c145c016304270058c084c016301ff045f400c602d6003181ce800c609a2003183e1800c6008200318326800c6006200b1810a802c6117200b180ff802c60d8200b18211822fa010305250040c1c4c010304330040c12f409350051801c801460ad20051855c801460aba005182ad801460a7a005185198014610e6005184758014610f60051847c80146110e0051844780146112a00518559801460aea0051855280146007600518283801461506005180a5801460006005182bd8014615560051856d80146049a00518286801461146005185508014600320051858d801460aaa0051829580146137a0051850d801460f3200518284801461156005182b6801461602005181c6801460ae200518028802060e86008183a28020610d6008182ab8020613ea008182bc802060e260081821980206097a049a8028c15b400a3055d0028c15d400a30ac30028c006400a30adb0028c000c00a3057b0028c093400a30aa50028c156c00a3053d0028c28cc00a308730028c23ac00a3087b0028c23e400a308870028c223c00a308950028c2ae400a30ab30028c2aac00a307990028c2c0400a305710028c24cc00a305010028c228c00a308ab0028c15a400a3052b0028c26f400a305090028c143400a307750028c2a8400a30b1b0028c155400a30ab10028c14fc00a303a30028c0ea400a306bd0028c1dfc00a30aaf0028c1afc00a305570028c0e7400a309f50028c10cc0af1003982b4800e61572003982ae800e60ab60039829e800e6146600398439800e611d60039843d800e611f200398443800e6111e0039844a800e61566003982ba800e6154a0039801d800e60a0e00398541800e6029600398001800e60af600398555800e615b600398126800e60a1a00398451800e615420039800c800e6158600398558800e60a7e003982ac800e600720051848d801460f32005182b6801460a0200518580801461502005183d880146071a005181d18014612660570801cc156400730ab9001cc15740073055b001cc14f400730a33001cc21cc007308eb001cc21ec007308f9001cc221c0073088f001cc225400730ab3001cc15d400730aa5001cc141c00730a83001cc000c0073057b001cc2aac00730adb001cc093400730b1b001cc155400730ac3001cc2b0400730ab5001cc2ac40073053f001cc2a3400730897001cc224400730889001cc23ec0073087d001cc23b400730875001cc232400730a27001cc15cc007308b1001cc228c0073023f001cc065400730081001cc00e400a300510058c22ac016308af0058c258c01630b310058c0424016300bf0058c13ec016302290058c08ac016301e50058c26340163069d0058c08240163013b0058c159c016309650058c0d3c11f9005182ac801460072005180ca8014601020051811f801461572005182ae801460ab60051829e801461466005184398014611d60051843d8014611f20051844380146111e0051844a801461566005182ba80146154a0051828380146150600518001801460af6005185558014615b600518126801461636005182aa8014615820051855880146144e0051854680146112e00518448801460ae600518458801460a7e00518028802c60ada00b1805f802c6068a00b18058803160aca00c580e380316038a098c805fc0abc017f0a97005fc09cc017f029d03bf402c6110e00b18447802c6112a00b18513802c609f600b1819f802c6045200b18115802c611de00b180f2802c60412098c8028c156400a300390028c065400a300810028c2ae400a3055d0028c156c00a3053d0028c28cc00a308730028c23ac00a3087b0028c23e400a308870028c223c00a308950028c2acc00a305750028c2a9400a305070028c2a0c00a300030028c15ec00a30aab0028c2b6c00a30ac30028c2b0400a30ab50028c2ac400a3053f0028c2a3400a308970028c224400a308890028c23ec00a3087d0028c23b400a308750028c232400a30a270028c15cc00a308b10028c228c00a3052d0028c14ac00a309630028c14bc00a30b310028c042400a301330028c04e400a309650028c18bc00a308fd0028c22e400a303450028c0a740561) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3182ad800c60a7a00318519800c610e600318475800c610f60031847c800c6110e00318447800c6112a00318001800c60af60031855c800c6156600318555800c6049a00318286800c6003200318560800c6144e00318561800c611b200318558800c60ae600318458800c6114600318296800c60a32003184bc800c612c6003182b8800c60ada00318510800c60f0e00318228800c60af20031828b800c6084e003180b5800c613ea0031845f800c60442003180ff8084a005305750014c2a940053055d0014c156c0053053d0014c28cc005308730014c23ac0053087b0014c23e4005308870014c223c005308950014c000c0053057b0014c2ae400530ab30014c2aac00530adb0014c0934005308a30014c2a84005300190014c2b0c00530ac10014c2ad400530ab10014c14fc00530a8d0014c225c005308910014c2224005308fb0014c21f4005308ed0014c21d4005308c90014c289c005305730014c22c40053052d0014c00ec005305070014c2a0c005300390014c138c005300cd0014c01440053018d0014c08fc005300b10014c22ac0053056d0014c00c40053038d0014c0314005305190014c25e4005305710014c2884005303a30014c0ea4005304d30014c1af4005300490014c00a410e100c582ba803160ae600c58458803160aba00c582ad803160a7a00c585198031610e600c584758031610f600c5847c80316110e00c5844780316112a00c58513803160a7e00c5855280316151a) (ReplayFast.packedGroup 0 0xc615b600318330800c60aea00318552800c60aba))))
def a7 : List (Nat × Nat) := [(20,0x32016c0a0048018406c010), (24,0x40019a0b605802400de06102c00d803a010), (64,0x1fa0fa078837019a0c1), (88,0xeac7032aa05f823c0fe072021010007f03201780ae04f01f008003e004), (95,0x1e40de06d835019e0be051028013e099049023810801e), (98,0xbf04781bc0db06682d812006e03080d803e010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8447800ee112a003b8167800ee0596003b8148800ee1156003b8457800ee0aae003b8568800ee1272003b857b800ee15f2003b801c800ee00aa003b807d800ee0466003b801d803160a5200c5812380316081a00c581f2815e200770029001dc15bc007708a3001dc22bc00770af9001dc15d40077053f001dc2ae400770af7001dc2a940077055d001dc156c0077053d001dc28cc00770873001dc23ac0077087b001dc23e400770887001dc223c00770895001dc2acc00770003001dc15ec007708ab001dc2b4400770ac3001dc2b0400770573001dc22c400770a27001dc258c00770557001dc2a8400770019001dc2b6c007708cf001dc014400770a83001dc235400770031001dc0f64081900398025800e6166600488018c15d400630aa50018c15740063055b0018c14f400630a330018c21cc006308eb0018c21ec006308f90018c221c0063088f0018c225400630ab30018c2ae4006300030018c15ec00630ad10018c2b0c00630ac10018c15cc006308b10018c289c006309630018c08ac006302290018c077c006301e50018c15dc0063098d0018c12e4006301ff02bc400a6114600298550800a60ad20029800c800a60006002982bd800a615b600298561800a615820029855c800a6156a00298559800a615620029829e800a60a7e002982ad800a60aba002982ba800a6154a00298546800a6112e00298448800a611120029847d800a610fa00298476800a610ea00298464800a6146600298439800a611d60029843d800a611f200298443800a6111e0029844a800a6144e002982b9800a6116200298286800a6049a00298555800a6005200318018800e6115600398457800e612c60039801c800ee0296003b848d800ee031a003b811f800ee007600c582ac80316019a00b0801dc15d400770aa5001dc15740077055b001dc14f400770a33001dc21cc007708eb001dc21ec007708f9001dc221c0077088f001dc225400770ab3001dc2ae4007708cf001dc1994007708d5001dc0e3400770003001dc15ec00770b1b001dc155400770ac1001dc2ac400770a27001dc15cc007708b1001dc14fc00770281001dc2a04007707b1001dc00ec018b022b0062c08a4018b05230062c0794018b098d0062c07fc018b02090062c15e4018b05670062c0f7c018b029f01eb400ee09c6003b8001800ee0af6003b856d800ee09f6003b8063800ee055a003b814f8159a007308a3001cc22ac00730b31001cc2b0c00730ac1001cc15d400730573001cc22c40073055d001cc156c0073053d001cc28cc00730873001cc23ac0073087b001cc23e400730887001cc223c00730895001cc289c00730003001cc15ec00730963001cc22bc00730aa5001cc2ae400730ab3001cc2aac00730adb001cc093400730019001cc2c6c00730555001cc2ad400730ab1001cc14fc00730a8d001cc225c00730891001cc2224007308fb001cc21f4007308ed001cc21d4007308c9001cc226c007308e5001cc2a0c00730721001cc00e40077018b001dc064c0077018d001dc08fc00770195001dc00ec018b04e30062c0ae4018b02770062c2a04018b07b10062c155c018b06610062c057c018b00510062c13ec018b00c70062c0ab4018b05670062c137c018b029b0062c0104018b08b90062c18ac018b06290062c2424018b013b0062c081c018b010b04c6401460cc2005181158014601de0051832081fca00770ac3001dc2b0400770575001dc15cc007708b1001dc15740077055b001dc14f400770a33001dc21cc007708eb001dc21ec007708f9001dc221c0077088f001dc225400770a27001dc000c0077057b001dc258c00770019001dc2b6c00770ab5001dc2ac40077053f001dc2a9400770a8d001dc225c00770891001dc2224007708fb001dc21f4007708ed001dc21d4007708c9001dc1564007700cd001dc24e40077022b001dc19ec009500398598800e6158600398560800e60aea003982b9800e61162003982ae800e60ab60039829e800e6146600398439800e611d60039843d800e611f200398443800e6111e0039844a800e6144e00398001800e60af6003984b1800e6154a0039855c800e6156600398555800e615b600398126800e60a1a0039800c800e61636003982aa800e6156a00398558800e60a7e00398546800e6112e00398448800e611120039847d800e610fa00398476800e610ea00398464800e6114600398295800e6137a0039848d800e602be00398338800e6022200398553800e60572003982ac800e6019a0039849c800e61652013a8018c00a4006305750018c2a940063055d0018c156c0063053d0018c28cc006308730018c23ac0063087b0018c23e4006308870018c223c006308950018c000c0063057b0018c2ae400630ab30018c2aac00630adb0018c0934006305690018c006400630b1b0018c1554006308a30018c14ac006302bf0018c0b24006305590018c155c00630031001cc2a0c007300ad001cc057c137900318014800c61636003182aa800c60592003182ab800c6057e003182ac800c615b6003181b1800c606ce003182ba800c6154a003182ae800c60ab60031829e800c6146600318439800c611d60031843d800c611f200318443800c6111e0031844a800c60006003182bd800c6157200318559800c6155600318126800c60a1a00318451800c61542003182b4800c6003200318561800c6029600318018800e60072003b850d800ee0f32003b84fa800ee0ada003b8580800ee0af2003b82b8800ee12660786801cc15d400730aa5001cc15740073055b001cc14f400730a33001cc21cc007308eb001cc21ec007308f9001cc221c0073088f001cc225400730ab3001cc2ae4007308cf001cc1994007308d5001cc2b6c00730003001cc15ec007300cd001cc2aac0073024d001cc2b0400730a27001cc15cc007308b1001cc06340073023f001cc08a40073022b001cc0314007301df001cc079400730523001cc1cf400730577001cc2634007301ff001cc1fb40af1) (ReplayFast.packedGroup 3 0xc98552803260ae600c98458803260a7e00c9811580326045200c9828f80326018a00c982bb80326079e00c982628032608f600c98379803260ed600c9814580326050a00c982bc8032609b600c9835c80326040200c9855b809fa018b0a270062c077c018b01dd0062c2a0c018b020704c6400ee15b6003b8001800ee0af6003b82ac800ee019a003b8014800ee0ade003b8451800ee1542003b800c800ee1636003b82aa800ee1572003b855a800ee1566003b8558800ee0a7a003b829f800ee0ab6003b82ae800ee0aea003b8552800ee151a003b844b800ee1122003b8444800ee11f6003b843e800ee11da003b843a800ee1192003b8519800ee10e6003b8475800ee10f6003b847c800ee110e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x247006ac092401ab024b006ac15e401ab0577006ac15c401ab03e5006ac0f3c01ab03b7058940326163600c982aa803260dfe00c9856d80326000600c982bd803260ab200c9806680326158200c9855c80326156600c982ae803260ab600c9829e80326146600c984398032611d600c9843d8032611f200c9844380326111e00c9844a803260aea) (ReplayFast.packedGroup 1 0x1ab0029006ac15bc01ab08a3006ac2a8401ab0003006ac15ec01ab0b1b006ac155401ab0adb006ac2ae401ab053f006ac15d401ab))))
def a8 : List (Nat × Nat) := [(20,0x1900b6048018406c010), (24,0x5f82020e105b024010005702780f806c010), (28,0xe086b12aa04781a809e02f015007c02000f807401c004), (29,0x32016c0a104f024006c010), (40,0x5f828011c07f030013808003f81b80bc05b02080f804001d), (98,0xeac70435883500fe07b03c81dc0c8054), (100,0xbf03841820b60500278120080037017806c010), (106,0x32016c0a0048020406c010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8142800ee0ae2003b826d800ee09b2003b801d8030611ca00c1813b803060ab200c1806480306019a00c1849c8030604660048801dc2b6c00770557001dc198400770577001dc195c00770509001dc15d400770aa5001dc15740077055b001dc14f400770a33001dc21cc007708eb001dc21ec007708f9001dc221c0077088f001dc225400770ab3001dc2ae400770003001dc15ec0077056d001dc2b4400770ac3001dc2b0400770573001dc22c400770a27001dc258c007708a3001dc00a4007707d1001dc15ac00770019001dc14fc0077052b001dc140c007701df001dc210c00770579001dc1a8c007701b5001dc2b6400770211001dc19a400770219001dc087c0077003f001dc0484027100298001800a60af60029858d800a60aaa0029856d800a6158600298560800a60aba002982ad800a60a7a00298519800a610e600298475800a610f60029847c800a6110e00298447800a6112a00298559800a6157200298467800a6144e002982ba800a6154a002982b9800a611620029829f800a61146002982b4800a6154200298014800ee0ade003b801d80306152600c181608030601aa00c1806c8030612c600c185688030601ca00c183328030611aa00c181ec80306018200d780738035e081200d782038035e0a0a00d781e78035e0a0200d781db8035e0aee00d782b88035e0cae00d780ef8035e033e00d783c98035e048600d780fe8035e045200d7806b8073a01cf00c10073c228c01cf0aa10073c00a401cf056f0073c15d401cf0aa50073c157401cf055b0073c14f401cf0a330073c21cc01cf08eb0073c21ec01cf08f90073c221c01cf088f0073c225401cf0ab30073c2ae401cf08cf0073c039401cf06650073c235401cf03d90073c2b0c01cf0ac10073c15cc01cf08b10073c289c01cf00030073c15ec01cf00d90073c258c01cf0b1b0073c155401cf003b0073c0b0401cf00d50073c14fc01cf0a930073c15a401cf0adb0073c2c5c01cf04c70073c12fc01cf05770073c15c401cf0aa90073c15e401cf06570073c053c01cf01170073c248401cf00d70073c090c006100c1845180306154200c18014803060ade00c182ba80306154a00c182ae803060ab600c1829e80306146600c184398030611d600c1843d8030611f200c1844380306111e00c1844a80306156600c1855c80306119e00c18072803060cca00c1846a8030607b200c1806c8030615b600c1829f80306156200c1856180306163600c182aa80306007600c1816080306018200e782ab8039e0cc200e7806a8039e152600e782718039e003200e784578039e15f200e785408039e0f9600e7858a8039e017e00e782bb8039e09f600e7832b8039e006200e7811d803ba01cb08a30072c15d401cb053f0072c157401cb0ab10072c2ae401cb0ac30072c2c6c01cb05550072c00a401cb0aa10072c00ec01cb056f0072c0b0401cb00c10072c155c01cb0a930072c138c01cb0adb0072c2acc01cb055b0072c14f401cb0a330072c21cc01cb08eb0072c21ec01cb08f90072c221c01cb088f0072c225401cb0aa50072c226c01cb052d0072c239401cb0a830072c0f0401cb02770072c037401cb00df0072c22bc01cb01270072c2a0401cb04fb01574037e0dfe00df81af8037e01b60286806ec101401bb039502044036e09c600db83c58036e055e00db83618036e0d6e077e806cc00a401b3056f006cc2c6c01b30555006cc00ec01b302c1006cc15d401b3053f006cc2ae401b30a93006cc138c01b308a3006cc2a8401b30adb006cc2acc01b30ab1006cc157401b3055b006cc14f401b30a33006cc21cc01b308eb006cc21ec01b308f9006cc221c01b3088f006cc225401b30aa5006cc226c01b308ab006cc15b401b30119006cc1f4c01b30a81006cc239401b3035f006cc09dc055d003b8001800ee0af6003b855c800ee1566003b82ae800ee0ab6003b829e800ee1466003b8439800ee11d6003b843d800ee11f2003b8443800ee111e003b844a800ee0aea003b8552800ee0ab2003b801d8036602f200d980bd82a0a0077003b006cc035401b30029006cc15bc01b308a3006cc2a8401b30569006cc000c01b3057b006cc2c6c01b30555006cc2b6c01b30ac3006cc2b0401b30ab9006cc157401b3055b006cc14f401b30a33006cc21cc01b308eb006cc21ec01b308f9006cc221c01b3088f006cc225401b30a27006cc15d401b30573006cc22c401b3053f006cc14ac01b300db006cc22ac01b3056d006cc1f4c01b304c5006cc131c01b304bf006cc15dc01b30571006cc15e401b30657006cc25e401b3019f006cc036401bb0241006ec090c01bb0b1f006ec044c124100db801d8036e01aa00db856d8036e000600db82bd8036e0ab200db80668036e005200db82b78036e114600db85508036e003200db858d8036e0aaa00db85618036e158200db855c8036e156a00db85598036e156200db829e8036e0a7e00db82ad8036e0aba00db82ba8036e154a00db85468036e112e00db84488036e111200db847d8036e10fa00db84768036e10ea00db84648036e146600db84398036e11d600db843d8036e11f200db84438036e111e00db844a8036e144e00db82b98036e116200db84b18036e127200db806c8036e047600db81198036e009600db80248036e007200db826f8036e09b600db85538036e0d9e00db80968036e07ce00db81548036e054e00db84358036e04c200db83718036e01de00db83bf8036e0f6a00db832a82a7a01b3003b006cc035401b30adb006cc000c01b3057b006cc156401b300cd006cc00a401b3056f006cc228c01b30aa1006cc2b0401b3055d006cc156c01b3053d006cc28cc01b30873006cc23ac01b3087b006cc23e401b30887006cc223c01b30895006cc2acc01b30ab9006cc233c01b30575006cc2a9401b30573006cc22c401b3053f006cc08ac01b30229006cc032401b300c5006cc22bc01b30577006cc2bdc01b30af9006cc2c5401b303e5006cc0f6401b30579006cc080411a9) (ReplayFast.packedGroup 4 0x60c2c6c018305550060c0b3c0183050d0060c00a4018303cd0060c04340183056d0060c2ac40183053d0060c14fc0183055b0060c1574018305750060c2a9401830a8d0060c225c018308910060c2224018308fb0060c21f4018308ed0060c21d4018308c90060c2ad401830ab90060c00ec01830a930060c1564018309390060c2b6c018300030060c15ec018300cd0060c28cc018308730060c23ac0183087b0060c23e4018308870060c223c018308950060c2acc01830ad10060c1bfc018308a30060c1f440183056b0060c00640183089b0060c14b4018308e50060c2a0c018307390060c272c0183028b0060c155c018304d90060c1984018300390060c0584018300350060c01540085003b82ba800ee154a003b82ae800ee0ab6003b829e800ee1466003b8439800ee11d6003b843d800ee11f2003b8443800ee111e003b844a800ee1566003b855c800ee0006003b82bd800ee1636003b82aa800ee059e003b8286800ee0052003b81e6800ee021a003b82b6800ee15a2003b8561800ee1582003b82b9800ee1162003b8513800ee12c6003b837f800ee0032003b856d800ee156a003b8558800ee0a7e003b8546800ee112e003b8448800ee1112003b847d800ee10fa003b8476800ee10ea003b8464800ee1136003b8451800ee0a5a003b84e6800ee0812003b8280800ee0702003b81c1800ee0772003b858e800ee15ca003b841c800ee050e))
def a9 : List (Nat × Nat) := [(20,0xc805b024006c010), (29,0x8003841bc0c105b024006c010), (96,0x8003841820b6048015806c010), (109,0xde05f028814009f04b0248112084), (110,0x8003841bc0d80668314140060), (111,0x10106f03601820a2050027c1320960490210082018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf82ae8037e0ab600df829e8037e146600df84398037e11d600df843d8037e11f200df84438037e111e00df844a8037e000600df82bd8037e157200df85598037e155600df81268037e003200df82958037e09ea00df81868037e062a00df82b28037e0ac600df856e8037e001200df831b8037e01fe00df80c98037e010e00df809181ee201af00d9006bc15c401af0b1b006bc155401af06ff006bc158401af0317006b4036601aa00d982ab803660aea00d98552803660aba00d982ad803660a7a00d985198036610e600d984758036610f600d9847c80366110e00d9844780366112a00d98001803660af600d9855c80366156600d9801d803660ade00d985558036615b600d9812680366163600d982aa803660dfe00d9845180366005200d983e8803660ad600d9800c80366158200d9851380366158600d9846c803660ae600d98458803660a5600d9828d80366160200d984bc8036610aa00d980ed80366163200d982898036600ee00d982b08036601ae00d9827a80366061e00d980e88036603720562803bc146c00ef089d003bc01dc01b30a9b006cc074401b301a7045f40306114600c18014803060fa200c182b580306007600c182b78030601aa00c182ab8030602d200c182ba80306154a00c182ae803060ab600c1829e80306146600c184398030611d600c1843d8030611f200c1844380306111e00c1844a80306000600c182bd80306157200c1855980306155600c1856d80306049a00c1858d803060aaa00c1837f80306003200c182b980306158200c1851380306158600c1846c803060c1e00c1845980306116200c181b08030606ca00c1806080366019200d982b880366160200d984bc8036610aa00d980ed80366161e00d982898036601ae00d980d08036600ee00d984db80366036a01d0806bc00a401af0b1b006bc155401af0561006bc097401af02dd006bc1bbc050900c982ba80326154a00c982ae803260ab600c9829e80326146600c984398032611d600c9843d8032611f200c9844380326111e00c9844a80326000600c982bd80326157200c9855980326007600c982b780326155600c9856d80326049a00c9800c80326097a00c98261803260af200c982bb803260d4600c9832b80326029a00c980ef826ea018308a30060c00a4018307d10060c15ac0183003b0060c15bc018300d50060c155c018301690060c2b6c018306610060c15d401830aa50060c15740183055b0060c14f401830a330060c21cc018308eb0060c21ec018308f90060c221c0183088f0060c2254018300030060c15ec01830ab90060c2acc01830aab0060c0934018300190060c2c6c018305550060c2b0c01830ab10060c226c0183053f0060c14ac018308e50060c2a0c018300c10064c1564019300cd0064c02b4019300350064c1f8c019308550064c1ee40193056d0064c15c4019305010064c0494019303730064c24cc01930b210064c134c074100c1813b8037a007708a3001dc00a4007707d1001dc15ac00770003001dc15ec00770b1b001dc155400770adb001dc2ae400770ab3001dc15740077055b001dc14f400770a33001dc21cc007708eb001dc21ec007708f9001dc221c0077088f001dc225400770575001dc2a940077089b001dc1434007703cd001dc0b3c0077003b0060c14a4018304c50060c131c018304bf0060c15dc018305710060c15e4018306570060c198c018306a30060c06d4018300c10064c0354019305570064c05bc019302110064c0894019300c9006bc216c01af0ad1006bc239401af056d006bc1c8401af0af9006bc0fb4081500c9801d803260a5200c9856d80326097e00c982bc803260cc600c9845180326005200c983e8803260ad600c98263803260ae200c980da80326098a00c982bb803260d4600c9858d803260aaa00c981e68032601aa00c982ab8032602de00c9810880326044a00c9812280326018200c98561803260aea00c982b980326116200c982ae803260ab600c9829e80326146600c984398032611d600c9843d8032611f200c9844380326111e00c9844a80326144e00c98001803260af600c985608032612f200c9832b80326059e00c982868032609fa00c9855c80326156600c9855880326154a00c9844d803260a7e00c980648035e01be00d7813b8035e11ca00d783328035e03be00d784b38035e046200d780ff825b201ab0029006ac2c6c01ab0555006ac2b6c01ab0ab1006ac157401ab053f006ac2abc01ab0839006ac095c0efd00c18561803060aea00c182b980306116200c182ae803060ab600c1829e80306146600c184398030611d600c1843d8030611f200c1844380306111e00c1844a80306144e00c18001803060af600c1856080306007600c18263803060ae200c184bc803060a5200c1858d803060aaa00c1816780306003200c1856d80306157200c1855a80306156600c18558803060a7e00c1855280306151a00c1844b80306112200c184448030611f600c1843e8030611da00c1843a80306119200c18451803060a1600c185498030615ee00c182ac80306019200c182b680306019a00c1849c80306046600c1811e80306155200c1801c80306137e00c1855782a9a00770b1b001dc1554007702cf001dc00a4007703cd001dc1434007708a3001dc1f440077056b001dc006400770003001dc15ec00770adb001dc2b0c00770ac1001dc15740077055b001dc14f400770a33001dc21cc007708eb001dc21ec007708f9001dc221c0077088f001dc225400770ab3001dc2ae4007708cf001dc2ad400770ab1001dc14fc00770575001dc2a9400770a8d001dc225c00770891001dc2224007708fb001dc21f4007708ed001dc21d4007708c9001dc289c00770573001dc22c40077052d001dc04340077056d001dc258c00770ad1001dc00ec01830a930060c1564018300cd0060c24e4018300c1006ac199401ab08d5006ac1cf401ab0745006ac21ac01ab0403006ac155c01ab0501006ac0e0401ab0039006ac2b941391) (ReplayFast.packedGroup 3 0xac30075c2b0401d70ab50075c2ac401d7053f0075c2a3401d708970075c224401d708890075c23ec01d7087d0075c23b401d708750075c232401d70a270075c15cc01d708b10075c14b401d7052b0075c035c01d700df0075c039401d701850075c062c01d701950075c039c01d7056d0075c258c01d70ae10075c23f401d70ae30075c113c01d703830075c0a1401d704d90075c00fc01d707f10075c048401d709e50075c04d401d70627009c4039e126600e785108113a01cb05710072c2b0c01cb055d0072c15d401cb05010072c2cc401cb044f0072c24cc0ad900df856d8037e0caa00df84518037e005200df83e88037e0ad600df801d8037e0ade00df80b48037e0cc200df82ba8037e154a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d10075c15ac01d7003b0075c15bc01d700d50075c155c01d701690075c2b6c01d706610075c15d401d70aa50075c157401d7055b0075c14f401d70a330075c21cc01d708eb0075c21ec01d708f90075c221c01d7088f0075c225401d700030075c15ec01d70ab90075c2acc01d70aab0075c093401d70b1b0075c155401d706ff0075c006401d7) (ReplayFast.packedGroup 0 0x1d700d90075c15c401d708a30075c00a401d7))))
def a10 : List (Nat × Nat) := [(29,0x1c20c105b024006c010), (59,0x3ab1cb4e0617004001c40dc069028013408a029), (96,0x10106f03601820b6050024006c010), (100,0x101078830416c09002e015c06c010), (106,0x3601820b604e824006c010), (107,0xe806c030416c0a004800d8050010), (108,0x6c030416c0a004801c406c010), (111,0xf106082d816209001b00a403a010), (114,0x2000e805b02c0120070030814406c010), (115,0x8003c81e20e8072035019e0c50580288108070), (117,0x10007403601820b6050024006c010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1844880306111200c182b980306116200c1811480306046200c1827d80306018e00c1806580306019a00c18291803060ace00c1847e803060ab200c1824e80306053e00c1840b80306067200c1857180306057e00c1839e80306056200c1817f82af2015b05750056c2a94015b089b0056c1574015b055b0056c14f4015b0a330056c21cc015b08eb0056c21ec015b08f90056c221c015b088f0056c2254015b0ab30056c2ae4015b00290056c2c6c015b05550056c00d4015b03c30056c2394015b00030056c15ec015b03d10056c15dc015b01df0056c2b6c015b06570056c1414015b003b0056c15bc015b0aab0056c0934015b08a30056c1f44015b056b0056c0064015b0ac30056c2b04015b0a270056c15cc015b08b10056c2c04015b09790056c060c015b0ad90056c2ab40af1003582ba800d6154a003582ae800d60ab60035829e800d6146600358439800d611d60035843d800d611f200358443800d6111e0035844a800d60006003582bd800d6157200358559800d60076003582b7800d615560035856d800d6049a0035858d800d60aaa0035837f800d6114600358014800d60fa2003582b5800d6003200358561800d6158200358513800d60ae600358458800d601aa003582ab800d6006a00ad8551802b606ce00ad81b1802b60ab200ad8066802b6015a00c182b880306160200c184bc8030610aa00c1811f8030603b600c1811480306045600c1858c803060a3e00c18062803060a2600c1823b815da015b0adb0056c000c015b057b0056c1564015b00cd0056c228c015b00290056c1f44015b056b0056c15bc015b01690056c15d4015b0aa50056c1574015b055b0056c14f4015b0a330056c21cc015b08eb0056c21ec015b08f90056c221c015b088f0056c2254015b0ab90056c2acc015b0aab0056c0934015b00190056c2b0c015b0ab50056c2ac4015b053f0056c2a34015b08970056c2244015b08890056c23ec015b087d0056c23b4015b08750056c2324015b052d0056c146c015b00ad0060c039c018300e50060c15b4018301850060c24e40183018d001c402b60a3600ad8451802b6005200ad83e8802b60ad600ad80b4802b615b600ad8330802b6000600ad82bd802b6049a00ad800c802b6158600ad8560802b6157200ad8559802b60aba00ad82ad802b60a7a00ad8519802b610e600ad8475802b610f600ad847c802b6110e00ad8447802b6112a00ad8513802b60aea00ad82b9802b6116200ad844e802b6154a00ad8296802b60a2600ad81c0802b6083200ad8208802b60aee00ad83ab802b611ba00ad832b802b603ba00ad8084802b60ada00ad8499802b608a200ad828b802b6084a00ad82bc802b6153200ad8351802b6044a0990801ac0354006b0557001ac2b6c006b0003001ac15ec006b003b001ac15bc006b024d001ac228c006b0029001ac1f44006b056b001ac0064006b0ac3001ac2b04006b0ab9001ac2acc006b055d001ac156c006b053d001ac28cc006b0873001ac23ac006b087b001ac23e4006b0887001ac223c006b0895001ac289c006b0575001ac15cc006b08b1001ac2274006b0aa5001ac0364006b0571001ac00d4015b0a890056c0884015b00ad0060c03ac018304190060c1044018301110060c15dc018308dd0060c13ec018301dd0084402b6114600ad8014802b60fa200ad82b5802b6007600ad82b7802b602d200ad856d802b60cc200ad8001802b60af600ad855c802b6156600ad82ae802b60ab600ad829e802b6146600ad8439802b611d600ad843d802b611f200ad8443802b6111e00ad844a802b60aea00ad8552802b6097a00ad8261802b6019200ad82bc802b60aee00ad8541802b604020856801ac0304006b00d9001ac15c4006b08a3001ac00a4006b07d1001ac15ac006b003b001ac15bc006b00d5001ac155c006b0169001ac15d4006b0aa5001ac1574006b055b001ac14f4006b0a33001ac21cc006b08eb001ac21ec006b08f9001ac221c006b088f001ac2254006b0003001ac15ec006b0ab9001ac2acc006b0aab001ac2b6c006b024d001ac0064006b0b1b001ac1554006b0ac3001ac2ac4006b089b001ac14fc006b052d001ac14ac006b056d001ac24cc006b0a21001ac1ec4006b0559001ac042c006b0111001ac035c006b00eb001ac037c006b04bd001ac0324006b0453001ac15e4006b08e5001ac2a0c006b0517001ac0804006b0721001ac02b4006b00350089c1ee40227011d0089c242c15a5011180608044601b2011182b880446114601118014804460fa2011182b5804460076011182b78044601aa011182ab8044602d20111858d804460aaa0111837f80446157201118559804460aba011182ad804460a7a011185198044610e6011184758044610f60111847c80446110e0111844780446112a011182ba80446154a0111844d804460a5a011181c480446083a0111814380446050a011182b0804460e72011183758044601be01118472804460192036c8085c1ec402170a210085c24cc021706ff0085c0d740217035f0085c039c021704510085c0dec021703890085c1044021702870085c1d5c021704db0085c1ce4021707650085c09fc021706bb01d24030601b200c182b88030601aa00c182ab8030615b600c18001803060af600c1801d803060ade00c1812680306163600c182aa803060dfe00c1845180306005200c183e8803060ad600c1800c80306158600c1856080306157200c18559803060aba00c182ad803060a7a00c185198030610e600c184758030610f600c1847c80306110e00c1844780306112a00c18513803060aea00c182b980306116200c1844e80306154a00c18296803060182010b80758042e0702010b820c8042e06f6010b81c48042e0822010b820e8042e0aee010b81428042e0eae010b846e8042e0ac2010b83758042e03ba010b806f8042e06da010b827d8042e0212010b82b68042e1266010b81d48042e0eca04508084c2aac02130a270084c258c02130a890084c08fc0451) (ReplayFast.packedGroup 4 0x56c02b4018305710060c15d401830aa50060c226c0183055d0060c156c0183053d0060c28cc018308730060c23ac0183087b0060c23e4018308870060c223c018308950060c2acc01830ab90060c00a401830b1b0060c1554018300350060c0f0c018308e50060c000c0183057b0060c0f44018305770060c077c01830adb0060c195c018308a30060c14b40183037f0060c0e14018305050060c00ec0183056f0060c0934018307d10060c15ac01830ac10060c289c018305730060c22c40183052b0060c063c018301fb0060c1e4c018301ef0060c191c0183064b0060c1a8c018305790060c12f4018300c10064c14640193068f0064c113c019300e90064c2634019304f50064c158c0193069b04e340306015a00c182b880306163600c182aa80306005200c1801a8030607a200c182bb803060a0a00c1856d80306000600c182bd80306007600c182b780306049a00c182ba80306154a00c1844d803060aba00c182ad803060a7a00c185198030610e600c184758030610f600c1847c80306110e00c1844780306112a00c1855980306157200c181e18030611ca00c180ef803060cae00c180fd8030603de00c18351803060af200c1825e803060e2600c1828e80306047e00c18237803060a7e00c1839480306114600c182968030606f200c181c280306155600c1856080306144e00c185618030611b200c1854680306112e))
def a11 : List (Nat × Nat) := [(26,0x1b00c105b024006c010), (86,0x2c20c105b024006c010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51d0032c15e400cb06630032c059c13210055845180156006a0055845580156006200558598801560a1a005582ba80156154a005582ae801560ab60055829e801561466005584398015611d60055843d8015611f20055844380156111e0055844a8015615660055855c801560006005582bd8015615a200558561801561582005582b9801561162005585138015612c600558014801560fa2005582b58015600320055856d80156156a00558558801560a7e0055854680156112e005584488015611120055847d8015610fa005584768015610ea00558464801560a560055854480156015a005583dc80156154e0055808f8015602b600558541801560cd2005580288015609c60055806680156127200558594804ea00a300350028c00a400a30b1b0028c155400a305590028c0ae400c900318451800c6006a00318457800c6115600318014800c60fa2003182b5800c6003200318001800c60af60031858d800c60aaa0031856d800c6157200318558800c60aba0031829f800c60aea00318295800c60ade003181e6800c615ee0031857c800c6018200318018801461552005180918014600a2005580868015608160055825d801560982005582bc801560aee00558331801560cae005583518015613220055810e8015601de0055827d80156019a005580718156200a308a30028c00d400a308af0028c22ac00a300310028c04c400a3052b0028c00a400a307d10028c15ac00a301250028c030400a3056f0028c15d400a30aa50028c157400a3055b0028c14f400a30a330028c21cc00a308eb0028c21ec00a308f90028c221c00a3088f0028c225400a30ab30028c2ae400a300030028c15ec00a30ad10028c006400a30b1b0028c155400a30adb0028c2ad400a3053f0028c2a3400a308970028c224400a308890028c23ec00a3087d0028c23b400a308750028c232400a302c10028c0b2c00a305590028c155c00a300cd0028c198400a300390028c015400a300fb0028c26cc00a306410077400c6018200318014800c61636003182aa800c60ade003181e6800c60aea00318552800c60aba003182ad800c60a7a00318519800c610e600318475800c610f60031847c800c6110e00318447800c6112a00318559800c6157200318001800c60af600318451800c6006a00318455800c615a200318561800c61582003182b9800c6116200318513800c612c600318457800c60fa2003182b5800c600320031856d800c6156a00318558800c60a7e00318546800c6112e00318448800c611120031847d800c610fa00318476800c610ea00318464800c60a560031801880146021a00518160801460596005182ac801460aae00518066801461272005183308014600720051802a8014601f60051809f801460466005180778014600a200c98114803260c8200c98541803260cd600c9801f803260242013a8018c228c006300350018c22bc0063056f0018c2be4006305750018c14fc00630ab90018c2bdc006300290018c2c6c006305550018c0f34006307d10018c000c0063057b0018c2b6c00630ab10018c1574006300c90018c102c006303ef0018c15e400630031006ac13ec01ab00cd006ac038c0ab10031856d800c60cc600318561800c61582003182ba800c60ae600318458800c60aba003182ad800c60a7a00318519800c610e600318475800c610f60031847c800c6110e00318447800c6112a00318513800c60006003182bd800c611460031801a800c61156003184b1800c6115e00318014800c600320031801880356047600d5812080356100600d5807780356164a00d5832b803560ae200d58260815da006305750018c2a940063055d0018c156c0063053d0018c28cc006308730018c23ac0063087b0018c23e4006308870018c223c006308950018c2acc00630ab90018c000c0063057b0018c228c006300350018c22ac00630ad10018c2b0c00630ac10018c15cc006308b10018c289c006309630018c00c401ab022b006ac0804150500c982ba80326154a00c982ae803260ab600c9829e80326146600c984398032611d600c9843d8032611f200c9844380326111e00c9844a80326156600c9855c80326000600c982bd80326114600c9801a80326115600c9856880326158600c98560803260ae600c9845880326144e00c984b180326003200c9858d803260aaa00c9856d80326156a00c98558803260a7e00c9854680326112e00c9844880326111200c9847d8032610fa00c984768032610ea00c9846480326058200c98165803260ab200c982ab80326019a00c9849c80326007200c9802a8032601f600c981198032600a200c9801882a0a018308a30060c00d4018308af0060c15bc01830af90060c15d40183053f0060c2ae401830af70060c00a401830b1b0060c1554018303cd0060c2a940183055d0060c156c0183053d0060c28cc018308730060c23ac0183087b0060c23e4018308870060c223c018308950060c2acc018300030060c15ec018308ab0060c2b44018307d10060c15ac018300190060c2b6c01830ab50060c2ac401830a8d0060c225c018308910060c2224018308fb0060c21f4018308ed0060c21d4018308c90060c14240183040b0060c1034018302c10060c0b2c018305590060c155c018300cd0060c24e4018301610060c00e401830a830060c08cc006100ad82ba802b6154a00ad82ae802b60ab600ad829e802b6146600ad8439802b611d600ad843d802b611f200ad8443802b6111e00ad844a802b6156600ad855c802b6000600ad82bd802b6114600ad801a802b6115600ad8568802b6003200ad859881e62006b08a3001ac00a4006b07d1001ac15ac006b0019001ac000c006b057b001ac2b6c006b0ab9001ac2acc006b055d001ac156c006b053d001ac28cc006b0873001ac23ac006b087b001ac23e4006b0887001ac223c006b0895001ac15d4006b0aa5001ac00ec006b056f001ac0934006b0aab001ac00d4015b05050056c02b4018301870060c04a40f31) (ReplayFast.packedGroup 3 0x8f48032c015400cb02210032c076c00cb023f0032c064c00cb08a30032c00d400cb08ab0032c00c400cb0b310032c15d400cb0aa50032c157400cb055b0032c14f400cb0a330032c21cc00cb08eb0032c21ec00cb08f90032c221c00cb088f0032c225400cb0ab30032c2ae400cb00030032c15ec00cb0ad10032c2b0c00cb0ac10032c15cc00cb08b10032c289c00cb09630032c22bc00cb00290032c1f4400cb056b0032c006400cb0b1b0032c155400cb0adb0032c2ac400cb052d0032c08a400cb08030032c08ac00cb051f0032c13d400cb0b250032c031400cb05710032c15dc00cb09330032c288400cb04190032c1c1400cb03d10032c24c400cb00e70032c11e400cb05170032c10f400cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab10060c15d401830aa50060c2a34018308970060c2244018308890060c156c0183053d0060c28cc018308730060c23ac0183087b0060c2b6c018300030060c15ec018300cb0060c23f4018307c50060c2b0c018307c90060c031c018305670060c13ec018304f50060c2c0c01830afb03ab402b60a4a00ad8108802b60fbe00ad828b802b613c2) (ReplayFast.packedGroup 0 0x60c14fc0183055d0060c228c018300350060c22bc0183))))
def a12 : List (Nat × Nat) := [(24,0x16c090040018006c010), (26,0xc105b024006c010), (40,0x2d813a09003080d803c010), (42,0x2c00b6048020006c010), (50,0x16c09004000f806c010), (86,0x17e8ba217c07883a01a00cf05782000fa074030817009a03c), (96,0x16c09001f80d8062010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40d008dc100c0237052d008dc2664023706d3008dc142c023704e5008dc0adc023708a3008dc229c023705e5008dc17a4023705eb008dc00240237002704a9403ce0a5200f382fe803ce0eaa00f3836d803ce0dae00f3835a803ce0c0e00f3808d803ce114600f38453803ce115200f38516803ce0c9e00f383f3803ce0cb200f381a6803ce025200f38090803ce0a4a00f38127803ce0c0600f3837e803ce08be00f38088803ce143a00f38195803ce108e00f3823d803ce08ee00f38272803ce091e00f38251803ce0ede00f3820d803ce088e00f38220803ce0e5200f382f6803ce109200f38206803ce0be200f3813d803ce04fa00f38051803ce0a1200f381f3803ce0bca00f382f5803ce01e6013182f4804c601f20a748090c181c024305fd0090c04840c090129808d804a6115201298303804a60a52012982fe804a6024e01298301804a6049e0129808b81812024f034d0093c1d54024f06b50093c2874024f048f04224046e0c0e011b82948046e0bfa011b83aa8046e0ea6011b83a68046e0db6011b836b8046e0d6a011b83558046e0a5a011b808d8049e0c0a012781278049e0c060127837e8049e08be012784238049e024a012781948049e0686012781a68049e115e012781d88049e087e0127808e8049e09560127838c8049e161a0127842f8049e0192012782068049e0522012783908047a024b09b105034047e0db6011f836b8047e0d5e011f81ab8047e0686011f85068047e140e0326808dc181c02370529008dc17f402370755008dc1ad402370525008dc04840237011b008fc047c024b04830092c1ca4024b08450092c1cdc024b046b0092c180c024b01230092c0d54024b0343053e4048e0db60123836b8048e0656012381928048e0dee0a068090c0484024708a90091c0d34024704850091c0464024703f10091c0f6c024704a50091c2c44024704450206404860eaa012183a6804860d6a01218355804860a5a0121808f8048616120121838c804860f12012181f281032023f052d008fc0474023f08af008fc1bdc023f071303be4047607620a86808dc14b40237074d008dc1aac02370a69008dc1c6402370a8f008dc0f8c0237049d008dc1c4c023708af008dc0ec4150d011981a6804660e1a0119824280466022a011981f1804660ee607a0808bc1214022f070d008bc0d34022f0113008bc0454022f072b008bc1dcc0f41011583aa804560d6a01158394804561612011582358129a022705050089c1c74022707210089c0fc4022703db0089c0f4c022704a50089c2c44022702910089c1114080d0111837e804460a42011183aa804460d6a0111829380446069a0111850e8044608be0111824780446108e011184228044609460111820280446088e04768086c1d44021b074d0086c1834021b08d90086c19f411b5010b837d8042e0696010b836b8042e0db6010b813a8042e0656010b83aa8042e0d6a010b815f8042e0f7a010b83d98042e0f16010b83978042e0e6a010b814f81ca2021307110084c0aec06d500ef836c803be0dae00ef81a082762004700230077c009401df01430077c02ac115900eb83a2803ae0e5200eb839c803ae0e6200ca8072c143401cb04bf02034037e01be00e58309803960c2a00e5830b80396118e08b6806fc036401bf08c7006fc186c01bf061d045d40366117200d9830c821c201af04dd006bc1adc01af06bb03d5403560e6600d5839d8032a019b051b0066c06f4019b01a900e94022e0cbe008b826a8022e04de008b81388022e09ca008b82688022e0ff6008b807f8022a019704dd01454026e0c42009b8312824d200f7044f003dc293400f70413003dc109c0ead007380d1801ce03ae0073804e801ce0f760073808a801ca00d300950034c024c00d3007b0034c01a413c9005381678014e079e00dc8025c0704009701bf05154012600a60049804d80126027a004984df801260096004980248032e099e09c08064c1ca4019308450064c11740193040d0064c2c34095500c181a880306094600c182528030608ba00c1824781ca2015f051b0057c24c4015f044f0057c109c015f040f03ab400be0a36002f820d800be062e04548016c2bdc005b040d0016c2c1c005b03cf0016c0efc005b08450016c1394005b02d10016c213c005b038d0016c09ac075500018000800b6003e002d807a800b6005e002d8079800b60c8a002c8032c10cc00cb03b70032c0f9400cb04f10032c00fc00cb07150032c1bc400cb03150032c2b3400cb09c30032c1f3c05f50055818a8015610a200558566801560f9e044c8028c13d400a300af0028c0bd400a306dd0478400fe0e2a079e801ac2a4c006b02c50583400c60e060031820f811d200530aff050a400660832001983b5800660a56001982968006606e2001981b7800661022001981dc800660796001985738006608fe0019823a80066115e001983b4800660a3e00198382800660e060019800c800a608da002981b9800a6157e00298266800a604be00298357800a61266002983ab800a6084a0456800cc1da4003303cb000cc13f400330461000cc1f94003304cd000cc097c003306ad000cc2bdc0033084302064000e15b60003858d8000e0aaa00038001800660af60019801480066003200318294800c6049a00318123800c6049200318125800c60ade003182bc800c60aee003182b8800c6079a003183b5800c60e0a0031820c811d2003308a3000cc00d4003308af000cc00a4003307d1000cc15ac003300190018c000c0063057b0018c2b6c00630ac30018c2ac4006305750018c2a9400630a8d0018c225c006308910018c2224006308fb0018c15740063055b0018c14f400630a330018c21cc006308eb0018c21ec0063053f0018c00c4007f0055001fc062c007f0193001fc0194007f04fb001fc032c007f00cd001fc23f4007f0051001fc1f24007f07c5001fc155c007f0661001fc05a4007f00c1001fc03b4007f0641001fc1954007f003f0064c1584019300090064c24fc11e9) (ReplayFast.packedGroup 4 0x4860ed60121835a804860eaa012184228048607b60121853d80486078e0121837e804860a36012183a6804860db60121836b804860d66012183558048611520121829680486024a012183c4804860e320121827f80486086601218534804860f3a012183a1804860e8e0121838b804860e260121820380486073a012184578048609a2012181338048604da01218433804860586012182268048606b60121823980ca2023700f3008dc092402370603008dc091c02370605008dc1dac023706fd008dc034c02370527008dc14a4023705fd008dc1d540237074d008dc1b64023706d7008dc1ad4023706ab008dc11ec02370475008dc11940237041b008dc210c023705ed008dc29ec02370655008dc17bc02370637008dc02a40237011b0090c22a4024305f50090c14b4024301210094c29a402530b110094c1fb40253049d0094c17e4025307190094c145c025304430094c11240253044b0094c22ac025308af0094c1c5c02530a770094c100c0253039f0094c1394025309290094c0c0414e501218454804860a5a012183aa804860ea601218507804860e860121838e804860f12040c808dc181402370755008dc1ad4023705fd008dc210c02370a7b008dc17bc0237074d008dc1b6c023706d5008dc1c3402370a57008dc1eb40237079b008dc1bd4023705f9008dc122402370517008dc112402370a25008dc1ca40237))
def a13 : List (Nat × Nat) := [(0,0x18009804801600a004902080f8070030010006402200e), (1,0x5b024006c010), (12,0x1c508003f81fa0f907883841920b604801e00e0060), (17,0x38a110048018405a0200088038018008), (20,0x174023c0a204f015c09e03e011008003200e), (22,0x4001f20f207703981c20dc06a034019e0cd064030015e09c049024010c060), (23,0x4001f20f107703b01820a9), (24,0x4001f20f406c0324152078), (26,0x4001f20f207083501a00cd060827c124060), (31,0x4001fa0f406e033415a07c), (36,0xaa8111067027810807203701780a8050027812407c02f010007c01c004), (37,0xe806ed03881bc0c802f), (40,0xbf05cf07602f015a08c02080c4058011), (41,0x10007c83841bc0cd0628304132060), (42,0x10007903c41d80e406803341820ad05102300e002c), (50,0x8003f41e40f1072038419a0c105682880f8070), (52,0x155025c0ae03700f806002f01680a401c004), (57,0x4bc15008003881b809204501c00c0052024), (61,0x4001e40f107703901a00cd05802a4144070), (69,0x3401800b0056024411c088040010407003001780b4054024), (77,0x4a015006801800a401e007), (87,0x2000f907903c41dc0e406803341600a2), (96,0x4001fe0f907903b81bc0d405d82bc12407e), (100,0x8003fc1f20f207703a81c20de06d03501a00cd05d02480fc060), (101,0x1b00b8050026412c094), (102,0xb801c40d6068028013c06002d), (106,0x1ae0c705c0280132094), (107,0x1700a004e826411e087), (108,0x5540450218108004), (111,0x57e049022810c084), (114,0x3f41c20de06e03401820a0), (117,0xf206f83501700a004d8264128092), (119,0x19e0c105b82c015e0a3), (121,0xf106402dc14608103f0180090041), (132,0x30417c0b8058027c13a040), (133,0xde06082ec16e0a304f8264110018), (134,0x1cb0e060a3), (136,0x2000ff07c83c41c20bb05b828c140060), (137,0x2000ff07e83e81f00f1070836c1b20c805f01f80f8060), (138,0x2000ff07d03841b40d405f02dc14607e), (139,0x2000ff07e83e01e20e106c83201760b705181f80f8060), (140,0x2000ff07e83841b40bb05b828c0fc07c), (141,0xf106c032016e0a30408180090041), (142,0x4001fe0f1070835419e0c5), (143,0x1c507f83d81ac0bf05c02dc146098), (144,0x2000fe07e83e41e20e106c83201740b705181f00c003e), (145,0x38a0f605f02dc146096), (146,0x71416e037), (147,0x3fc1f20e106c82ec16e0a3)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed847082332018f08990063c2344018f08e70063c1c6c1199009182d2802460b3e0091825d81682008f01c70023c08ec008f01030023c0404008f09750023c01bc008f01e70023c0244008f00470114402ae0be600ab836a802ae08f600ab837a802ae0a0a00ab81e7802ae09b200ab85118178a014b07550052c1ad4014b04b90052c210c1081004d80fc8013603b2004d807c801360c9e004d8286801360d56004d8359801360d5e004d835a8013601be004d84398013610ee004d843c8013610fe004d8441801361116004d8304801360eaa004d83a6801360db6004d836a801360a42004d84fd801361246004d8326801360d3e004d828e801360d4a004d8353801360dea004d8367801360da2004d839480136119a004d82838013611c2004d83058013611ae004d83c8801361166004d802b80136113e004d82cc801360bce004d8421821720057002b0026c05ec0099005783aa8015e11620057835a8015e11660057844f8015e10860057824e8015e09320057825d8015e0a2e005784618015e014e005780cf8015e038601d48008c228c002304fb0008c26bc002308a90008c0d240023034b0008c17ac002305f70008c180c002306570008c181c002302490008c0784002308a70008c196400230011002bc17ec00af05f1002bc180400af059d002bc0cc400af0333002bc139c00af0755002bc1ad400af0505002bc1e0c00af03c9002bc141c00af0af7002bc021c00af05f9002bc015c014b00070052c17fc014b00a70052c070c014b09a50052c2bc4014b01d90052c07e4014b023b0052c05ec014b09930052c218c014b01ef0052c08bc014b01970052c1a9c014b0209048a4001e0a1a0007825d8001a00af09af002bc17dc00af0603002bc195c00af08a9002bc229c00af032d002bc1b6c00af06d5002bc181400af0785002bc1a8c00af06f5002bc07bc00af06cf002bc07e400af05e9002bc015c124d008782838021e07b2008781c680f5a002305f10008c17dc002306070008c1b5c002306d50008c0724002309d70008c05f400230af10008c17b4002304f50008c02940023084b0008c09640abd00098092800260db60009836b8002608be0009808f80ca2000f05050003c17f4000f07550003c1d34000f06b50003c1aac000f05250003c001c001308a90004c17d40013052d0004c04940013072d0004c1e24001307190004c0f9400130a690004c00240023079d0008c1b8c002307130008c1e34002308af0008c1ca4002307cb0008c120c002302910008c181c002303d30008c031c024100098282800260eaa0009835a800260dce000983b5800260f1a000983948002607a6000983a1800260522078e8003c1494000f00d30003c17f4000f06b30003c1aac000f070d0003c03c4000f0a690003c17e4000f00090003c021c000f07ad0003c2104000f0b110003c1bcc000f051d0003c1dcc000f0a8f0003c10d4000f052d0003c17bc000f08a30003c229c000f00070008c0044015705e90055c0084015703310055c0a94015702a70055c09a404c9002183aa800860db60021836c800860dae0021835a8008606760021814c800860e520021839b800860e6a032a8008c1f9c002305ef0008c1414002300d30008c17f4002307550008c1b6c002306d90008c1ad4002300ed0008c1e0c002302910008c03dc0023033b0008c0a7c002300eb0008c17ac002304070008c015c002305010008c0eec002303b10008c249c0023055f0008c17ec002300f50008c02ac002300110010403de0bde00f7832f803de0c0600f7832b803de069200f781a6803de069600f782f8803de0c0e00f782f5803de00f200f78050803de03c200f78019803de00ae00f784a5807ba01db07e70076c180c01db06570076c141401db06db0076c1b5c01db05e50076c0f4c01db005d0076c18cc01db07370076c1cd401db09270076c0cac01db00f70076c0d2c01db09f302f54021e0a0a008783aa8021e0e9a0087836d8021e0dae0087835a8021e0d56008781f18021e07d2008781ed8021e10860087838c8021e0bd2008784228021e0f060087839b8021e0e6a008783c68021e0a5a008783308021e0c06008782f28021e0656008783f38021e145a008781a68021e0696008783038021e0bd6008780f08274a001305250004c29a4001305f90004c1b9c001304f70004c1bdc001306f90004c1bec00130a710004c1eb4001305ed0004c1794001305170004c10d4001303e90004c17bc001305e90004c197c001300090043c18dc010f00a90043c0174010f00870076c03fc01d900f18386803c60a0a00f183aa803c60e9a00f1835a803c60d5600f18242803c6091200f18303803c6108a00f183c1803c60c0600f182f2803c6023600f1852b803c601e201298079804a607c6012981f4804a61086012981fe804a608020129837b804a60e32012982f4804a60e6e01298296804a60cc201298451804a6114e01298516804a603c20129818d804a6066e012984e9804a60f1605ea808dc122402370755008dc1b6c023706d7008dc1ad4023706e7008dc1dcc02370729008dc1cdc02370735008dc1e340237032b008dc0494023703330453403c60d6a00f183aa803c6091200f18422803c60c0600f1832b803c60e1a00f18292803c60e9a00f18355803c614ae00f183cd803c60f4a00f182fc803c60a2e00f182f7803c60cbe00f18079803c60dca00f1837b803c60df200f182f6803c60c6e00f18054803c6000e00f18043803c601fe00f180788046e145a011b82968046e0e5a07188003c1344000f0007008dc00240237055f008dc17a4023702cd0151403ce0eaa00f383a6803ce0db600f3836b803ce0daa00f3835a803ce0dea00f38512803ce0e5e00f38296803ce0e5200f38453803ce0e6e00f3839a803ce0666032a8069c17f401a707550069c1ad401a705290069c03cc01a705270069c092401a702470069c034c02370603008dc18140237076b008dc046c025308450094c0f6c025301210094c12240f59) (ReplayFast.packedGroup 3 0x1298177804a60fb60129851c804a60746012981d2804a606ea0129816b804a60eae01298195804a610260129824f8245a001704f10005c1ea40017000b00444048609860121825a80486097a01218527804860e96081c808fc1ad4023f06f9008fc16dc023f0349008fc0b4c023f0a47008fc20a4023f0757008fc2b8c023f02e901814041e0e12010782788041e05ce0107821480bea008307090020c2644008302150020c145c008300bd0020c261c008304d10020401760d92005d83638017609ca005d802e8041e0f02057e807bc24ec14c500f18290803c603c201f08076c224c01db052b0076c14b401db0a3b0076c041c01db08cb0076c1f44116900c783058031e018e00ed838e803b60e42))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1298453804a600f20129832d804a609e201298067804a609e601298393804a60e4a01298391804a60d9201298358804a60d5a0129835a804a60a360129854e804a60a8a01298005804a6011a0129804f804a600ea0129848f804a6143e012984dc804a6013201298289804a60a860129828c804a60a8e01298269804a6075e0129822b804a6147e) (ReplayFast.packedGroup 1 0x1298406804a60c6e01298451804a600ce01298328804a6115201298383804a6135e01298452804a60dee))))
def a14 : List (Nat × Nat) := [(3,0xfd07883841b20c805b828c090041), (4,0xe283fc1f20d605c02dc146098), (5,0x4b009a03c01800b4054024), (8,0xe203f81f00e106c832017e0b805b828c132048), (16,0x1f40d906a02f81780bb05c02dc14609d), (21,0x11e04f01fc0ae03e01b808003e01a), (32,0x17c08e03f01760ad054827012208003e81d00b803c01d80b004001d), (35,0x1c40a083f815c08003f819c07c03801b80bc05401f), (38,0xa083e81c20d605e02e015c0a304c82000fe07903b015809204101e00dc04001a), (43,0x3a085c01f40f407083581780a304001fc0f8079039012408202f), (46,0x7002a4126091030010404201d), (67,0x3e81c20de06d833c19a09a), (72,0x2020a303e01c00c0013), (82,0x3f41f40f907083581760a3), (85,0x4602000f607a03841780b805902b814607801b80b804001f), (99,0x6ec34c81680ac054), (105,0x78832016e0a30408180090041), (118,0x6ae342996c38a065), (120,0xbc02000fe07903a01a0070037), (121,0x3ec1e80da06c83301900bc05d82e016e0a3), (123,0xfc07882f01600ad0548274126091), (131,0x1e20eb05d82c015a0a4), (141,0x3f41f60f506c82ec16e0a3), (143,0xf207883981c00bc05d82dc1600a9052024c0c002e), (144,0x2020f5078830417c0bc05d82b8158093), (148,0xe204001e20cc06082a012609001800bc05a010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f822f8027e148a009f82a98027e0aa2009f81018027e045e009f85028027e12be009f83498027e0ef20074804ec1c9c013b06b5004ec0114013b0757004ec2294013b0321004ec0c8c013b031d004ec22a4013b04ed004ec1f9c013b0707004ec2924013b009d004fc14ec013f0139004fc0c34013f04c301b4402761152009d8452802760642009d8393802760d6a009d8022802760eae009d8383802761492009d851f802760fce009d828a80276063a009d828f8027614ce009d8453802760e3e009d8392802760e46009d829b802760fd2009d84628027610e6009d84758027610f6009d844080276110a009d8446802761126009d851b802760a9a009d8458802760d8e009d83288027609da009d803380276019e009d804e8027e0a9e009f848b8027e14aa009f85328027e00ea009f840d8027e03e6009f83e68027e0a3a01f0804ec13cc013b051b004ec22a4013b08a7004ec2294013b06c7004ec13b4013b04c3004ec2984013b0539004ec206c013b0129004ec01e4013b07cd004ec11c4013b0457004ec0ed4013b03ad004ec150c013b0547004ec247c013b009d04dc40116114a004581908011606460045818e801160a3e0045853380116114e0045838f801160e4a00458391801160d6a0045829b801160fd2004584628011610e6004584758011610f60045844080116110a004584468011611260045851b801160e4e004582a6801161162004583288011609da00458288801160ebe004582318011608d2004582a7801160aa60045806880116008a009f804f802de026600b7809c802de00ce00b784ab802de00ea00b784af802de046a00b78104802de038a022e804fc0114013f08a7004fc2294013f0469004fc154c013f00d1004fc118c013f054f004fc1444013f0321004fc0c8c013f031d004fc147c013f0a67004fc22a4013f071f004fc1c94013f0723004fc1ad4013f0537004fc1fa4013f08c5004fc21cc013f08eb004fc21ec013f0881004fc2214013f088d004fc224c013f0a37004fc1c9c013f054d004fc22c4013f06cd004fc1b1c013f0651004fc13b4013f00fd004fc07e4013f023b004fc01d4013f01f1004fc2a64013f0067004fc1474013f06a5004fc1544013f053b004fc257c013f070d004fc0824013f06f5004fc21bc013f081b004fc151c013f0309004fc0b8c13b10045845380116114a00458234801160aa6004580688011608c6004582a7801160ec6004583af80116063a0045819080116104a004583a78011606460045828f801160a3600458533801160e3e00458392801160e460045835a801160a6e004583f480116118a004584398011611d60045843d8011611020045844280116111a0045844980116146e00458393801160a9a00458458801160d62004583288011609da004580d28011614aa004582a1801160412004580228027e00ce009f829d8027e0272009f82a08027e0266009f832c8027e043a009f811d8027e0f2e009f81178027e10de009f82858027e0d2a009f82a38027e133e009f81d78027e0aa2009f81d08027e0752009f81358027e1232009f829a8027e0fb2009f80bb8027e097605488022c2294008b04690022c154c008b08a70022c1c7c008b07250022c1c8c008b06b50022c14dc008b07e90022c2314008b08730022c23ac008b087b0022c2204008b08850022c2234008b08930022c28dc008b07270022c1534008b08b10022c118c008b054f0022c2954008b02090022c0694008b05430022c0344008b07630022c1d7c008b051f0022c299c008b09ad0022c1944008b009f0022c1504008b01330022c1964008b01030022c0414008b023b0022c02dc008b07970022c08bc008b086f0022c142c008b069b0022c0714008b05470022c20dc008b053b0022c0ebc008b0045009dc0e840277026b029a4027e114a009f82318027e0a9e009f80d28027e0a86009f838f8027e0e4a009f83918027e0d6a009f829b8027e0fd2009f84628027e10e6009f84758027e10f6009f84408027e110a009f84468027e1126009f851b8027e0e4e009f82a68027e1162009f852a8027e114e009f82348027e0aa6009f80688027e0ebe009f818e8027e0642009f84128027e0646009f828f8027e09da009f809c8027e09e6009f80418027e038a009f804f804ee03ea0096809cc22a4027308a5009cc1b1c0273053b009cc0c3402730303009cc28c4027302e3009cc20740273081b03e64027e114a009f83f38027e114e009f80688027e0ca2009f82768027e013e01398041804e6038a0a1e804fc027c027308a9009cc1c1c027308a5009cc1bdc027309af009cc229c02730727009cc1ad40273051b009cc04e402770a61009dc14e40277065b009dc04a402770079009dc0224027703b5009dc145c02770a53009dc115c02770a4903ab404e604360139811b804e614ce01398453804e6096a0139825e804e6098e01398261804e60aa601398416804e60a92013982a7804e60406013983cb804e60cba0139842b804e60d46013980c0807ba026f0815009bc2044026f0545009bc1dd40a85013582a6804d60a2e01358492804d60c1a01358033804d609e60135850f804d613720135828c804d6132a0135834a804d60a8e013582a5804d6117a013584c6804d6075a013580e3804d612c204568099c26940a8101318033804c60ca201318276804c601fa01318080804c600ea0131850f804c60d1e0131834a82632011b08150046c228c011b08a70046c033c011b00670046c1944011b042f0046c143c011b07490046c13b4011b071f0046c1c94011b07230046c1ad4011b05370046c1fa4011b08c50046c21cc011b08eb0046c21ec011b08810046c2214011b088d0046c224c011b0a370046c1834011b07270046c1534011b08b10046c13cc011b051b0046c02340263009f0098c01d40263091f0098c287c026305130098c1a3c026305430098c1464026308db0098c2634026303b50098c183c026301c50098c114c026304570098c25840631) (ReplayFast.packedGroup 4 0x116114a004581908011606460045818e8011614ce0045845480116114e0045838f801160e4a00458391801160d6a0045829b801160fd2004584628011610e6004584758011610f60045844080116110a004584468011611260045851b801160e4e004582a68011611620045844e801160d9a00458365801160ca20045827680116008a009d83ab802760a2a009d804e8027e0a82009f85168027e134e009f832c8027e01fa009f80fc8027e043a009f811d8027e016e009f80338027e00ea009f852a8027e0a9e009f822f8027e013e013982a9804e60e1201398173804e6067601398291804e6090e013983bc804e60aa20139846e804e60d0a013983438085a016f0727005bc1ad4016f0757005bc1454016f051f005bc299c016f08a9005bc1c7c016f0725005bc1c8c016f0537005bc1fa4016f08c5005bc21cc016f08eb005bc21ec016f0881005bc2214016f088d005bc224c016f0a37005bc1534016f08b1005bc1b34016f06cb005bc14ec016f0ae3005bc0ba4016f0303005bc0c24016f009f005bc153c016f0917005bc2954016f048d005bc2a64016f033b005bc1c340aa1009f82768027e1036009f829c8027e0a3e009f85338027e1152009f84538027e114a009f838f8027e0e4a009f83918027e0d6a009f829b8027e0fd2009f84628027e10e6009f84758027e10f6009f84408027e110a009f84468027e1126009f851b8027e0e4e009f82a68027e1162))
def a15 : List (Nat × Nat) := [(34,0x7101ee0f1072024c12003701800a4048010), (70,0x12d078839419a0ac049824006002f01500a4048010), (152,0x3ab1c0c28206d03200f806e03001780a8052024), (153,0x2800c0049824010003e01d80e0060010), (154,0xeac70309703a81d00cd060824c12006d03200f806e03001780a8052010), (155,0x1c5072824c120010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3210035c0c8c00d7031d0035c22a400d7051f0035c1b3400d706c70035c1b2c00d704ed0035c011400d706370035c0c6400d7074b0035c143c00d703050035c033c00d7076d0035c117c00d706f50035c154c00d700d10035c154400d708230035c080c00d7033b0035c08bc00d704ef0035c022400d706950035c263400d7006b003ac1de400e900d183b6803460a4200d183a4803460a3600d1829280346096e00d1840580346101200d182a4803460a4600d1819a803460f2e00d184378034613fe00d180bb803460a8e00d18135814d2019f08290067c143c019f07490067c07e4019f00ff0067c14e4019f08a90067c147c019f07230067c1b34019f06c70067c153c019f09170067c033c01a306f50068c1d6401a3007f0068c1a8c01a305510068c12bc01a304850404401fe0a9e007f829c801fe0c6e007f838f801fe0e4a007f8391801fe0d6a007f829b801fe0fd2007f8462801fe10e6007f8475801fe10f6007f8440801fe110a007f8446801fe1126007f851b801fe0e4e007f82a6801fe1162007f828d801fe14ce007f8453801fe03e2007f8491801fe0336007f82a1801fe131a007f803f80346001600d18044803460a8a00d180d680346076a00d182a880346095e04568067c153c019f050f0067c18dc019f01f90067c1c7c019f07250067c1c8c019f06b50067c14dc019f07e90067c2314019f08730067c23ac019f087b0067c2204019f08850067c2234019f08930067c28dc019f07270067c1534019f08b10067c299c019f08a90067c229c019f051d0067c1dc4019f01f10067c1544019f019b0067c2134019f01ad04c6402de114a00b7818e802de0a3e00b78533802de115200b78453802de0e3e00b78392802de0e4600b7835a802de0a6e00b783f4802de118a00b78439802de11d600b7843d802de110200b78442802de111a00b78449802de146e00b78393802de0a9a00b78458802de0d9a00b78363802de0e1200b7805b8033e01a200cf83a58033e0a1e00cf83708033e013a00cf837a8033e08be00cf828e8033e0ee200cf82a78033e0aa200cf83298033e0cba00cf809c8033e0a8200cf8067804ee145a013b827a804ee0612013b8189804ee0266013b829d804ee101a013b8080804ee03f2013b810e804ee03e2013b80cd804ee131a013b8041804ee133e013b834a8287a019f08a50067c0c74019f00b70067c22a4019f07090067c0344019f074b0067c0274019f01390067c1504019f045f0067c153c019f06530067c1b34019f06c70067c1b84019f06f50067c1474019f08290067c10c4019f04f10067c0c8c019f051f0067c146c019f0a670067c229c019f02fb0067c1f74019f04ef0067c0b8c019f080d0067c14ec019f00670067c033c027700a3009dc04cc02770101009dc07e402770a1f009dc26e402770923009dc146402770547009dc150c027703af0229404e6114a013983f3804e6096a0a608068c02dc01a308a90068c1c2401a308a50068c0c8401a303230068c0c7401a307270068c1ad401a307570068c04e401a30a490068c027c01a301070068c04f401a306dd0068c203401a300450068c028c01a305410068c130c14c100b78454802de0e1200b78452802de064200b78191802de063a00b7828f802de14ce00b78453802de0d6a00b7829b802de0fd200b78462802de10e600b78475802de10f600b78440802de110a00b78446802de112600b78393802de154a00b78392802de0e9200b783af802de08c600b78234802de0a9e00b782a9802de0ca600b78068802de027200b7809d802de09d200b7836e802de101a00b78022802de027a00b78051802de0a8200b78530802de0ef600b78518802de105a00b782a4802de0cba00b78351802de016e013f8121804fe048a013f80f7804fe13d6013f846a81fba016f0553005bc229c016f0203005bc153c016f06a3005bc1974016f0a67005bc26b4016f071f005bc1c94016f0723005bc1ad4016f0537005bc1fa4016f08c5005bc21cc016f08eb005bc21ec016f0881005bc2214016f088d005bc224c016f0a37005bc1c9c016f054d005bc22c4016f0aa5005bc02dc027f0797009fc2954027f0171009fc05cc027f01f1009fc2354027f0225009fc240c027f08e3009fc199c0429013d829d804f605c60302809dc1d2402770139009dc229402770463009dc0c7402770321009dc2094027708a9009dc1c24027704f1009dc0c8c027706cd009dc1b1c027706f5009dc207402770435009dc1f7402770a31009dc0bec0277080d009dc1504027702e3009dc0114027700a3029d404e609ea01398189804e6008a080c804ec1c9c013b0723004ec1b34013b06c7004ec1ad4013b0757004ec245c013b06e1004ec1db40de9004584528011606420045819180116063a0045828f8011614ce0045845480116114e0045838f801160e4a00458391801160d6a0045829b801160fd2004584628011610e6004584758011610f60045844080116110a004584468011611260045851b801160e4e004582a680116116200458366801160d8e0045832880116008a009d8274802760c96009d831c802760c6e009d846c802760a72009d8384802760dea009d804e804e608b20139804f804e60eae0139845f804e608d2013982a9804e601a20139805b804e6047601398099804e6062a0a30805bc229c016f0553005bc0824016f0a67005bc22a4016f022f005bc21bc016f01c5005bc151c016f053b005bc0c24016f02e304ec4027e0e46009f83a78027e14ca0916804ec2294013b031d004ec147c013b0a67004ec22a4013b08a7004ec1c7c013b0725004ec1c8c013b06b5004ec14dc013b07e9004ec2314013b0873004ec23ac013b087b004ec2204013b0885004ec2234013b0893004ec28dc013b0727004ec1534013b08b1004ec2274013b045f004ec118c013b0a45004ec154c013b0757004ec2374013b0551004ec0344013b0107004ec080c013b0309004ec0c54013b053b004ec04cc013b01c7004ec08ec045d) (ReplayFast.packedGroup 3 0x6b50067c14dc019f07e90067c2314019f08730067c23ac019f087b0067c2204019f08850067c2234019f08930067c28dc019f07270067c1534019f08b10067c2274019f06590067c28b4019f0a670067c22a4019f06f10067c13a4019f06df0067c0224019f07570067c01d4019f05510067c12dc102d00758101801d6037600758117801d6038e08dc8035c229400d707e70035c229c00d70a670035c193c00d70a2d0035c13d400d701330035c08ec00d700ff0035c03f400d7071f0035c1c9400d707230035c1ad400d705370035c1fa400d708c50035c21cc00d708eb0035c21ec00d708810035c221400d7088d0035c224c00d70a370035c1c9c00d7054d0035c22c400d705390035c196400d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7582a6801d611620075844e801d60a7200758453801d60cb200758516801d614ce00758454801d6114a0075828f801d60d9a00758363801d608be00758231801d60aa600758067801d60dea00758522801d60a3a007583b6801d60aa200758101801d600ea02168067c154c019f05390067c229c019f00790067c1c7c019f07250067c1c8c019f) (ReplayFast.packedGroup 1 0x75838f801d60e4a00758391801d60d6a0075829b801d60fd200758462801d610e600758475801d610f600758440801d6110a00758446801d611260075851b801d60e4e))))
def a16 : List (Nat × Nat) := [(34,0x3880f7078839012609001b80c0052010), (53,0xe203dc1e20bc05882b012609002080dc052010), (58,0x1c40bf05f02580f907b83c41780b805602a412609002080c005e010), (63,0xe205e02580ff07c03c41dc0ec07402b012609003b01d00c803c01c00c0052010), (78,0x7f03dc1d40e605e02e015a093), (79,0x3e01ee0eb05f02ec15a093), (91,0xe203dc1e20ad049824006e010), (103,0x1c40bf04b01fc0f907883981580a9052824c12007602080c005e010), (156,0x7101fe0f106082e015a037)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a90051c2294014704eb0051c0b54014707a70051c2624014709730051c25bc014702e70051c262c0a71006784528019e1152006781a68019e0e1a006783658019e0d9a006782428019e0676006782778019e0e3e006783928019e0e460067835a8019e0a6e006783f48019e118a006784398019e11d60067843d8019e1102006784428019e111a006784498019e146e006783938019e0a9a006784588019e114e0067832c8019e1146006783f38019e0c9e006785168019e14ce006784068019e029a006780338028e0a7600a381748028e05c600a3840f8028e0eae00a3829c8028e095e00a382888028e0c6e00a380548028e0a9600a380998028e12d200a3807f8022200cf080d0033c229400cf08a90033c0d3400cf070d0033c1b2c00cf06cd0033c121400cf033b0033c13bc00cf05270033c1c7c00cf07250033c1c8c00cf06b50033c14dc00cf07e90033c231400cf08730033c23ac00cf087b0033c220400cf08850033c223400cf08930033c28dc00cf07270033c153400cf08b10033c228c00cf07e70033c193c00cf0a2d0033c299c00cf08a70033c028c00cf0067007ec04cc01fb00fd00a7c0404029f0a1f00a7c1464029f04a900a7c12bc029f054b00a7c26841329014d840680536114a014d845480536069a014d8386805360d96014d836680536090a014d819d8053609de014d8292805360e3e014d8392805360e46014d835a805360a6e014d83f480536118a014d84398053611d6014d843d805361102014d844280536111a014d844980536146e014d8393805360a9a014d8458805361146014d83f3805360c9e014d85168053614ce014d8453805360a1e014d83b880536029a014f81718053e0872014f829d8053e0f5e014f80518053e095e014f80998053e0a96014f80808053e132a0a1e80a6c1dc4029b050f00a6c2034029b08a500a6c22a4029b034d00a6c1c34029b06cb00a6c1b34029b048500a6c0cec029b04ef00a6c1494029b071f00a6c1c94029b072300a6c1ad4029b053700a6c1fa4029b08c500a6c21cc029b08eb00a6c21ec029b088100a6c2214029b088d00a6c224c029b0a3700a6c1c9c029b054d00a6c22c4029b08a700a6c1964029b08a300a6c1f9c029b064f00a6c28b4029b0a6700a6c14e4029b063700a6c02a4029b013300a6c03f4029b00ff00a6c0224029b051700a6c1ebc029b04af00a6c152c029b0a2900a6c06a41319014b84528052e1152014b81a68052e0e1a014b83658052e0d9a014b82428052e0676014b82778052e0a4a014b80808052e01fe014b807e8052e0e3e014b83928052e0e46014b835a8052e0a6e014b83f48052e118a014b84398052e11d6014b843d8052e1102014b84428052e111a014b84498052e146e014b83938052e0a9a014b84588052e114e014b832c8052e1146014b83638052e063a014b82348052e0dea014b80a08052e101a014b80a18052e0dc2014b83ac8052e0a72014b83d78052e0152014b82578052e0112014b82a58052e1452014b80d4826320287072700a1c1ad40287075700a1c0b9c10350141836680506115201418386805060d8e014184528050611460141818e805060dea0141823480506069a0141836580506090a0141819d805060a4a0141838f805060e4a01418391805060d6a0141829b805060fd2014184628050610e6014184758050610f60141844080506110a014184468050611260141851b805060e4e014182a68050611620141844e80506145a0141836e805060dbe0141829c805060eae0141846e80506147e01418174805060f5e0141829d805061496014182578050613b6054a809fc22a4027f070d009fc08ec027f0105009fc153c027f071f009fc1c94027f0723009fc1ad4027f0537009fc1fa4027f08c5009fc21cc027f08eb009fc21ec027f0881009fc2214027f088d009fc224c027f0a37009fc1c9c027f054d009fc22c4027f08a7009fc1964027f0a2d009fc228c027f08a5009fc0c74027f0a67009fc147c027f0aa5009fc1b34027f06c7009fc154c027f0917009fc1d24027f0511009fc04fc0283051d00a0c1a94028306a700a0c1bd40283098d00a0c08240283079700a0c08bc028301c500a0c1a6c0283097900a0c14ec0283083700a0c152c0283067700a0c02dc028308d500a0c206c028308e300a0c282c0283030b00a0c05cc0283081900a0c12ec0a91013f8391804fe122e013f83a4804fe0aa6013f80fc804fe0a9e013f8451804fe0c9e013f8452804fe063a013f8533804fe0a3e013f8364804fe0d8e013f80f8804fe1246013f80f7804fe0a86013f8282804fe027a013f826e804fe0512013f812e804fe101a013f80d0804fe0a96013f805b804fe008a013f8054814e2027b023b009ec03e4027b06b5009ec14dc027b07e9009ec2314027b0873009ec23ac027b087b009ec2204027b0885009ec2234027b0893009ec28b4027b0a67009ec229c027b0727009ec2a94027b0725009ec1c8c027b071f009ec14c4027b0155009ec0564027b0151009ec1524027b08e3009ec2354027b020b009ec1e5c027b0179009ec19dc027b066f009ec14d4027b07ff009ec14cc027b0a6f0495404ee0a26013b8454804ee0e1a013b8292804ee0e3e013b8392804ee0e46013b835a804ee0a6e013b83f4804ee118a013b8439804ee11d6013b843d804ee1102013b8442804ee111a013b8449804ee146e013b8393804ee0a9a013b8458804ee1146013b8452804ee0642013b8191804ee063a013b8293804ee08d2013b8242804ee0eae013b828a804ee147e013b8524804ee14aa013b84b6804ee101a013b82a5804ee05be013b8257804ee04ba013b8588804ee094a013b822b804ee0a62013b81ff804ee02b205488068c154401a3023b0068c087401a306b50068c14dc01a307e90068c231401a308730068c23ac01a3087b0068c220401a308850068c223401a308930068c229c01a306590068c299c01a307230068c1c7c01a305530068c080c01a30a030068c27a411c5) (ReplayFast.packedGroup 3 0xa98242802a6067600a98277802a60e3e00a98392802a60e4600a9835a802a60a6e00a983f4802a6118a00a98439802a611d600a9843d802a6110200a98442802a6111a00a98449802a6146e00a98393802a60a9a00a98458802a6113a00a98451802a60c9e00a98516802a614ce00a98364802a60a7600a98051802a6065600a9828f802a608d200a98431802a6132a00a980a0802a6012e00a983b8802a600de08dc8051c0404014700ff0051c13bc0147071f0051c1c94014707230051c1ad4014705370051c1fa4014708c50051c21cc014708eb0051c21ec014708810051c22140147088d0051c224c01470a370051c1834014707270051c1534014708b10051c229c014706590051c28b40147))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34d0054c1c34015306cb0054c1b34015304850054c0cec015304ef0054c229c015306590054c1c9c015306c90054c1ad4015300a9007ec0b4c01fb02e9007ec0b8c01fb032b007ec14e401fb0469007ec262c01fb0757007ec1dc4028100a982a7802a603f200a98080802a6114a00a9837c802a6115200a981a6802a60e1a00a98365802a60d9a) (ReplayFast.packedGroup 0 0x54c0404015300ff0054c2294015306f90054c22a40153))))
def a17 : List (Nat × Nat) := [(51,0x1c407f83f41ec0a80498240082010), (81,0xe205041560a9053824c12007102080c005e010), (84,0xe205041fe0fd07c02a41260900388104060010), (104,0x1b6838814107f03f012609002c810403a010), (157,0x1c407f83f41ee0e4064829012609003c81a40b2010), (158,0xe205041fa09804982400fe07903b0164082010), (159,0x38814107f03f41f00f70498240082010), (161,0x3981c80bb05582a014a093), (165,0xe205041fe0fd07b83d01260900320104048010), (166,0x1c407f83f41ca0a80498240082010)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14985338052614960149803c80526140a014983d380526038e08dc8051c04ec014705510051c0874014701010051c2294014706f90051c229c014706590051c28b401470a670051c22a4014707270051c1b34014706c90051c1b1c014706cb0051c149c0147034d0051c04f40147053b0051c05240147032b0051c2904014704eb0051c266c01470a650051c28fc01470a490051c1234014705390051c12840147033b0051c292c014700790051c0fec014700a300abc26e402af054900abc152c02af054700abc12c402af054f00abc207402af06a300abc1bd402af07df00abc0b6402af02db00abc151402af03ad0229405260a7601498452805261152014981a6805260aa2014980fc8052602020149838f805260e4a01498391805260d6a0149829b805260fd2014984628052610e6014984758052610f60149844080526110a014984468052611260149851b805260e4e014982a68052611620149844e80526114e0149832c8052611460149832780526145a01498533805260d9a01498363805260a3e014982348052608be014983ab805260a9e0149840e8052614ca014983518052615320149837a805260a72014982748052614960149803c80526109a014980dd8052611ba01498037805260d1e07a6809ec2294027b08a9009ec0d34027b0727009ec1b34027b06cb009ec1ad4027b0141009ec11a4027b0757009ec1234027b02e9019d404ee1152013b8452804ee0e4e013b8366804ee0d96013b835a804ee0e1a013b80ab804ee02ba013b819d804ee027a013b809d805260282014981748052608d20756809dc04f402770527009dc055c027708a9009dc1c34027706cb009dc1b340277015d009dc0cec0277015b009dc153c027701f9009dc03fc027708a5009dc1be40277071f009dc1c9402770723009dc1ad402770537009dc1fa4027708c5009dc21cc027708eb009dc21ec02770881009dc22140277088d009dc224c02770a37009dc1c9c0277054d009dc22c40277089d009dc228c0277064f009dc229c027706c9009dc14ec02770149009dc04ec02bf051f00afc078c02bf032b00afc290402bf02d500afc266c02bf04af00afc237402bf02e700afc152c02bf0971029c404ee0d9a013b8454804ee0e1a013b8363804ee114a013b837c804ee0dea013b828e804ee0a4e013b82a7804ee0e3e013b8392804ee0e46013b835a804ee0a6e013b83f4804ee118a013b8439804ee11d6013b843d804ee1102013b8442804ee111a013b8449804ee146e013b8393804ee0a9a013b8458804ee14ce013b8364804ee03e2013b8491804ee03de013b82a1804ee0276015f81958057e1482015f84cd8057e095e015f828a8057e12da054a809ec056c027b054f009ec22a4027b070d009ec07e4027b08a5009ec1be4027b08a3009ec193c027b0a67009ec1b34027b06c9009ec1b1c027b0553009ec04fc027b01e1009ec0504027b0149009ec1bd4027b051d009ec248c027b01ef009ec150c027b0505009ec04f402bf04dd00afc09740511015780ad8055e0a9e015784548055e0e1a015780fc8055e114a0157837c8055e09da015784518055e0c9e015785338055e0d9a015783638055e063e015781a48055e069a015780a48055e0aa60157837a8055e03c20157828e8055e03e2015784918055e03de015782898055e0a860157809e8055e04ba02de80a4c056c0293054f00a4c22a40293070d00a4c14940293053b00a4c064c029300ff00a4c03ec0293053700a4c229c0293065900a4c2294029308a300a4c1f9c02930a2d00a4c299c029304d700a4c1bc4029304e900a4c1b740293053900a4c292c0293007900a4c02a40293008900a4c002c0293051700a4c15140293015f00a4c0d2c0293034d00a4c0ccc0293053500a4c154c0293049900a4c07840293050900a4c0f94029303eb00a4c15240293053300a4c05dc0293005b00a4c25440293003300a4c061c029309c500a4c20140293096b00a4c250c0293015700a4c14040291015f807f8057e114e015f832c8057e0dba015f829c8057e1496015f82748057e0a76015f803c8057e0016015f82a28057e0112015f828b8057e02b6015f80548057e0a96015f83788057e1152015f83868057e0a4a015f80808057e114a015f837c8057e145a015f83668057e0d92015f83658057e02ba015f83d78057e0676015f82578057e101e015f809f8057e1492015f81958057e09d6015f816c8057e05b6015f84dc8057e08a6015f81d68151a02bb015b00aec229402bb06f900aec22a402bb072700aec1b3402bb06c900aec121c02bb048500aec266c02bb013f01954056e1152015b83868056e114a015b837c8056e0e4e015b83668056e0d96015b835a8056e148a015b836f8056e02b6015d81a48057614b2015d83ab80576090e015d817480cea02b708a500adc1be402b708a900adc291402b706dd00adc14e402b706df00adc13a402b7076b00adc148402b7070d00adc08ec02b7021d00adc040402b700ff00adc1c7c02b7072500adc1c8c02b706b500adc14dc02b707e900adc231402b7087300adc23ac02b7087b00adc220402b7088500adc223402b7089300adc28dc02b7072700adc153402b708b100adc229c02b7065900adc28b402b7053b00adc292c02b7007900adc022402b7014f00adc152c02b704b700adc106c02b70075023e4053e13b609688054c02a4029f055300a7c08ec029f01f900a7c0404029f071f00a7c1c94029f072300a7c1ad4029f053700a7c1fa4029f08c500a7c21cc029f08eb00a7c21ec029f088100a7c2214029f088d00a7c224c029f0a3700a7c1c9c029f054d00a7c22c4029f08a300a7c193c029f0a2d00a7c299c029f08a900a7c229c029f054f00a7c04fc029f01e100a7c218c029f014100a7c14ec029f01c300a7c08bc029f020900a7c02ec029f098d00a7c01bc012d01418452805060df201418454805060d9a014183648050606920141816980caa015300a9007ec22a401fb070d007ec12b414bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x97f00a4c22c4118501338452804ce1146013383f3804ce0c9e01338516804ce14ce01338454804ce114e013382a9804ce0a76013380a4804ce02660157827a8055e01420157829c8055e0dba0157817380bea0293071f00a4c1c940293072300a4c1ad40293053700a4c1fa4029308c500a4c21cc029308eb00a4c21ec0293088100a4c22140293088d00a4c224c02930a3700a4c1c9c0293054d00a4c22c40293089d00a4c14ec02930a2d00a4c299c029308a900a4c229c029308a300a4c04040293021d00a4c08ec0293013b00a4c15440293020300a4c052402af053900abc1b7402af02e700abc0bec02af031300abc152c02af09ab00abc263c11b9014984538052604060149832c80526145a) (ReplayFast.packedGroup 2 0x58e0e4e016383088058e1166016384618058e0b76016382ee8058e0386097680b0c183402c3060f00b0c20d402c3067d046d4057e1152015f84528057e069a0a6480aec227402bb08c100aec22c402bb01c304bb4055e0cfa015783418055e131e0157841a8055e116208c280a4c1834029308db00a4c23740293060f00a4c19fc0293))))
def a18 : List (Nat × Nat) := [(81,0x38814107f83901780a90498240082010), (84,0x7102820fd07c02a41260900388104060010), (126,0x3880ff07e83e4152093), (153,0x3880fe07603ac1cc0e405e02b8152093048010404c010), (157,0x1c40a083f41c80a90498240082010), (158,0x7101fe0e405e02bc152093), (160,0x1c407b02bc152093), (164,0x3971c0c2f80f207803981c808003e81e80cc03c), (167,0x1d58e061c409703900e206d01f00c005e02d), (171,0x1c0c2fc0f207802000fe07a035019c07c037), (173,0x1c40a083f41f20a90498240082010), (174,0x39785f81e40f004001fc07c02f), (175,0x1c407f83ac15a093), (176,0x3a01c0c1cc06a), (177,0x76a3a085f81fc0f0057024c10003e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95836480256103a0095823180256082a00958195802560fba0095816f80256065e009581a580256069a0095827a80256062200958266802560b2a009582f0802560aa60095802c80256001e0095809580256004a0095810b8025609a20095828b80bda001b06cd0006c22a4001b07090006c1b1c001b08a50006c1be4001b06dd0006c1bd4001b051d0006c13c4001b01d90006c13b4001b0a670006c228c001b07270006c1ad4001b07570006c0b9c001b015f0006c0034012b02fb004ac041c012b0947004ac145c012b0a3f004ac10b4012b031f004ac0d24012b081d004ac0b84012b0513004ac107c012b004f004ac1704012b05db004ac1724012b05c5004ac029c012b014500e64013e043a004f80ec8013e114e004f832c8013e14ce004f80138013e0b7e004f82ec8013e0386004f805380752004f0203010b400360e4e000d835a800360eae000d828a800360d9a000d8454800360e12000d836380036114a000d837c800360dba000d837a800360a3a000d811d8003603f2000d8451800360c9e000d85168003614ce000d8392800360e46000d838f8003609ea000d8183800360626000d818880036001a002780138013e02d2004f84588013e0126004f8027802560b7200958047802560b7e0095844280256148a00958446802560b7a009584498025601e2009584b6828da009f0a670027c28b4009f023b0027c1b74009f00270027c05a4009f015f0027c22a4009f02e70027c1b34009f07090027c1b1c009f08a50027c1be4009f06f50027c1474009f04f10027c07e4009f00f50027c228c009f064f0027c13b4009f08a70027c1b2c009f004f004ac00f4012b01c3004ac1764012b0487004ac2914012b042d004ac0cec012b05d7004ac0bdc012b031f004ac0d2c012b00f1004ac1344012b058f004ac144c012b0059004ac0b7c012b04cd00124013e1152004f84528013e0d9a004f83658013e001e004f8027802560b1e009582ec8025606960095824380cea0127013b02a84013e09a6004f85168013e0202004f80e18013e1306004f828a8013e0d9a004f83638013e0dea004f828e8013e0476004f80fc8013e114e004f832c8013e114a004f84518013e0fce004f83278013e14ce004f84548013e09ae004f83658013e0026004f80078013e0126004f82918013e0416004f805d8013e0676004f83d38013e0696004f80378013e0166004f82c98013e15e2004f85228013e009e009582858025610b6009580f78025610c60095848a802561226009580a9805fa01270a670049c22a4012708a50049c228c012706c90049c1b2c0127022f0049c08ac012701e10049c142c0127004f0049c164c0127034b01564013e1152004f84528013e0d9a004f83658013e090e004f85228013e0676004f81a581642007b023b001ec0404007b0093001ec0254007b00b3001ec02ec045d002780af8009e1152002781738009e0e12002782788009e01f60027807a8009e145a002785338009e114e002784528009e1146002783668009e0d96002782f08009e0aa6002782e08009e0bb6002782438009e085a0027819d8009e05ee002781a58009e09a2002782ca8009e00b2002780078009e14fe0027842c8009e004a002784d18009e0b92002782668009e14ba002784108009e0b12002782c18009e0066002780138013a001b03110006c0c4c001b03070006c13d4001b07270006c1ad4001b07570006c057c001b08a90006c0b9c001b05150006c1b34001b07090006c1b1c001b08a50006c1be4001b06dd0006c1bd4001b051d0006c13c4001b021d0006c0404001b00f90006c229c001b06590006c228c001b07e70006c193c001b0a2d0006c299c001b07250006c1c8c001b06b10006c1ab4001b06a90006c1c7c001b05250006c059c001b0a370006c224c001b088d0006c2214001b08810006c21ec001b008f0006c00f4001b05dd0006c169c001b05530006c2284001b05db0006c285c001b08eb0006c22cc001b08790006c21cc001b087f0006c220c001b088b0006c1824001b09970006c04ac001b02170006c25fc001b05170006c06d4001b0a2b0006c012c001b02f70006c1724001b006f0006c098c001b00970006c1f1c001b0a8b0006c1624001b00b90006c003402cb005f00b2c253c1175012b8454804ae114a012b8366804ae0d96012b8291804ae0676012b81a5804ae0b2a012b802c804ae001e09808047c1ad4011f059b0047c23dc011f0879050b400f60e4e003d8533800f6145a003d811d800f6060e003d8189800f602d2003d8458800f609e2003d836e800f61152003d8384800f60d6a003d83ab800f605ce003d810e800f6114e003d832c800f60d9a003d8363800f6114a003d837c800f60dea003d828e800f60a4a003d8101800f6042e003d828b800f605ee003d810a800f60256003d80af800f602ce003d8188800f609ea003d828a800f6020a003d8081800f61146003d8327800f6135a003d8392800f60e46003d838f800f602ca003d8461800f60b8e003d82d1800f604c6003d850b800f60b0e003d843c800f60fee003d84f4800f610fe003d8469800f61106003d8445800f60c12003d84cb800f6119a003d8470800f603d2003d8116800f6045e003d84fb800f6038e003d8047800f61456003d841b800f60d1a003d801e8240202cb08a700b2c080c02cb072700b2c1ad402cb075700b2c145402cb023b00b2c087402cb010100b2c196402cb08a500b2c228c02cb07e700b2c193c02cb0a2d00b2c299c02cb04d700b2c070c02cb085300b2c26ac02cb098f00b2c260c02cb022f00b2c142c02cb066f00b2c244c02cb01e900b2c02cc02cb091500b2c04cc02cb0a8b00b2c059402df001300b7c003c02fd016982dd805a612ee016980e18175202cf072700b3c1ad402cf075700b3c145402cf023b00b3c087402cf08a700b3c196402cf0a2d00b3c299c02cf08a300b3c058402cf016300b3c228402cf020300b3c055c02cf014900b3c227402cf015d00b3c16ec1161) (ReplayFast.packedGroup 3 0x1f81888007e0126001f80b28007e0656001f84128007e0a3e001f82348007e05be001f82ed8007e0bbe001f82668007e03e2001f84918007e03de001f80e58007e0b8a001f812e8007e0b06001f80318007e02b2001f800f805be0ba6016f8269805be001e016f83d18165202cb06dd00b2c22a402cb070900b2c13c402cb08a500b2c1be402cb08a700b2c0cbc02cb034b00b2c0d3402cb02f700b2c165402cb04d100b2c016402cb000f00b2c252402cb002500b2c171402cb04cd04a24025609e60095845280256001a0095816a802560d9a00958454802560e1200958363802560df20095836e802560dea0095828e8025609e20095810e8025601ea00958453802560cb2009582768025614ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f80068007e145e001f816a8007e0d9a001f83848007e0d8e001f837a8007e0a3a001f80fc8007e01ea001f84518007e0c9e001f85338007e0d92001f83658007e09ea) (ReplayFast.packedGroup 0 0x1f84528007e0df2001f836e8007e1152001f804a8007e148a001f82928007e09da))))
def a19 : List (Nat × Nat) := [(6,0xe205041cc0e405682a4126041), (15,0xe205041d80e405882b415209303f01b408202f), (19,0x17c07e02000fe07d03a01b007803b), (30,0x2820fe05d82dc15c08003f81b807c03b01b80c005e00e), (39,0x7102820fc07802b812607f03a01b00d0041), (71,0x31a02b812602e), (73,0x1c40a0839015209304801f0082010), (74,0x38814107e039015a0a904981f808202f), (149,0x1c40a083f81780ae055024c0fc07b02080c005e011), (178,0x388110076039c17e0ad054824c12007e02080c005e011), (179,0x1c0c38814107f03c01cc0e4057024c0fa041), (180,0xbf03c015c09304001fc0e603e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a5000dc228c0037003d000dc070c003705d9000dc163c00370027000dc016400370517000dc0094003704d1017b4004e0e4e001385338004e145a0013811d8004e000a001384528004e09da001380068004e145e0013800f8004e09e6001380b48004e11620013837c8004e05aa0013802f8004e0a22001383668004e1152001383848004e0d8e0013836e8004e0dea0013828e8004e03f20013807a8004e114e0013832c8004e1146001383f38004e0c9e001384d68004e0e4a001383918004e0e3e0013835a8004e103a001382928004e0026001b84618006e0b46001b82eb8006e142e001b80f08006e01e2001b84918006e03de001b843c8006e0a26001b82e18006e10fe001b83ee8006e05be001b812d8006e04ba001b84418006e09ea001b82668006e0126001b82c08006e1116001b80318006e02b2001b83048006e0b9e001b84cb8006e00360083801e8020e004a008380e28020e09a2008385158020e1486008383448020e14a20586800dc22a4003708a5000dc1b24003706cb000dc134c0037000f000dc163c0037034b03d14004e0d9a001384548004e0e12001383638004e114a0013837c8004e0dba0013837a8004e103a001382928004e14ce001385168004e0476001380028004e09da001380068004e145e0013800f8004e09e6001380b48004e05aa0013802f8004e0a220013828e8004e03f2001380ec8004e0202001384538004e0cb2001384518004e0fce001383278004e09ae001380e18004e014e001384c18004e007a001382698004e009e0013800d8004e045e001385788004e0416001382858004e0106001381888004e01260013800980546001e015180a2805460b220151807880546033a015180f78054610b60151848980546122a015180a9805fa028b08a900a2c2294028b06c900a2c1b2c028b034b01564020e114a008382768020e145e0083816a8020e0dba0083837c8020e14ce008381708020e02de008382898020e0a2e01d4800dc228c003708a5000dc229c003708a9000dc299c00370a2d000dc1be40037000d000dc0b540037005f000dc007c003700a7000dc13cc00370005000dc070c0037003d000dc134c003706cd000dc1c24003706c7000dc1b74003706f5000dc20740037074f000dc13c40037023b000dc040400370725000dc1b24003706b1000dc147c003700b3000dc07840037032b000dc025c0037032f000dc0d2c003700bb000dc16440037022b000dc003c0037001b0041c142c010701770041c04ec010705cd0041c1744010703110041c25ec010703b30041c2504010707db01d34013e0476004f80808013e0412004f80418013e045e004f805981e9a003f0005000fc2294003f06f9000fc0034003f02d5000fc017c003f04ed000fc28bc003f0511000fc1b34003f08a9000fc1c24003f06c7000fc1b74003f06f5000fc1474003f023b000fc0874003f08a7000fc1964003f0a2d000fc299c003f08a3000fc1c9c003f0725000fc1c8c003f071f000fc007c009f05b90027c16ec009f008f0027c22c4009f08850027c2234009f08930027c28dc009f004f00a2c0254028b0a4500a2c16f4028b01e100a2c0674028b096d00a2c25e4028b02090117402560e3e00958392802560e460095804780256110a009584468025611260095851b802560e4e009582dd8025611620095853380256114e009582df80256004e009584ad802560362098c8027c1c7c009f07250027c1c8c009f008f0027c2214009f088d0027c224c009f0a370027c1c9c009f05bb0027c22c4009f05b90027c0874009f01f90027c229c009f06590027c228c009f064f0027c299c009f08a90027c03c4009f05bd0027c2914009f05bf0027c013c012b095b004ac06c41319001f84528007e05aa001f84548007e0692001f80a08007e05c6001f81838007e0ebe03028002c2294000b06f90002c0034000b02d50002c017c000b06cd0002c22a4000b07090002c1b1c000b06dd0002c1bd4000b0005000fc007c012b05c1004ac0c1c0fb9005f84548017e114a005f83668017e0d92005f81a68017e08d2032a800fc2294003f06f9000fc22a4003f075b000fc2094003f0141000fc0d340b81000584528001609da0005800680016145e0005816a800160d9a00058454800160e1200058363800160df20005836e800160dea000580ec8001614ce0005804a80016003e0005828b8001608760005824980016000a005f81708017e0a26005f820b8017e0eb6005f85208017e0bb6005f82e48017e0b8a005f80538017e028a07948002c0254000b06cd0002c22a4000b07090002c1b1c000b08a50002c1be4000b06dd0002c1bd4000b001f0002c1254000b04910002c10ec000b05250002c13b4000b000d0002c28bc000b00f50002c1b2c000b02f10002c0c44000b02f30002c0cec000b00930002c2824000b034b0002c0d34000b05890002c1654000b05db0002c1724000b005f0002c003c000b0005042c4007e114a001f837c8007e0dba001f84548007e012a001f85228007e0a4a001f82768007e001a001f85178007e05aa001f82888007e0e9e001f83668007e0e12001f83638007e0dea001f828e8007e03f2001f80828007e01ea001f84538007e0cb2001f84518007e0c9e001f85168007e14ce001f83938007e0e4a001f83918007e0d92001f838f8007e0d6a001f80b78007e09ea001f81888007e003e015180498054602ca0151819580546104a0151828f8054608d20151816f805460bba015182d3805461142015182ed805460bbe0151850b805461166015184918054603de015184318054610f201518307805460b8a0151846c8054610fe0151812e805461106015182c1805461116015180a88055602aa01718304805c6119a017184cb805c611c201718025805c6145601718469805c6041a01718041805c6121e0171833c820da02df08a500b7c0b5402df06dd00b7c22a402df070900b7c13c402df06f900b7c13b402df08a700b7c0bec02df02e100b7c0cbc1049) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf85228003e08c6000f820a8003e0656000f83ee8003e05be000f81978003e0696000f827a8003e0622000f82668003e004a000f80078006e0a6e001b82a58006e0aa2001b80e18006e0406001b80138006e12b6001b80d88006e036a001b84308006e042a001b84e78006e0a2e001b82a28006e02f2001b817b8006e122a001b81318006e02da05328007c003c00350025853380096114e00258392800960e460025838f800960d6a002582c7800960b160025850a800960b260025843d80096004e002584ad8009603620025844080096131a0025844280096146e0025844982232003704f3000dc22a400370709000dc13c40037021d000dc03d4003708a7000dc196400370a2d000dc299c0037) (ReplayFast.packedGroup 2 0x5811d80016043a00058453800160cb20005851680016114a0005837c8001609da0005853380016115200058451800160e4e00058366800160d92000583638001609ae00058278800160e120005836e800160dea0005828e80016001a000582888001605aa000585178001600be000580028003e003e000f82798003e02d2000f84588003e0026))))
def a20 : List (Nat × Nat) := [(2,0x7102820e405682a4126041), (18,0x3ab07102f80fc078027812607f03a019807801e), (39,0xa083f816e08003f81b80d603e01d80dc06002f), (47,0x3880ff07382e014c093), (74,0x7102f80fc057024c0fe074038819807802e), (162,0x3880de04f824c11c01e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb000ec1ea4003b0089000ec171c003b061f000ec018c003b05cf000ec0184003b003d000ec1e9c003b04d3000ec18a4003b00b3000ec01b4003b0af1000ec2444003b0177000ec05d400390061851680186000a00618009801860b5e0061807f80186114e0061832c8018600f2006183d480186011200618005801860b8e00618451801860c9e006184d68018612020061830f8018600c6006182e7801860e3e00618392801860e460061835a801860b460061850b8018610f20061843f80186110600618445801860c12006184cb801860a2e006183938018614ce0061811d8018609e6006180b4801861162006184618018603260061808280186114a006183f3801860df2006180e380186038a00618515801860376006182ec8018601060061824c801860a12006181f5801860b0e006185288018600c200a1852d802860b0200a183fe80286106e00a1828280286044e01868041c2294010706f90041c22a4010708a70041c1c9c010706cd0041c1b24010706b50041c121c010703330041c266c010707570041c118c06550063838f8018e0e4a006383918018e0d6a006382d18018e142e0063843c8018e10fe006384418018e1116006383048018e132e0063828b8018e0e4e006385338018e0476006382798018e02d2006384588018e1186006384548018e00c6008380e38020e038a008385158020e0376008382ec8020e0972008381f281e6a00c705170031c229c00c700790031c168c00c70a670031c08ec00c704f30031c05a400c705270031c040400c708a90031c229400c708a30031c135c00c7003d0031c013c00c707a70031c18a400c700b30031c26d400c7022f0031c06ec00c705230031c176400c704b903d740166114e0059832c8016611460059832780166135a005980078016609d200598480801660de2005983748016614ce00598516801660476005982798016602d20059829380166000a00598009801660a42005980ec8016602020059807d80166114a0059837c801661152005983938016609ae0059835a8016603860059801e80166009e0059826980166006e0059829280166027600598031801660eae005982438016600b20083804180286097200a1851e8028612aa00a1823e802860b5200a182898264a010708a90041c1c9c010706b50041c1d5c010704870041c1494010701c30041c004c010708a70041c1964010708a50041c228c010707e70041c193c01070a2d0041c26b4010700830050c10ac014304990050c0fac014300330050c16140143034b0050c1f8401430a510050c0af40af90059808080166145a005984ed80162010706b50041c070c010709830041c285c010707270041c299c0107015d0041c13cc010708a90041c229c010708a30041c1c94010707230041c1c7c010708f30041c16b4010705a90041c2204010701470041c2214010701d10041c2234010701b30041c224c01070a370041c2374010701570041c01bc010700bb004b4018e1146006384528018e114e006384548018e14ce006385168018e0a4e006382798018e03860063801e8018e0a420063811d8018e03260063807d8018e0df2006383668018e0d920063826b8018e0a220063816a8018e08c60063820a8018e06560063823e8018e08f2006381a58018e0972006382828018e00b2006382c68018e0b5a006380198018e02ee0063802d8018e1002006382848061a00b30a2d002cc040400b30983002cc03fc00b308a7002cc196400b308a3002cc01e400b307d7002cc1e9c00b307a9002cc01b400b30629002cc187c129900338293800ce145a00338533800ce114e00338452800ce1146003382c6800ce0b5a003382c2800ce02ee00338030800ce00660059811480166016a07be801bc149c006f0521001bc0014006f08a5001bc228c006f07e7001bc1be4006f0a67001bc0164006f0463001bc1054006f047d001bc11e4006f03d502644003e000a000f80098003e09e6000f84528003e1146000f83f38003e0df2000f84548003e0d9a000f83638003e148a000f8007800de0dea00378385800de00360037802c800de05aa0037820a8267200370a67000dc28b40037023b000dc13cc00370169000dc004c0037021d000dc041400370101000dc03fc003708a7000dc1964003708a3000dc135c003705af000dc1764003705a3000dc152c00370587000dc01e400370203000dc009c0037091d000dc27b400370951000dc085400370a05000dc06b40037058f000dc27bc003709b5000dc05ac003709b9000dc173c003707f902e54003e114a000f837c8003e1152000f85228003e0e4e000f85338003e145a000f811d8003e09e6000f80b48003e1162000f80028003e0026000f810e8003e020a000f80808003e01fe000f84538003e0cb2000f84518003e0fce000f83928003e0e46000f826b8003e0e3e000f835a8003e0dda000f80078006e0eae001b828a8006e00b2001b82d78006e1186001b82ec8006e0b46001b82a58006e00360037803c800de02c200378101800de142e003782c7800de106e0037851b800de042a00378502800de10f200378284800de10fe00378400800de1106003782c3800de11160037801b8018e02d6006384a88018e0c12006382e78018e136a006383fc8018e137208de802cc1c9c00b306b5002cc1d5c00b30515002cc299c00b30a2d002cc08ec00b304f3002cc05a400b30527002cc004c00b30101002cc1c9400b30723002cc1c7c00b301c3002cc260c00b30a17002cc21e400b3087f002cc220c00b3088b002cc182400b30997002cc007c00b308f3002cc16cc00b30881002cc059c00b30885002cc28dc00b3089304464007e0202001f807f8007e114e001f84fc8007e13b6001f84b88007e113e001f8459828aa003708a7000dc196400370a2d000dc299c003705af000dc17640037054b000dc247400370203000dc161c00370215000dc14241001001380538004e014205ae8007c1be4001f02d50007c1054001f07dd0007c13d41339) (ReplayFast.packedGroup 3 0xa2d002cc08ec00b304f3002cc05a400b308b1002cc004c00b300ff002cc229c00b30659002cc229400b308a3002cc1c9400b30723002cc1c7c00b306b5002cc16bc00b308c3002cc168c00b30079002cc285c00b30089002cc21e400b3068b002cc21fc00b30883002cc222c00b30609002cc265c003b001d002cc071c00b301c50515400760a4e001d808080076009e001d83d38007600de0a2a8007c149c001f00050007c004c001f04f30007c0404001f00ff0007c229c001f06590007c2294001f08a30007c1f9c001f064f0007c28b4001f0a670007c26b4001f08a90007c135c001f000f000ec1ba4003b06f1000ec13a4003b0901000ec0164003b05af000ec168c003b054b000ec01e4003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x618391801860d6200618356801860d520061838f801860f4e006180378018600da006184c680186146e0061844980186111a006184428018611020061843d8018611e600618475801860fae00618005801860f5200618439801860a2e00618465801860c520061845d801860932006184a88018607d60a18802cc192c00b30727002cc299c00b3) (ReplayFast.packedGroup 1 0x1860d6a006185168018613060061850b8018610f20061843f8018611060061844580186115200618386801860a4a00618453801860cb200618451801860e4a))))
def a21 : List (Nat × Nat) := [(7,0xe205041f20f007202a412607f03a010405e010), (9,0x1e00ac049810406202f), (13,0x1c40a083f01e00ac04e024c0fe074038010405e010), (14,0x740376850416e08003f819007c03b01b80c005e02a), (15,0x6ed0e205041f80f203f81c80e206a01f00c005e02d), (25,0xe205f823c0e0056027813809303f81b808202c), (27,0x1c40a083f01f20f4078039015209303f81c408202f), (44,0x38814107802b012607f03a81c008202f), (48,0x1d5838812e09603f41f40f4056024c0e206e035019008203001780a804800f), (65,0x7101fa0fb07c8390152093)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6f90031c22a400c708a30031c1c9400c707230031c1b3400c706c90031c1ac400c706ad0031c1b1c00c706a90031c1c7c00c706b50031c230c00c705db0031c168c00c7054b0031c183c00c7034d0031c117c00c708d90031c0cac00c70a370031c13ac00c708930031c025c00c700990031c26e400c7088d0031c146400c705cb0031c221400c704a10031c220400c7050b0031c0fdc00c7087b0031c163c00c708eb0031c005c00c700150031c21a400c708730031c160400c708bb0031c1e0400c709510031c0b1c0b0d00618453801860c76006184b8801860112006182ed8018603760061807e8176200b70005002dc004c00b704f3002dc087400b70103002dc040400b700fb002dc229c00b70659002dc228c00b7064f002dc28b400b708a5002dc1be400b70a67002dc22a400b70727002dc2a9400b70725002dc1c8c00b706cd002dc1b2400b7071f002dc1ad400b705b1002dc16d400b70597002dc16bc00b708b1002dc0d3400b700fd002dc117c00b70a17002dc227400b705b3002dc0cac00b708f3002dc13ac00b702d5002dc266c00b70881002dc025c00b709b9002dc123400b70885002dc146400b701c1002dc16ac00b7088d002dc128400b70893002dc0fcc00b703f7002dc28dc00b705ad002dc163400b7096f002dc052400b7005b0030c06c400c302050030c02f400c309f10030c235400c3097d04714010e001e004380028010e0026004382798010e043a004380818010e01f60043807c8010e114e0043832c8010e114a004384518010e0fce004383278010e145a0043837c8010e14ce004384548010e0e4e004385528010e0e4a004383918010e0d9a004383648010e0e3e004383658010e0d6a004382778010e0c6a0043805d8010e01720043803c8010e142e004384798010e0b620043829c8010e0b6a004382d78010e1102004384588010e069a0043807e8010e08be004384428010e0b66004381958010e111a004384bf8010e09d6004384cd8010e1126004382468010e146a0043851b8010e0676004384b78010e0dda004383858010e1516004382c28010e09a6004384f48010e006e004384f38010e11aa004384718010e12fa00438021801860b1a0061810a801860f46006180b5816b2008705210021c0764008700f90021c1c9c00870aa50021c1c940087064d0021c010c00c3020f0030c05ac00c301d50030c23a400c305130030c12cc08f900378364800de0d8e00378272800de0f020a6c8007c0014001f00130007c13cc001f023b0007c0764001f01010007c03fc001f0a2d0007c299c001f08a90007c229c001f08a50007c228c001f07270007c1c94001f07230007c1c7c001f06b50007c149c001f01690007c22c4001f000f001bc192c006f051d001bc0164006f01c3001bc00dc00c309850030c260c00c3003d0030c013c00c300830030c285c00c300610031c02ec00c700790031c263c00c708f30031c263400c708810031c28dc00c708850031c224c1119) (ReplayFast.packedGroup 2 0x56002e0015800a801b6036e006d84ac829aa00c707270031c229c00c706590031c010c00c701050031c28b400c708370031c1a8400c708b10031c148c00c700ff0031c001400c700130031c003c00c7005b0031c018400c704f30031c040400c700fb0031c229400c7))
def a22 : List (Nat × Nat) := [(7,0x7102820f9078039015209303f810405e010), (10,0x31a173c1800ae05601f40e4071035019808203b01c00bc05a022010007c02400f), (27,0x5602a41380930488104058021), (33,0x7102820f9078039015209302080bc056010), (45,0xe205041f20f007202a412607e02080bc05802a), (48,0x38812c07c83c01580a904981f80ca03c01800bc05a02a), (49,0x1c40a083e41e00e4054824c0e00410178080034010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1441 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1441 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 24, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1441 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<152) : outRef i%2≠0 → outRef i/2<1441 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<152 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<152 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<152 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<152 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<152 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<152 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<152 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<152 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<152 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<152 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<152 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<152 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<152 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<152 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<152 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<152 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<152 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<152 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<152 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<152 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<152 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<152 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 33, newAt (1408+i.val)<152 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1441) : newAt i<152 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6986 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6986 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 24, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6986 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<152) : outRef i%2=0 → outRef i/2<6986 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H1_R2.H1 := by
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
