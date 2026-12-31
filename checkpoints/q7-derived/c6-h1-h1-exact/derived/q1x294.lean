import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x814c806ff9be76f281a606a41a42e08b7b04a0b78115c75c10dc43623544471cec431276444e1d1074310cc4426ff5be66f941fe07e47c26f1c75d066819906745b00660607047c60309682db042c1e7079825c02841df07681d9064c1a0063818d026c09a025c096040c10203fc0fe else 0x11d8475465047911e11fb462c47a4919bed7185c597139c4370b5c11700dbec6f3ca192894f0637ccf0570b1c107009beb1f50c911f385de1874b89185846130fc46034e046430cc45d30c846837a846730d845e30d4d2a118cd2930adc4070a9be92e01c296ffdbe82d04c89081cc84) else (if page < 3 then 0x3c89c6f714dc317021bf06f512854de5cbb4e7ce133854e1649813704e2cd55353cd534e24c583150c533158c554db5c6e7149c306fbdbd329a527d4b489f94940a034948a04494d2c24b9dc8123b48ec48048ee4ab11fd23c92e547fc7741df477346687791de12a91dec77a4a0847c else (if page < 4 then 0x578d63d593563e58e963958295fe57c55ec57a9562552d0d34d0534243590da4d0d3464f253474f29cc67315cc372e5c7271a1c607159c4b70d1c19702dbf36f5d3087311cb871c5c677155c4a70cdc187029bf26f58fe63fb8ff07305cb771c1c667179c547125c326fc5bd53c70f21 else 0x6c1db6b6de1b6a65d197c6ba5b6d64c993164e1abe61c1b165b6daab48d50ba43250bf623586366318005e3cf273cb8f265b556c264996c05b319665b2d91b64696d066296cf647d6bd64799625b299616461659649d6a061656a660a569f59116475e795f657e180f60298065e915e4))) else (if page < 7 then (if page < 6 then 0xdfc415104840d10244010fdc3ee0f943db0f2c3ad0e7838d0da03530cf03243c29445509940f50293ee4fa53d04e9139b4e0930e4bed2ed4ad928b4544e653864c592c28a6e23d87da188c5c411fc3100a181b669a9a6d69ada6e69c1b816dedb426d19b7c6861b6f6dc1b8a675d9b8 else 0x3430d0633e8cef3368ccf3290c1a3060c153048c0d3010bf92fc4be92f68bb12e789ba26d89b1269c99d264097b25ac93e24b491c22a08a52284897223886320d4824203c7ee1c7871b1c587121c2c7031bd86ed1b906d21a906951a1465b157c55d15685551540530144050313d44c3) else (if page < 8 then 0x16f4b422cf80be2cf05b302c05b113144b212c41ff07b41e107601120435d0b50493fa4fcc0014f653b94ed93b14eb13314ca93264c8531b489d21347a91d8460918045f517445b5164428509c4259090422907e41bd0664174dd6374cdce3724dc236dcda7366cd923610d183454d10 else (if page < 9 then 0x6cdd7855bc5b206c55b114425a0760d196968199ce5da978668dd8bb62d98b162c177a5c715a753dd4a54ac93624ac53614f9d3d54f50b8a4d791284d6d3591f607d74b906204ab51251700557152d2eb15292c74b045494aad2a73f408e334f8fce3c0876a3114f00170cb4916e5025 else 0x73f9cfb73e9cf773d9cf373c9cf173c1cef73b9cec73adce4738dcdf7379cc9731c18150e84663c2d0303fc878837f014553347a63991aec52e05cd175976b3798e2e29010b442e16e808b0b5a40e0a3128f903638c509363397935e258c562f98bd6c6db1a6e2d8ca63258c8631db39)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4e78f6a3da50ce43350cc3f10fc223e09ca272460116b93ea4c492de4cfd33e4d012b94a4929147351cc490123f490464322c08af1c9c7264d9d3664dad3554d512e34a8d1f647d51f4002002d0c493c74e191894621187500d3d24f4da043f159cc3bd14367449d08741dd047409cff else 0x57c28c1728c2574310be29bc488158c24a0364cdd2d50b4f08e8b1c08ec23e66a475622f09d2574d6b56c7177229c84962a14a8029f859c16745931660591400d00239a4e683198c7d31f12d04b3cb132c5937735a8d693bccef13780ddf3778ba22e84d253490d233090c233088a4a) else (if page < 13 then 0xb00a0b1170a0a30a9d0e44d81e530a124b284076f0ab562b51545715aec42f3180fc9042442457385c863b02483c48fc811c474917247583f047800a955d41df0c374fd4d270ab1a4639e09e14ff53116c342bd38a8f13316c0d738d879f27c01541e6cc5e10a903a34a0d2c1d78160 else (if page < 14 then 0x528b232c9199637d0b0d07c8c344858b213774de13f5916e37c8de231101f104642023f5c03416e80461f3cd3d34ccb2210d40ac1d4475205880482320fcc0b24b1d3bf93654a390d111892a2013808101bce1d0b4124d27d52954a5c1e43d182b4233928d40dc7f10a2ca0949310c5 else 0x67a19ea4bb81744b3562263b5aff093553154d188167a5447589562754998cf6aa1917644544665695d66351959699d24a043c17759f0a3405a41480a7d33d52d01633c445803f490b71d850a942cc42b3194fe1432c73308d4b1a3c7cb2537e42e0317011b17a074c1d5474b3190f1d))) else (if page < 17 then (if page < 16 then 0x353822f4311035054417e3378d9e0f34f4240ed039404900d21c51da0afca3f2904a3d2c44b1f091417005b02493d00f4540cd03438c0e3738c8e330ae42c5052413b0870152159c150050550e68919e55da15c86bf815659b5a5469559816619b5168b167354a1674643167603b19ec else 0x3074e1a05c4fec42a80ad2c380ab31bc5fe17c05f728e4fdc40bd92e63a41135e0d6aa668587a3f9cd31543cfe95ae969d5b150a842b5a1358c0a2b43090c30931a6357497fc6ccd57151c00d01d5ca2110e415d1730a2f054c4260570a301cb8fd11594f4338b0573045811c080dad8) else (if page < 18 then 0x634ce57468d37e26810e568998cc3bec9414c8845f7469d147455cf47441d0a7419d0173f5cf973d4562632dcf873f1d007415d09743dd1374658b3230178b22d178c00e8233063c19038e0e213810ef50b10c27585d1022d545c74b10c2d2c645d734fc73834b81762d48b53056c236 else (if page < 19 then 0x108074706e16a830c04805eece42435c74e388098b40a4764310476319752c0083476263181673bf544d0610f1030e0b5b549414e5acc43a5aa50b54f7d8cd121474d28cc8375da541f275583562e162842807424a3ce0216818b54ae185b0689a0b161cefc5ff88cd23310e13cd98b7 else 0x1d21287c42259bc16b62d076707dd8b9108ce27)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x20a0224042802b004a07d40e2806b000e00140f1806f00a60324036801300e60c1c07a80c70116009c09e81a10516091408c889b005e09ec176836106ca109c0ff8289050a047c04780b3001202b44c48215007607c400d808301fa1f2c0da899303da0044006800b008a00640ca831306220c3c066801d else 0x31609c40078029036602c408081cb01f602dc0768017015e02a41b583eb069a02d430c81630156028c03280f7032e0844109814f03c200cc0a4811d083208240f480ef047a050c0e6841d00be019c1078071024605040fc813104fa025415d821f025205141f380d3051e079c0b78001002a09a411f801f) else (if page < 3 then 0x6a026c1ff813b017204840d4811b000600dc4ca80e907ca0a4401e8125040e0c840a3808701b20c340f7805b03ee04ac194805d0492042c0d28055017a04b417882b505860244184828d084209fc1498273069204fc0bb830102ce05a401f804301e6060402b8109031a05ec0ba818504ce06dc03a8103 else 0x91c08b81bb))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x30c0c3030c0c3030c08100bc05400d003100e00c30158069030c0c3015c0a402a00c302240a000cc0c3030c0c3030c0c3030c00702300c302340b1004c0c302d80bf01880c3008c0c300f007c00a803b030c0c30100000004400601d004300c000a01f4009002001700dc03602dc044 else 0x30c00f01dc0c301a002d022c0c30170075030c0b4030c0c3030c0c3030c0c3030c0ab030c0c301200c3030c001030c03200b00c3030c0c3030c09f030c0bb01d806e006007a01cc01601ac072030c0c301a80c3030c0c302f80c3030c04e030c09a00640c300ac03e02b003d00400c3) else (if page < 3 then 0x30c0c302180c30244085030c0c301140c3030c08e023c0c301b00c3030c0c3030c0c3030c0c3030c0c301900c3030c06102b404a0168052024802902f00c3030c0c3030c050030c09e029804b030c0b0014c0ba006806002e002503040c3030c0c3030c0c30288088030c03f0200079 else (if page < 4 then 0x740c3030c051029c03a030c01202a400b030c05d01180c300d4063030c0c3030c0c3030c0c3030c0c3030c05901e00c3030c039030c0c3030c0c303000c3020800d01ec0c3030c0c3030c0b9030c0a1030c028030c0c3030c0c3019c005030c0c3030c08701fc0c3030c084030c08a else 0x25804f00880c3030c0c3025007e030c0c3030c042020c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0a30308026030c0c3010405b030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c301300c3030c0c3030c014019406601540c3030c05e02bc0c3030c0c3))) else (if page < 7 then (if page < 6 then 0x30c0c3030c0c3030c0c3030c09d030c021030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3026c0c3030c0c301340c3030c09c030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c302540b2011c098009c01c030c01b030c0c3 else 0x30c0c3030c0c3030c0c3030c0c3030c0c301c40c3030c01f030c020030c0c3030c0c3030c0c3030c0c3030c06f030c093030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0a5030c0c3030c0ae030c0c3030c0c3030c0c3001000300080aa030c09900b80c3030c090) else (if page < 8 then 0x2f40c3030c0c3030c0c3030c0c3030c0c301c00c301240b3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3 else (if page < 9 then 0x30c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c300780c3030c097030c058030c05f030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3 else 0x30c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x30c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3 else 0x30c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3) else (if page < 13 then 0x30c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c06d030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3 else (if page < 14 then 0x30c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3 else 0x30c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3))) else (if page < 17 then (if page < 16 then 0x30c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c300380c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3 else 0x30c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3) else (if page < 18 then 0x30c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c300900c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3 else (if page < 19 then 0x30c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3 else 0x30c0b500300c3030c0c3030c015030c0c3030c0c3)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0xec05a02b005f602f01680ae5211d94846652111d20290128027480a404e009a404e025004e701b80bc04f9c06e029013ee029013801f701780a404f84082021008e1020808403384042019008c101080640238408202100ee101080740238404201d00cc201d00c80470810404201fc202100f80470808403e0198202100f8066100f80640230807c03a0118f84763e1198e8466d80ec03600bec03a01b005f601f00e806e32111c20590108066c806402a00984032015004d900c805c0136403201700ae402e015004d701b806402fb806402e007dc03e01900bd1008803c01b7807c02200fbc02200f003de011007802fe011007802ed00e804401b6804401a005b403a00d005da011006802fa011006802f1014804401324052019004c900c804401348064022009920190048016900c802400b48044012005c804401200592019004801e900c802400f48044012007c8044012007,0xab40a870a5a0a440a2e0a1809ea09bc098f09610933090608d908ab087d084f082107f307c50797076a073c070e06e006b2068506580642062c061605e805bb058e0578054a051c04ef04c1049304670439040c03df03b103840357032a02fe02d102a40277024a021e01f101c301950168013a010d00e000b400860059002c0000) else (0x388144092011c20510248047881840a2049e205102680470814409a011e206102881370814409a049c20510278047881840a204fa484668213ba084de8212fa084b682129a0847e8211da0846682111a0030008203e01e00e0060020a0030010004101f00f0070020fe03f01d80dff01d80dc05f0407e03b01bcec2533b08fcec23b3b08cdd81ec07601bbb03d80ec0577603b015806e6c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02fc4062029008f102080c405304062029008f102080c405b0406202d008f101880b4053880b40520118203101680a7880c405e011e204101880be080c405e011e203101780a7101780a40230406202f014f101880bc05b880bc05a0118203101780b7101780b40532f096cbc2532f08cef01880bc04f2d094cb423b2d08ced01880b404bac07602f015f602f015802f580ec05a02b,0xa420a1409e609b8098a095c092e090008d208a4088e08780862084c08360820080a07f407de07c80764070006d206a506770661064b0635061f05f005c10592052e04ff04d004a104730445041703e903bb038d03600332030402d602a8027a024d021f01f101c4019601690153013d012700f900e300cd00b70089005b002e0000)) else (if page < 3 then (0x3f81e40ee037b88506e212fb884a6e211db88466e2111e206f0348147881bc0da069b785a6040fe071037ff037819c05ffc0de06b017ff03881bc05ffc0e206f027ff03881bc0cffc0e206f035fd03881b405bc40da065016f103681ac05bf40e206d035f903881a4053e40d2065014f10348194053e40d2067014f1034819c053e40e2069033d8428361097d842536108cd84223840be059010e102f81640a3840be05d02cff02f813c03ffc0be057027ff02f816c03ffc0be05b027ff030817c03ffc0c205f027ff030817c0affc0c205f02dd7428ff40ba04d00ee102e813403bf40c205d026e102e815403bf40c205d02ae102e815409b840ba05b00efd03081740b7840ba05b026f902c8124033e40c205900ce102c8124033e40c2059024f902c8154033840b205500cf903081640abe40b205700ce102c815c033020710308147881840a2011,0xa4a0a1c0a0609f009da09c409ae0998096a093c092608f708c9089b086d083f081107e307b507870759072b06fd06cf06a1067306450617060105eb05d505bf05a9057b054d051f04f104c3049504670439040b03dd03af0399036b033d030f02e102b302850257022901fb01cd019f01710143011500e700b9008b005d002e0000) else (if page < 4 then (0x58824411e08db1057824411f9e0af04f823f3c15e091047e7827c12208faf04f824411fda0cd05682373415a09d046e682b412208dcd04e824411b5a09d0488237a41920a9044e482a4122089810388184083020790388186040fa071030c081fc0c20418103f81c40830207f0388186040fe079030c081fc0f20718103f81f40c30207f03e81c6fe17dbf85e6fe171bf8586fe141bf84eefe137bf84befe12dbf84a6fe11fbf8476fe119bf8447f81ec0de05fbe85e6fa161be8506fa13bbe84befa12dbe84a6fa11fbe8476fa119be8447f81ec0b603bfe07b03580eff81f40f603bbc85c6f2161bc8506f213bbc84def212fbc84b6f2129bc8466f2111fe07702b80dff81dc0ce037,0x84f082007f107c2079307640735070606d706a80679064a061b05ec05bd058e055f0530050104d204a3047404450416040003ea03d403be03a80392037c03660350033a0324030e02f802e202b4029e02880272025c02460230021a020401ee01d801c20194016601380122010c00f600e000ca00b4009e00880072005c002e0000) else (0xf107683a41a30107883b41d30107883bc1dbe20ef07683a7f41da0cd056fe83c41da0adfd07883b419b0107c83c41d3f20e906482a7c41d20c9054fc83c41d20a9f907883a4193be0db067827ff41c20dd06af88344192091e10688334193dc0de068033c18c08e0276082f81780b805802800810006082f81780b80580102000c105f02f01700a00204041820b1050df82ec16e09fbf05d82dc15ff40be05e02ec1640aa04d7b02f81700b7059029812dee0b704b80dfdc17e0b701bdf82dc12e037f106082c4123e20b10548247c41820b1054e082c4152091f105882b4123e20c105882b7041620ad048f882c415a0a9c105882b4153e20b10578247c41820b1057e082c415e091f105882bc153620af0548247041620af054f882c415e0adb105782b4123820b105782b6c415e0ad054f782c415e08ff107482c4153820a104e8247841820a104fe0828413e091c1050827c13b4209f04e82468413e097047d0827c13608fa104f826c12f4209d04a82368413a09b046ed82ec13e09bdb05d82741377609f04e826f5c16e09f04be8824411e08d,0xcb00c810c510c210bf20bc30b940b650b350b060ad70aa80a790a4a0a1b09ec09bd0967091108ba08630833080407d5077f072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x2b015009001600a0021fc0a304801f8021f80a304801f0021f00a304801e0021460900398043c01460900380043801460900300043381460900270043301460900260043201460900240043001460900200042b81460900170042b01460900160042a014609001400428c13c09000f00428c13809000e00428c13009000c00428c1200130086782ec16e04f01d80de02081fd03efd81efe40f3ee077f503af881c7bc0dfda06de9034ef817f740bbb605bd502ae881471c08f62031af017d480a68c047420219d00ecd806e5c02f2a01591008c7803e3401b120098083e41c20c18083e41e20c18083f41c20c18083f41e20c18083f41f20c18083f41f20f18083f41ea0edfd07d83b41bb0107e83ec1bb0107e83ec1dbfa0fb06d82ee020f907a83a6020f907b83a6020f907b83d7e41ee0d705bf883b41d20b1,0x9d20989094d091108d508a6086a082e07f207b6077a073e070206c6068a064e061205d605a7055e05480533051e050904f404df04ca04b504a0048b04760461044c04370422040d03f803e303ce03b903a4038f037a03650350033b0326031102fc02cc029c026c023c020c01dc01ac017d014d011d00ee00be008e005e002f0000) else (0x56028c0e602cf0056028c0e002ce0056028c0c002cce056028c09c02cc8056028c09002cc0056028c08002cae056028c05c02cfe054028c0fc028fc054028c0f8028f8054028c0f0028a805181cc051e00a805181c0051c00a805181800519c0a80518138051980a80518130051900a80518120051800a805181000515c0a805180b8051580a805180b0051fc0a304f01f803df80a304f01f003df00a304f01e003de00a304f01c003dc00a304f018003d9c0a304f013803d900a304f012003d800a304f010003d5c0a304f00b803d580a304f00b003d500a304f00a003dfc0a304e01f8039f80a304e01f0039f00a304e01e0039e00a304e01c0039c00a304e0180039800a304e01000395c0a304e00b8039580a304e00b0039500a304e00a00394609e04e0078039fc0a304c01f8031f80a304c01f0031f00a304c01e0031460980398063c01460980380063801460980300063381460980270063301460980260063201460980240063001460980200062b81460980170062b01460980160062a014609801400628c13c09800f0063f814607e009fe028c0f8013f805181e0027e00a3038004f80146060009e0028c080013ae05180b8027580a3016004ea0146028009d18260030013,0xe570e280dec0db00d740d380cfc0cc00c840c480c0c0bdd0ba10b650b290aed0ab10a750a3909fd09c109850949090d08d108950859081d07e107a50769072d06f106b50679063d060105c50589054d051104d50499045d042e03f203b6037a033e030202c6028a024e021201d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 8 then (0x3d00ae50168097280a404b4809400b680a404b54032015c805400bd00c80576013b804ea0139601b005d600f005d600d005f80340173803c00f7007801f611abff81f80a303f01f3f81f00a303f01e3f01f00a303e01e3f814607e039fc028c0f0073fe078028c0fc070fc078028c0f8070f8078028c0f0070f005181cc0e1fc0e005181f80c1f80e005181f00c1f00e005181e00c1c00a30398183c01c00a30380183e019c0a303c013b8019c0a3030013be01980a303c0133801980a30300133f81900a303f0123f01900a303e0123e01900a303c0123c01900a30380123801900a30300123381900a30270123f81800a303f0103f01800a303e0103e01800a303c01030014607302078030014607002070030014606002067030014604e02066030014604c0206403001460480207f02b814607e0177e02b814607c0177c02b814607801757028c0e602ef0057028c0e002ee0057028c0c002ece057028c09c02ecc057028c09802ec8057028c09002ec0057028c08002efe056028c0fc02cfc056028c0f802cf8056028c0f002c,0xc7a0c670c460c250c050be50bc40ba50b860b740b620b500b2f0b0f0aef0ad10ab10a920a7a0a3e0a0209c609970968092c08f008b408850849080d07d107a20766072a06ee06b20676063a05fe05c20586054a050e04d20496045a042b03ef03b30377033b02ff02c30287024b021c01e001a40168012c00f000b40078003c0000) else (if page < 9 then (0x7d83741b7ba0d504af903681ac0d40496d835f6c1abae0d5e406a033018a0840227e82f41777a0bb04ede82ec15b820bd05de082e416fe80bc05c02c8148094f504afa82f6cc147560a3a7051d2828f5413a095a3049d1822e8c10f46085fa07502afd03a8197c81d40abe40ea065fa07903af7039f5039e7023809fa81b40cba40ca045ea069032ed0348196f816c037740b601bbe05d02dd902b805fa81740ab740aa045b205500af3009db009f302dd7009f302bdb02bd5009db02ad702afd01e80efd01d8077d01d80b6080f4077e4072037e406e019e406e0298203901bf500af5012ca015ea03d,0x74f072d070b06cf06ba06a5069006470625060305e105bf059d0554053f052a0515050004eb04d604b4049f048a04750460043f041e03fd03dc03bb03a70393037203510330030f02ee02cd02ac028b026a02490228020701f301df01cb01b701a3018f017b016701530132011200f200d100b000900070004f003b002700140000) else (0xcb8635c6c5fbc685f9bf45d3bf05d1ba05a9b50581b4c57f9d44c398449b98049993445f93045d8683f98643f7fe07a3fb0f3f2217ddf42d3b481100089d61000407e02000fa07a03a01c40dc05001e00b40237e04001fc0fa06e02f00ec06f7e04001fc0f407602780fa000f106082ec12203bbe04700fe07d03080ec04001d00d5f80fe07d03d01c40bc03e017c400e2061014808002200e0047303581900c70434e80f403e01e00ec05401ac105f02f0170081018ff03c01de0ea073033b3813c090047822810d6104001e40ec058010006402d1e02f016c07c03b010007c02de80c105d82dc148094b802000e2068027812406002fb801e40e206e03401840a0030b002000c205e02e014004100070830417c0bb05c027408100070830417c0bc05c027c081e40df06a033c13e0928003081700b005001e008003a0140064b80dc03e01800bc054026bf01fc0f407603881b80c203e8003f81e80ec06102f01600a003e0105800f207103081780b00500105f810007f03d01d80bc03eb802000e206c0340140061f00c0045021810807802074038b828f5814609e04c025f7817c0a004f826812df80f807a8350147aa0c505e02e0147be0d705f02e016e0a3fd07a8357e41ea0d5fd07c83d7cc147d60a3e7051f2828fec1be0db,0xee80ed00eb80ea00e880e700e580e400e280e100df80de00dc80db00d980d800d690d520d3b0d240d000cdb0c510bed0b960b4c0adb0a770a1309d70980093708ee08a5084107dd0794073006cc0675061105ad056404e70490042c03af034b02f4029d0247022201e6019d0161012500dc00ba009800760061004c003700220000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x9360ee03766031a830017404001d65e319830017404001d66031b8300081978c6a0c002065c3198300081980c6e0ba01d65c31982e8075750b520a204f008803d748b5209e00f5d02d3827803d7d025802d7d02500293a89820f603b71637583901c006403070436c83801b406002d71437583800c1c10db60e003070237683800c1bb0d820da06b01680adb70d620d606a01580a9b68d5e0d606a01580a9ac8d0e0ce0660138099ac0d0a0ce0660138099ac8d120ce0276b0343833809dab8d320ce0275aa2bf827013001c00c5aa2c082700396a0afe09c00e5aa2c082600316a0afe09800c74038a83a81cc06a03373e38983a81cc06a03372c38b83980cdc58dda0e403271437583900c9c10db60da02d6c234c83500a9ac8d120cc0266b03438330099ab8d0a0cc0265aa0490240114086042004802000a0030012c0024811408604200480140060025802aa82481200120087563a083c00e1d58e5a0ea03568a32f8320091a20cba0c802468632d8320091dac1f0078ed474107901cbab83c80e5c405d710075c405b71006ddac1fc07ee046dbd60689d5c687d1065fd0c65dcbc637,0xd2c0d070cbb0c6f0c3d0c0b0bd90ba70b750b290af70ac50aa10a7d0a4b09ff09b30981094f091d08d10885083907ed07a1076f073d070b06bf068d065b062905f705ab055f052d04fb04c9049704650433040103cf034202cf02830251021f01ed01bb018901640132010d00f700e100cb00b50090007800600048003000180000) else (0xe2047c15006801c00c005202000c8022b812006e02800f806e03001780a4040019008803a300f907b03a017009803c01d407002000c805afc173c1d00e705c02dc1600ad0146ec357f8830417c0bc05c0280081e00e406a03481980c8048014008bf81e40e407103701a00c805e02a014007c03b01800880251d04c01d007803801900c405202000c80580295006801e00e006002d01500a404c00ce406a03300a404a022009002800d6c03801b40d406402600b3e015008003c81d80ca03801800a404d5008003e81e80e206501e00e00600290135601e807c03b01800b405402000e8068019f00ac04001e40ec07103280f007003001680a80495809c03a80f006002d015008003a01a0064bc15803c01800b405402000e8068019f20f107703b01a00b0a083e016e09804001e40d005801c00dc0400199d01fc0fa03e01e00ec05e02d00f8076800c00400104078037010007ff419a0ad0518233341820ad0518247f81f00f7073035b7414609b04c0257d00f807803a81c80d40660320150045c80d406603201680ac054011004ada07203501980c8022a881c80d4066032008a8e07203501980c8022bc81d007803801900900297d03a00f007003201200525207401e00e006402400a5040e803c01c00c80480148e81d00780380190090029e80e9417c0bc01f00f3ce1d182f817803e01e74837905c02c8070032e886ee0b805900e0065bc0d341600aa01800ab781a782a8055bb0d3415402a8bc43506c01622e10cc1b0058d386460a60520098049a6029814802601245f07401a31c17e416c0ae01b00bb1b17dc16c0ae01b00bb1c17ec16c036c685f705b00db1c17ec15c02ec6c5f905700bb1a17dc15c02ebf85d105602a0058028bf45cf05602a0058028bf85d305600b2fd174415802cbf05cf05600b2fe174c150028bf45d105400a2fc173c150028c88140020,0x157414f6145213ba1347132f12d9126a11ad1115109810290fd20f550ecb0e410d9d0d130c950c4c0bb40b360ad20a960a5a0a1e09e2096508f608ac0862081807c1076a071306bc0665061a05cf0584053904ee04bd048c045a042803dd039f037a032e02e202b0027e024c021a01e8019c0150011e00ec00ba0088005600240000)) else (if page < 13 then (0x25c03e01b80c005e02a014803b8810007883401580a802080bc05a0290107102c20ae05400c005e02d01480478810007883b81a00c005602a008203c01780b4052020dc06c01e00ec06e03001780b4053c08d63c406281178811e01f008003e019007002e5c06e01f00dc06002f01500a7821ac41a806102f815009fc10d620fc07003500fa079030815009e04d01e00b4041c00c004001840bc05c028010407c03c00ccf02000fe07d03b013c07c03b010007c03a00eee05f02bc1540a604766027012008d04502123009802c015c07003701000640299e0be05b82bc1540a9048d4027007803701800b40520260100074034019008df025808003e81e80e204101e00b40557c07e02000fa074030816c07803b9700f806e03001780a801c0078c018409203800c8050023b80bc050027413408cbf04781fc0bb04f01fc0e206e03080f807601f00c805b3c17c0b005782a814de00ac04001c40dc06c02800f006002d0120032fc0fe03f81e40e206e02f00f806f7c07e02000fa06c030816c07803ba0030017608002080f8076038008e002000f207602c010407c03c01b807c0337c08c026010007d03d0154078038010006402dc008003e81e80c205502800f0040019cb8633079830415e0ad01d6d834c83cc0f205900cc7813c05e02080dc04001f00c803af01600ad0550290119b60d320f303c817c0b2019bb05402000fe07903880ec06e02f014f6b08083040f80788003c81c40dc06501d80c005e02de086af08f03cc0bc05401f00dc03e01d00d803b880c105ff10067c407002b810007103000c005e01ffe07c83d81e00e807003601800b804001e3a01bac1c006a03301900c1bb0d320da06b0352b810007103701a009a03e01800bc04c00eb802000e206e03401340617e04001fc0f407103380f806f2c038819407803001680ab901680ac02200c805402400a0035c010007503881b80ca030b704001fc0f406e01f00f007603701800bc05401abf02000fe07d037017807601fbf826010007d03d01b0078038010006402c008f406c01f00ec06002d01500900357f04001f40f406c01e00c005a02a94046015009801c00c0052026010006402c011bf02000fe07303700fb8808003f81f40e203e01800bc05b2c038819407602f016df41f00a804001e40e806801e00c806002901200678817d05401a00700300148080032008,0x1b121aae1a2319b2190018911879185617f2178e1735168115f71560151714ce145d1407136312e51274121011b9117010be10750fde0f6d0efc0e8b0e010d690cec0c930c470bd60b8d0b340ab70a780a08096e094b093508c4083a07e107a2071806c1065d060605970540049c043803a0033102c0022801de016d0123007e0000) else (if page < 14 then (0x44012007103080c00400110070022520fe04001fc0ec06b01f00ec06002d0125e41fc08003f81d80d603e01d80c005a024e203f41e20c1057df81fc08003f81e80ce03e01b80bf00150080034010407c03c01c00c00520260124b815c03e01d80c005e026008802f8812e03881ac07c03001780a74c833812606a033019009d2c03881ac07803b01800b4049e20ee05f02ec15e0ad05300bbf816e08003f81ac08203e01d80dc06002fbf03f810007f03b01b80d603e01dda00f007003481980c8048bf02000fe07d03380f8076037017d041fc0b704001fc0d603e01d80dc06002fbc02000fa07903380e006e0299600f0076030016809002200b8f00f806e02000f80680220079d04b00f403e01e00ec06002d012002efc0fe04001fc0fa07603700f80772c03e81e00e4069033019009003c01d80c005a024011004800c004a082ec10007d038810407602d00af2035019006e0290138048014004be04b017608003e81c407803b01800b40377c04001f40f206b01e00ec05bc40a082000fa06501e00c005b2c03e81ac07803b01800b40491804c01600ae03701480800320119402a00700300148098022005bc04601f00b704001e40b003801b8094040019b704001e40b004101f00f006e0270100066f011807c02dc10007902c00e006e02000c80238817e09b03f810007f03d019c0b40540208064014004be04701f80bb04e02000fa06c02680f007602000edf01f808003f81f40e806c01e00ee820fe05d82dc15c08003f81b807c03b01b80c005e00e96013407803001680a80497804001fc0f207403400e006fab8d0a65b0e28197761a640b405602a78832016e0a30408180090041bf05cf07602f015a08c02080c4058011eac70435883500fe07b03c81dc0c8054e086b12aa04781a809e02f015007c02000f807401c004eac66031b95501fc09f04e826c10808003f81b80c805e02d814009e04901f00f0009c10d6255406a015003e01d00d805c009fc0c004001fc0ec06e02f010407c03c01c00c3ab1c10d6216107f035019c08003f81b80c8054027812408a03e00770435883500fe05f02a013f821abc1c00d402f815009e01fe086b106b81680a9c10d620d403f81840be054ae04801b80a003e01800bc05a02000880380177804001f40f207603400e30008203e01e00e006002f015009804000ee086b10b0035010006102a013c09a02000ef0435883500b405602a5f82000fe07e83e41b80d805d82e010007f02f00fb801b80c005d8274130094048023004001ca804801a00a003801800a404802000c804401d8d0b9e0c005702b00d804101d80e0048020e086af04981fc0be054027f102000f106082e015a040,0x1e9f1e2e1da31d181cdb1c6a1bd31b621afe1aa51a4119de195418e3188c181b1790172c16c8166415e61575149c142b13bc133112cd12691205119411301098100e0f760ec40e1f0dae0cfc0ca50c410c020bc30b600ae00a6009ac089d081d078606ab065205ec05ad055404bd046603dc034f0303025e01d4013d00b000570000) else (0x3e41ec0f407403601710007c83d81d00d805c5f010007d03d01b00b92803400c00520260045e010007903b01a00b1bc0be04f826812c08eee05f02c015e0aa0534001e20ee07603a01a12c03600c005a02a0067403601a00c90620223a01b00d00648318111c20de06e03601a00a08003e41e80e806c02e3201300900448218109bc0be050027c12c08ede05f028013e09a0475c02c01520a60520223a01700b00548298149f00f007483981c80c8f807803a41cc0e40547803a41cc0e406402a2a01300900448218109f80ed07503901980acec05e02b41540a40467602f01600ad0550293c01da0ea0720330159fa0fa07c8370183c10d5e0e006a01fc0be05d02a013e30098012808003200f003f802a010007d03881b80d003801800b4052008f206a033c1820be04f8258124091e202000fe07a03701780820208c01d40b002000c80222009002800b404001100700223c09e02f00ec04001f00b003b821ac41c00da06b018357196c38a0858c01840ae03701000640117e04001fc0f406102b80f806f1c04e01840b603b01000740297e04001fc0ec06102d80f8077f20e106082f81780b804f8103f010007d03d01b00aa03c01c00c8048019c105f02f01700af04e8244081f20e106082f81760b804e81023e0b704c02000fe07a02f00f806e0300148080032016008ff02000fe07a03380f806e03001780aaf80fc04001fc0fa07a03a0134077c40708304160040e2027013007d030816007002000f80740331c01d807c03a0190065402000fa07903380dc0600290125e010007903a01c40ce0378003e81d00d603b01800b40497e07f02000fe07d03b01ac07c03b017f1025812801800bc05a029008803e580ac03e819407803001680aa5c03e01b80c005e02a008801f880fe04001fc0ec06702f00e005e016bf826010007903b018406e01f00cdb826010007903b01b80c205501f00dc06002f0150080033fc0f206102800dc03e0199702b80e206701f00dc06002f0155e0100079038819c0b0037,0x171216c9167f163515eb15a11558150f14c5147b143213e913a01356130d12c4127b123211e911a01157110e10c5107c10330fea0fa10f650ef20e9b0e040d940d300ce60c820c1e0bd20ba00b490ae50a810a1d09ba093008cd086a07ab072e06bd068005f505ab053b04e4048104030392032e02ca024c01db011d00c800570000)))) else (if page < 17 then (if page < 16 then (0x5f00fa07a03a01c40c202d8e01f40c202000e8050019c20c105f02e015e0ad0205f80fe07a03b01c40bc03e8c016007001900b00500114803401600a00490220022d807c03681a80c804c0165b80e006f035019809c02ea801800a204e02601200217804001e40ec07402c00e2fc08003f81e80ec06e01f5f810007f03d01a40ce03ebe02000fa07a03a01b00797c04001f40f407402e00f2b807c02e81680a804c00e5b00f807003681a80c804c9701b807c030017809801d6004001840bc0580280082c008003081780b805801058010006102e01600a00209401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d0120032f008003c81d00d005801c5e010007903b01d00d0038bf02000fe076037017807d7e04001fc0f406e02f00fae007103701b00d00500185c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c25c03e01800bc0540260074b80dc03e01800bc05400e880140060020008803801110018008002200e006002220050018008002200e0064600b003801000640280088c016007002000c80580291801c008003201600a002220050018008002200c0045b82bc1520a40488222000fd07d03d01d80bb8003e41ec0f406482e3701780a004e8268129b80a004e826812808c8003841bc0dc06c034230058010006402c008e006002841380980484041fc0f807803801810107f03f01e00e00607f03bc1d40e606702bbf81e00ef075039815d0107f03f01f00f00704001fa0f40760370179e00b105702b0150090e805c02a414c0a40447803001620ac0540243c01800b105702b0151e00c005882b8158090a3019809c048023801a000f907b03d01b00b8,0x14a3144c13f5139f134812f1129a124311ec1195113e10e7109010390fe20f8b0f340edd0e860e2f0dd80d810d2a0cd30c7c0c250bce0b770b200ac90a720a1b09c4096d091608bf0868081107ba0763070c06b5065e060705be0574052a04e10498044e040403bb0371032702de0295024b020101b8016f012600dd0094004a0000) else (0x1f20c9054829814808801450018008002080ec06e0309400dc06002d01480980117c04001f40e807103580ef0417c0bb05482801220409600f006002d015004400b2802480e006002901300923803c0100074034011002cb40f406e03601ac09402abf81d80bc05802b811802d1903b01780b0057023005a8207602f01600ae04600b5800fe071030816009e020bf01fc0fa07602f01040777e03f81d80e206102780fa000f907a03601920a9e806082e015a0a90534a00d0030014803c00ffa0f90788360192095f105f02bc14609f048f101fa0f106082e0161c408003041780b80505f00fe07d03c8170077c403f81f40e202f016dc02b41520a60488222f807f03e81c40ca03bcd05e02b41540a9048fe835417809d04d0247c419a0bc05682a8123820be0548274122040e204001820b80488102000fd07d03e419a0bbee05f02bc1540a904750017608002080ec041c20c105d82bc1520408003041760af05481025803b01780b405200cfd07c83a01b00c1ec05e02b414608cfd06a828013a09afe07e03ec1d40dada04f027013608ad404e026012a0848e01f40e4056011008003a01a0090030014006bc046016e09804001e40d005801c00dc040019fe07001fc0fa06e03081780b805001d80dc041800a802080f80780300148098048019008ca02300b705401a006e0300148080032008c004001e40ec05802080f807802000c805bf010007d03d01d00c205c02c0140078020c004c010407c030010007403201600440010407c03c01c00b403a01a00a00465e0a802c00e006002901300800320088003f81d80e206102c013c07c0208f017807c037010007c034019bf01fc0ec06e02d813c07c03b8c012407002000c80580297804001e40ec07103280e2e008003881b00d004f0184600c205701b80800320148c00dc04001900a004400f2e02080dc05e02a008801e5c06e01f00c005e026005c001fa0f107703a019e0cd,0x162915d3157c152514ce1478142113ca1373131c12c5126e121711c01169111210c8107f10350fec0fa30f590f0f0ec50e7b0e320de80d9f0d560d0d0cc40c7a0c300be70b9d0b540b0a0ac00a840a480a0c09d00994095808c0082807910707067c05f2056804eb046e03f00380031c02b80261020a01b3015c010500ae00570000)) else (if page < 18 then (0x3f01e00ea07202f01600ad0550292b81580a304801040637e01700a304401e40d2049bf00b805182200f2071034f802a014609e03c81a403df00e005182040fe041fe07e83e81f00f407003701800bce806ed051f160bc039010007903401680b003801bf101f00a8051827810007f03880bc03df80f8070028c0ea060b802000f20710360184060029008f12dd5d5cdd96af60698d0996b195f6b9dbb00275f8147756fee39cc3a2f59edde0bd80c105e02b41520a3fe03f81f40ec06101d807c03bc407c835c1820b8051825bf816e09e03f81f40c203b01b808003e01de203d81820b8051825ac00248114086042006c02400f00480123803c01000740340190065f82e783c41700b10530290032011004df82e783c41b00d00648318032011004eae2fb85c019c0c805702000e20680185042000fd06e02f010007f03d81e40e206801c00c2e008003f81c40d806802080be000fe07a03c81d00d005e01f00e006f2e03f81ac07c03001780a801d2c02680f005e02d01500a7dc1e40e006a02f814009f04b024811dc406081065007903280e00600290134601300580208074032016bc03e00fe07903401840af2805401a006e02f01680a65007103380dc0600290124780fe05b01d808003e016be02000fa07a03280f005b1804c016006e01f00e80678812e038819c07c02f016ca006e03001780b40520089401a00ca03801800a404d280388194070030014809a3005801b808003e0190044700b803c00f807403200c,0x113610c6107d10240fcb0f750f2c0ebc0e970e170d990d500cdf0cd40cc90cb10ca60c9b0c900c850c7a0c6f0c640c590c410c290c1e0c130c080bfd0bf20be70bdc0bd10b880b250ace0a4409fa097a092308a3082307a306fe069a061d05b9056204e504c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 19 then (0x160038812e094046015c0a8051826007c03001780a404001900900478817c09d04782300fe07c82e014608003f018408202900f8066c00710250118054028c0600290100064028012008802b880af056828c13e091e807150e204b02500a303880f006002d014eec0e204e823c11805182000c2041014807c0320140097101fc0e005c828c131c407f03e01500a304c02000fc06102080e0063fc0f8070028c102061020eec0e205f823c0f807b028c12c08003f818408201f00cf102820fe07c02a014609804001f80e006102080e0061f00af051823c0f004e00f5f81800be051828013e09604882000fe07a03b010007dc08d5e1c40a081fc0f206101c00980338d01dc0be0518104062029a081940b203c01c00c80600290130067880fe07c038014609803c816408202000c7c038014609802c815e7406b02d80f807803b005d040f205501e00e006402400cf101b20a3e046af0e203e010007f03c81840b005601c0080032008bc02000fe07d03c8160070037aa808a0430212e887101820b1051824010007f03d01840ae03c01c00a402c01000580276d1abc2320d606a02000fe07d03d018407c03c01bf5637687101fc0a304001fc0fa07a02080bc053c40bf04b81fc08003f819c07c030017809bc41920b8054828c111c407c02000f20580208064022008e805c02a4146091e204a023005802080a4032011e202c015e0a304f824788100070830413a040d5e0a3039f03051eec0e2050414607f02c010403e0190097101f00a304001fc0b004100f8067ab1c5c38817e05181fc0fa06d02f0104041f80f905d82e014607c038010406201cfd07c82ec1700a304a74107e028c0f9c40bf047810007f02b808003f0007e83d01b60bb04efe83c41780b0056828f880b0057828c11dc405f828c0fc0408c01600aa037010007c033c08d5e05a02b0153880fc07c83001600a905181fc08002feac6ed0e2046414607d03880f007002d0148053e41e20b805802a4147c08d860d502d015bf41b60be05d828c13ff00c806002dc14604000c8027f41f40f807a03c41c00dc06002efab04601e00a304c01c00b405802a00e006e02000a5e010007f03c81d00b003801bfe836c17c0bb051826b8811e08e03f814609e03f01840b403e01000778811e08e03f014609e03f81f00c205a01f008003bfc0e005182040fa041bc01f40f207602c0104071f80f005d82c015a0a3,0x1b711a9619ca191618cc183f178b174116a91653159f14ed149713e51365130c128e120311ba116310ff10dc10280fc40f920eaa0e030d690cde0c950c240be80b840b3a0af00acb0ab30a3309c2093508b8086f083d07d9078f0746070906cc0675063605b8051e04d50496044d03ea037a02d3026f0226018e00e900a000490000) else (0x375871025c12c07f03e41e40c105c02b81520a304c02400fc07101f00ec06e030017f102300fe07c82e014609804001f80e206102000c0041d00388111057028c0e203001780b4024011f905c02c01520a304c0242200fe05f02e01520a304f82400fc071030810006002f0100023f81e00c105f02dc15e0a9051f101fc0f905c02a014608003f01c40c204001800678803001780a404001f00c802ff81e00c105f02dc1600af051f102300fe07c83041700a805181f80e20610180080032014008f101fc0f9070028c13008003f0184082030,0x696058704d5044803f2032602c3021e01ba0157008b0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1227 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7457 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000005000000000004204000000000002010042080101000040020000000000004881800000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7458 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7458 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7458 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7458 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7458 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7458 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7458 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7458 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7458 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7458 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7458 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7458 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7458 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7458 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7458 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7458 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7458 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7458 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7458 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 11, refAt (1216+i.val)<7458 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1227) : refAt i<7458 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7458, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1227) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7458, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1227
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71d828781c76065e071d820681c761086071d810c81c76043a071d814c81c7606b2071d81a181c760e3a03da8366c235c0d9b08e50366c0dc40d9b09230366c14540d9b04890366c0f540d9b050d0366c14640d9b08f10366c17dc0d9b05070366c140c0d9b05750366c11ac0d9b05f50366c0ac40d9b03d90366c13fc0d9b04fb0366c13dc0d9b04f50366c13cc0d9b050f0366c10340d9b03130366c144c0d9b04870366c12140d9b04830366c115c0d9b04550366c114c0d9b04510366c00440d9b09890366c264c0d9b014f0366c054c0d9b05370366c14fc0d9b07cb0366c02440d9b01a10366c1b3411370399044dc034c11370069044dc1bcc11370085044dc1b141137070d029441b3611ae06cd828a81b36091206cd81ea81b360a1a06cd828c81b3611e206cd82fb81b360a0e06cd828181b360aea06cd823581b36124606cd828981b3608be06cd822e81b3608b606cd837c81b36046606cd81ed81b3604b606cd83b981b36082e06cd83668226e04f6089b83a780e120f97050f03e5c10340f97051103e5c1e740f9707b103e5c02ec0f97040303e7417b6065e05ed81ec817b6022605ed8287817b6081a05ed8289817b60a2205ed822e817b608b605ed844e817b610fa05ed8032817b612d605ed806e817b6032605ed82ec817b60d7e05ed8163817b60542078a824dc235c09370909024dc0f6409370489024dc0f540937050d024dc1464093708f1024dc17dc09370507024dc140c093704ff024dc13ec0937032f024dc25cc09370485024dc120c0937045d024dc116c093702cd024dc260409370575024dc17b40937049b03e5c09040f97094303e5c1d7c0f9701e703ad4126e11ae049b82888126e0912049b81ea8126e0a1a049b828c8126e11e2049b82fb8126e0a0e049b82818126e065e049b827f8126e09f6049b81ec8126e1302049b82ba8126e1246049b81668126e1316049b81cc8126e0226049b824d81f2e0a1e07cb820681f2e090607cb817e81f2e00c607cb808081f2e0f96089b801f8226e0286089b80c38226e0946089b83ec8226e0866089b84778226e11f2089b81508226e0dfe089b84c68226e0052035883e5c235c0f9702fd03e5c04040f97032f03e5c018c0f97051103e5c12240f9703d503e5c14340f97051903e5c23c40f9705f703e5c141c0f97050303e5c13fc0f9704fb03e5c0f640f97098103e5c15d40f97092303e5c0b340f97098b03e5c0e640f97011303e5c13dc0f9704f503e5c13cc0f97050f03e5c10340f97031303e5c11740f97045b03e5c115c0f97045503e5c114c0f97045103e5c1f2c113702a1044dc002411370001044dc23e41137075f044dc14a411370827044dc08dc11370025044dc061411370385044dc006c0f6507cb846b81f2e05fa07cb803181f2e0a2207cb824481f2e07aa07cb828681f2e0a3207cb847881f2e0bee07cb828381f2e0a0607cb82ba81f2e124607cb816681f2e131607cb81cc81f2e07b207cb808981f2e0a1e07cb820681f2e0d7e07cb844181f2e030a07cb84c680d620bdb08d702f6c14540bdb048902f6c0f540bdb050d02f6c14640bdb08f102f6c17dc0bdb050702f6c140c0bdb097302f6c0cbc0bdb04ff02f6c13ec0bdb090902f6c0f640bdb098102f6c15d40bdb046b02f6c248c0bdb02cd02f6c044c0bdb050f02f6c10340bdb051302f6c11840bdb045f02f6c0dc40bdb015502f6c1f2c0bdb02b102f6c016c0bdb005302f6c018c0bdb025902f6c09740bdb034302f6c0d640bdb02fd02f6c1e440bdb023b02f6c08c40bdb020502f6c0e140bdb039902f6c09440bdb041302f6c01f40bdb006902f6c0a3c0bdb05ed044dc0a8c0ca507cb81ec81f2e06e207cb80aa81f2e059a07cb824481f2e07aa07cb828681f2e0a3207cb847881f2e0bee07cb828381f2e0a0607cb827f81f2e09f607cb827b81f2e09ea07cb827981f2e0a1e07cb819781f2e081a07cb818981f2e0a2607cb828881f2e08ae07cb822a81f2e08a607cb822881f2e132607cb800881f2e000a07cb800681f2e05fa07cb829481f2e132a07cb81cc81f2e00d207cb804181f2e113607cb841381f2e0f960997803c8265e080a07d6844dc23941137050f044dc01a411370513044dc034c11370487044dc121411370483044dc06241137018d044dc1bc41137089b04cbc1c0c132f053f029b426560462098484c9c14441327050f04c9c26241327082104c9c1de41327018704c9c02f40eed0989828782626081a098982888262600f2098980c481afa1303011304c0c143c1303040d04c0c144c1303051104c0c22741303087d04c0c0194130300dd04c0c064c130305d904c0c1afc130302a1047c4242611ae09098469824260912090981ea824260a1a0909828c8242611e2090982fb824260a0e090982818242609fe0909827d8242609ee0909827a8242609e609098197824260626090984b9824260a2a09098289824260a1e0909822e8242608b60909822b8242608aa090982298242608a2090984c0824260aea090984918242608d6090984848262607a20989814e8262610860989812d826260d020989817e82626046609898457826260486098981c2826260732098981b88262608260989803e826261112098980698262600d209898046826260126098983798262610ea09898386814a2121308d70484c248c121304890484c0f541213050d0484c1464121308f10484c17dc121305070484c140c121305750484c0cbc121305150484c26241213090904c9c0ac41327006304c9c21dc05f90909846b824260a2609098287824260a22090982448242607aa09098286824260a3209098478824260bee09098283824260a06090982ba8242612460909816682426065e090984c4824261316090981cc8242601a60909828a82426132609098023824260092090984ca82426108a0909843b8242606860909810c8242607e20909839882422132b08e504cac0244132b008904cac144c132b050f04cac0e64132b00d304cac12241329) (ReplayFast.packedGroup 4 0x1b3611ba06cd846a81b36093606cd828781b36113a06cd828981b3610fa06cd806e81b3601c606cd80a481b36020206cd806d81b3600ca06cd837f81b360f5606cd81f181b360bda06cd808581b36054606cd815281b360e6a06cd80e481b3602fa06cd807381b36059a06cd820681b3605a606cd806a81b3612e606cd84ab81b360a2a06cd828881b36127206cd841081b36058e06cd831381b3605a206cd812581b360e5e06cd843181b36123e06cd82a581b360a0e06cd828181b3609fe06cd827d81b3609ee06cd827a81b3609e606cd830c81b360b2606cd803481b3612fe06cd81f68182a0c3302cd030cc117c0c33045d030cc193c0c330665030cc1e240c3302cb030cc11b40c330833030cc0b240f7905ed8287817b600ca05ed839a817b6081a05ed8159817b6128205ed83ee817b60f3a05ed83d8817b6060605ed81b5817b6025605ed801781862093708d7024dc25cc09370489024dc11740937045b024dc114c09370451024dc0f540937050d024dc0cbc09370519024dc23c4093705f7024dc141c09370503024dc2424093703d9024dc044c0937049b02f6c0f440bdb05ed0366c15d40d9b071d0366c0bf40d9b06cd044dc090c1137075d044dc1d7c1137026d03b241c7611ae071d849181c760a2a071d824481c7607aa071d828681c760a32071d847881c760bee071d828381c760a06071d82ba81c7608d6071d82fa81c760562))
def a0 : List (Nat × Nat) := [(589,0x1c407f038014609804001f80c2030), (758,0xe20580250118054028c10007f03081600a004100c8044014008), (780,0x5c019e0c005f02ec15e0a8051824011c08c04001c40a0030), (870,0x1c407f03e41c00a8051826012008003881840820300148064022008), (910,0x7101fc0f105c028c13009103f01840b0040), (997,0x1c409404600b00300148080032008), (1216,0x5f80e203e01700a304c02000f20710308104060019), (1220,0x1c409483e010007902c0080032008), (1225,0xe203e015008003c81a00b00300148080032008), (1226,0x7f03c01820be05b82bc146091)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89d0094c144c0253087d0094c038c025300dd0094c1f2c025300150094c0014025301490094c126c025308670094c0f94025301c90094c03a40253040d0094c0354025309730094c18ac025302670094c1064025301830094c00c40253012d0094c2264025300c10094c2194025307dd0094c1f6c025308690094c01b4025300f50094c1f8c0253012903c14099e11a60267846e8099e0a220267828a8099e04a6026782878099e113a026782898099e10fa026780718099e01ba026783e58099e002a026780068099e000a026780e48099e02fa026780728099e0822026782068099e01aa026782448099e090e026782428099e09060267822f8099e08ba02678133823be0a0e08ef82a5823be0a0608ef80fc823be0c9e08ef827f823be0cca08ef8113823be09f608ef8165823be09ee08ef82c4823be0c1208ef81fb823be0a2e08ef8449823be0dda08ef8291823be0a7608ef8477824260f82090983eb8242602b60909805d824260a72090983d78242607ea06ae8477c239411df08dd0477c143c11df089d0477c144c11df087d0477c038c11df03f70477c224c11df04890477c145c11df01c90477c039411df04110477c0b3411df02d30477c255c11df05150477c144411df08cf0477c13c411df02b30477c120c11df04570477c0b1c11df01510477c17b411df06270477c14dc11df08d10477c1abc11df09370477c0a0c11df09770477c1b5411df02bf0477c15ac11df047b0477c24541259026782888099e0a2a026781298099e0a1e0267844e8099e0a260267843e8099e03920267806e8099e0822026782068099e01aa0267849c8099e0912026782308099e08ba0267822b8099e07ba026782fb8099e12760267848f8099e122e0267828b8099e07ea026784908099e0bda026783d78099e05560267805d8099e049e0267837a8099e0506026781fb8099e08f6026784778099e12f2026780fa8099e0412026781bc8099e04ce07748477c117c11df045d0477c0d3c11df03470477c089c0c9d03e7849c80f9e0cea03e7828480f9e0a0a03e7828080f9e09fa03e7827c80f9e09ea03e782b680f9e12f2058a81f2c238407cb050f01f2c227407cb051301f2c21f407cb01c901f2c03ac07cb00e701f2c038c07cb041101f2c0b3407cb040d01f2c126c07cb00d501f2c25cc07cb095701f2c144407cb045301f2c115407cb045101f2c254407cb093901f2c122407cb048701f2c121407cb048301f2c115c07cb03e501f3c0bdc07cf02dd01f3c0b9407cf052701f3c145c07cf04f301f3c13d407cf04f701f3c13ec07cf04ff01f3c140c07cf050701f3c17dc07cf03e70477c001411df000d0477c14ac11df05ed0477c226c11df02e90477c23bc121301050484c042c1213091f0484c06741213072f0484c256c1213061d0484c02f4121305230484c22141213053b029c423be05ba08ef822b823be08a608ef822a823be08a208ef84a8823be0a4e08ef8279823be09ea08ef827b823be09f608ef827f823be0a0608ef8283823be0bee08ef8478823be05ca08ef8287823be113a08ef8289823be10fa08ef80e4823be029208ef806e823be00ca08ef806a823be0a2a08ef8288823be127208ef833a823be0a1208ef8282823be0a0208ef827e823be09f208ef8433823be05e208ef8366823be0f1208ef8397823be123e08ef8490823be0ada08ef812a81a2211370069044dc059410050789828781e26113a0789828981e2610fa0789806e81e2608220789820681e260a220789805e81e26017e0789837a81e26080607ae8366c01940d9b050f0366c10340d9b05150366c144c0d9b01830366c04b40d9b06610366c21940d9b02a90366c24bc12590689827a81a2609ee0689827d81a2609fe0689828181a260a0e068981ee81a260a1e0689820681a260a2a0689849c81a260cea0689828481a260a0a0689828081a2609fa0689827c81a2609120689822b81a26123e0689848b81a2607ea0689849081a260f5e068982b681a260556068980fd81a26095a068983ba81a260ec60689810281e6a0bdb02cd02f6c0b4c0bdb051302f6c143c0bdb00d502f6c255c0bdb048702f6c12140bdb048302f6c0b1c0bdb014d02f6c05440bdb062702f6c14e40bdb02d102f6c14ec0bdb052302f6c057c0dcd03e7828780f9e113a03e7828980f9e10fa03e780e480f9e01c603e7806e80f9e00ca03e7816980f9e01aa03e7828880f9e0e6a03e783e580f9e104203e7808580f9e058e03e7848f80f9e0c4e03e7816881cba07cb08d301f2c143c07cb089d01f2c144c07cb087d01f2c052407cb00eb01f2c037407cb00db01f2c019407cb041101f2c126c07cb00d501f2c25cc07cb093901f2c19d407cb050901f2c141407cb050101f2c13f407cb045701f2c115407cb045301f2c114407cb010101f2c17b407cb001101f2c002407cb000101f2c160c07cb030301f2c161407cb04fb01f2c13d407cb04ff01f2c13cc07cb050301f2c14a407cb050701f2c19a407cb010501f2c042c07cb091f01f2c067407cb004501f2c131407cb03e501f3c0f9c0f6506698469819a60b060669827d819a609fe06698281819a60a0e066982fb819a611e2066981ee819a60a1e06698206819a60a2a06698288819a6127206698244819a608c20669822e819a608ae066983ee819a60fb206698098819a6025606698096819a6068a0669848f819a6122e0669812a819a607ea0669808f819a60f5e06698496819a605560669848a819a6049e06698141811ea0bdb08d302f6c04040bdb050f02f6c22740bdb051302f6c21f40bdb01c902f6c05240bdb00e302f6c03740bdb00db02f6c01940bdb041102f6c10340bdb049b02f6c03540bdb051502f6c14440bdb093902f6c1cd40bdb06ff02f6c1eac0bdb02a302f6c0f8c0bdb05ed0334c042c0cd306cd0334c160c0cd304fb0334c13fc0cd305030334c141c0cd3091f0334c04ac0cd3072f0334c19a40d1300bf0344c0b0c0d13011b0344c1eb40d1303330344c0aa40d11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe30039c037400e707cb0039c104400e7040d0039c035400e709730039c145400e705110039c24e400e706750039c142400e705050039c140400e708cf0039c13c400e702b30039c122400e704570039c01cc00eb0789003ac01d4041305930104c16540413038d0104c13fc041304f70104c140c041305070104c0f740413091f0104c245c041303f50104c2484041307af0104c15ac041302ab0104c07dc041304ad0104c0954040f05150103c1444040f04890103c1184040f045d0103c115c040f07750103c093c040f02090103c0a0c08f500758287801d6113a00758289801d610fa007580e4801d602fa00758073801d601c60075806a801d60a2200758034801d602ca00758374801d612920075844a801d6114e00758442801d60c120075836b801d60c3e007582e381fca00e708dd0039c237c00e701c90039c03a400e702cd0039c143c00e7040d0039c0b4c00e705130039c035400e709730039c255c00e7062b0039c145400e705110039c122400e704510039c0b1c00e70073003ac01d4040f06270103c0b44040f02830103c092c040f00c10103c00cc040f05bb0103c110c040f02cf0103c145c040f07670103c17b4040f07970103c1abc040f05590103c24bc040f090b0103c0afc040f020704154099e0a1e0267844e8099e0a260267843e8099e0392026780a48099e00ca0267806a8099e033a026780958099e0e5e026783ee8099e0e82026780b881e22025300650094c143c0253) (ReplayFast.packedGroup 0 0x39c235400e7050f0039c227400e705130039c21f400e7))))
def a1 : List (Nat × Nat) := [(57,0x1c407f03e41c00ae054028c13009104001fc0e205a02c015809c04101800a4040019), (148,0x1c407f03e41c00af054028c13008003881840b405802080c0052019), (259,0x3880f906f035017c0b8051827c12c08e), (307,0xe202a010007f03881840b605802080c0052019), (498,0x3880fe07c83801500a304c02401000710308104060019), (499,0x16a43880af051824405801e), (758,0x1d58dda1c40bf03f81f20e006002e014608003f81c40d2029), (820,0x7102c011807c82e01500a304001fc0c205802800a0040019), (836,0x2d487102300e0067830017c0af051826012005a02c0158040019), (870,0xe821c40bf04601f20b805182600fe06102c015c082019), (1101,0x12e03f81c407c03701800bc05200b)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72f0036c1f7400db02d10036c040400db00fb0036c189c00db026f0176400ee11aa003b8287800ee0936003b8032800ee113a003b8289800ee10fa003b806e800ee0292003b801b800ee00e6003b8433800ee035e003b8208800ee081a003b806a800ee12e6003b828a800ee0a22003b8229800ee08aa003b8228800ee12a2003b822b800ee0076006d8094801b60a0e006d8281801b609fe006d827d801b60b26006d827b801b602ca006d827a801b60d6e006d8279801b600da020981f58082607e60209829380826004a02098013814a2025302b50094c143c0253040d0094c1454025305130094c1444025309390094c11840253045d0094c116c025304510094c0f74025305f70094c247c025309170094c23c4025303f50094c2484025307b10094c1ebc025302a10094c0aac0253078b0094c21fc025300750094c24b40253092f0094c20ac0253011b0094c093c025302550094c0b8c0253065501a64046e0916011b828a8046e0a22011b82448046e08ae011b81418046e050e011b8494811ea00eb0199003ac047c00eb044f03f2401ce056a0073822e801ce08b600738096801ce0e6a007383ee801ce054200738080801ce01f60073843f80bb2007708d3001dc23740077098f001dc088c00770511001dc145400770253001dc0524007700dd001dc01940077089d001dc143c0077040d001dc144c0077003b0039c141c00e7054b0039c140c00e706890039c13fc00e704f30039c13ec00e705890039c01b400e702a90039c1b4c00e7092f0039c24b400e703f50039c23c40d5d006d846c801b6056a006d8229801b608aa006d8228801b612a2006d822e801b608b6006d822b801b60f62006d83d7801b60542006d81f6801b610fe006d8293801b60caa051c801dc0ad40077050f001dc103400770939001dc11740077045b001dc0f740077091f001dc245c0077041d001dc0fd400770921001dc1ec4007702a1001dc21fc0077003b0036c0bc400db065501d6400ee0a1e003b8206800ee0f5e003b8155800ee0a22003b828a800ee04a6003b8229800ee08aa003b8228800ee12a2003b822b800ee0d12003b8279800ee0a4e003b8080800ee0caa003b83ee800ee069a003b8162800ee03f60206801bc234c006f0065001bc126c006f0973001bc1454006f0513001bc1444006f0939001bc117c006f045d001bc0f94006f0073001bc0414006f010b001bc00dc00770583001dc13ec007704ff001dc140c00770507001dc247c0077019d001dc04ac00770741001dc0b2c00770163001dc059400770365001dc0d7400770253001dc07e40cc90037846e800de11aa00378287800de113a00378289800de10fa003780e4800de01c600378032800de081a0037806a800de0a2a00378288800de091200378243800de090a00378241800de08be0037822e800de006e003b8212800ee033a003b8095800ee0e5e003b828b800ee0c3a003b83a0800ee017a003b8165800ee02be003b80b1800ee02ca003b8442800ee0a46003b829d800ee0a72003b82fb800ee0a0e003b82a5800ee0a06003b827f800ee0b26003b8129800ee03f20664801bc2374006f08d5001bc042c006f0105001bc143c006f089d001bc144c006f087d001bc0724006f00e7001bc038c006f040d001bc0354006f0511001bc24e4006f0489001bc121c006f0485001bc120c006f091f001bc1abc006f0507001bc140c006f04ff001bc00dc00770593001dc01a400770165001dc1ba400770949001dc221400770609001dc14e400770517001dc148c0a750037846e800de11a60037849c800de021600378082800de123e00378283800de0a060037827f800de09f60037827b800de0d5e00378287800de113a00378289800de10fa003780e4800de01c600378070800de01ba00378032800de082200378206800de05a60037806a800de0a2a00378288800de119e00378278800de091200378243800de090a00378241800de00ea00378410800de00760037801b801b600da011b82228046e017a011b80c08046e0a2e011b84428046e0dea011b829c8046e07ee011b829d8046e0b12011b82918046e12f2011b80af8046e0ca2056a8036c237400db05110036c145400db02530036c143c00db089d0036c144c00db087d0036c072400db017d0036c03a400db04110036c035400db062b0036c0acc00db045f0036c117400db08630036c030400db054b0036c01b402370071008dc07e4023705bb008dc199402370443008dc0b3c023702cb008dc1b5c023706e7008dc185c0b950075846e801d60a220075828a801d604a600758166801d605a600758289801d60a1e0075806a801d612ae00758244801d608be0075822e801d6058e007582f6801d60c4e0075828b801d605a200758304801d610c600758165801d60a96007580fc8199200e708d30039c0f9400e7050f0039c227400e705130039c21f400e701c90039c052400e700e10039c037400e700650039c103400e7049b0039c035400e709730039c145400e705110039c219c00e70073003ac160c00eb0669003ac0d9400eb04fb003ac03d400eb04ff003ac0d8c00eb0503003ac141c00eb05f7003ac23c400eb06cd003ac01d40237012b008dc1cbc023707db008dc02fc023702c3008dc046c025307af0094c2244025303330094c0aa4025303450094c0814025302150094c07b40f4100758469801d60b060075827d801d609fe00758281801d60a0e007581ee801d60a1e00758206801d60a2a00758288801d6127200758244801d608ae0075848f801d6122e007581fa801d61242007583d7801d6068a00758155801d604aa007580fb801d6095a02068039c019400e7050f0039c227400e705130039c21f400e701490039c126c00e708670039c0f9400e701c90039c03a400e700dd0039c103400e700d50039c25cc00e7062b0039c145400e702670039c04a400e70073003ac060c00eb0031003ac04b400eb0661003ac030400eb0865003ac0aa400eb0069003ac24bc072d) (ReplayFast.packedGroup 3 0xfb0039c13ec00e707dd0039c1efc00e704f70039c04c400e701650039c15ac00e705930039c08b4127d006d84a1801b60a1e006d8206801b60a26006d806a801b60a2a006d8288801b61272006d8230801b608ba006d822d801b608a2006d81ee801b60bee006d848f801b6122e006d8478801b607ea006d8490801b600ea006d83d8801b60f5e006d8496801b60542006d8155801b60176006d8497801b6109e006d83d4801b61056006d808d801b6049e006d812a801b60692006d81a3801b602ca006d803e812a200770037001dc143c0077089d001dc144c0077087d001dc072400770149001dc0194007702cd001dc0b4c0077049b001dc035400770973001dc255c0077003b0036c04ac00db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b8206800ee0936003b806a800ee12e6003b828a800ee0a22003b801d801b61286006d8163801b604de006d8039801b60a0e006d82fb801b611e2006d8366801b600da01298095804a60e5e012983ed804a6017e0129808c804a60f5e01298496804a60552092e8039c236400e708d50039c233c00e704f10039c140c00e7051d0039c13fc00e7) (ReplayFast.packedGroup 1 0xee006e003b8287800ee113a003b8289800ee10fa003b80e4800ee035e003b80be800ee0292003b8073800ee01ba003b8032800ee0822))))
def a2 : List (Nat × Nat) := [(27,0x1c407f03e41c00a805182601000710308104060019), (29,0x1c407f03e41c00a304c02000e206102c0104060019), (58,0xbe02000fe07d030815407803b), (141,0xe203f41f20f7074835014609d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8dd001dc235c007708d3001dc00bc00770143001dc219c007701a1001dc022400770079001dc00fc0077050f001dc103400770515001dc144c00770511001dc117c0077045d001dc115c00770455001dc114c00770451001dc094c0077003b00a3c141c028f054b00a3c140c028f064f00a3c13fc028f057500a3c13ec028f022500a3c13dc028f058300a3c1624028f04f500a3c104c028f03f700a3c13cc028f089300a3c1bb4028f013d00a3c0404028f001100a3c1b74028f07ab00a3c21ec028f07d100a3c007c028f006b00a3c04a4028f08d10294404f608a6013d822a804f608a2013d84a8804f608ae013d816e8149a025308f10094c255c025305130094c1224025304870094c1214025304830094c0b1c025301510094c20d4025305390094c24b40253053b0094c0664025305230094c1ffc02530443028b400ee005e003b80a1800ee05a6003b8289800ee0a1e003b806a800ee0a2a003b849c800ee0912003b82fb800ee1276003b848f800ee11e2003b828b800ee0a32003b801d804a606be01298172804a608d601298080804a60fba012983ec804a6026201298090804a6023e012981a2804a6066601298319804a6042e0854801dc2384007703f5001dc1074007708f1001dc144400770515001dc094c007700c9001dc0224007702cd001dc143c0077040d001dc0b4c00770513001dc115c00770455001dc114c00770451001dc00ec025300110094c00140253000d0094c0bac0253052b0094c2614025302250094c0b9c025304130094c0fdc0253091b0094c01fc025306d90094c24b4025306330094c1ad4025302d50094c210405dd003b8478800ee0a22003b828a800ee04a6003b803c800ee059a003b84ab800ee0a26003b801d804a605d6012984c2804a6044a01298173804a60826012981fb804a61236012983e8804a6125a01298163820d200770511001dc145400770253001dc05d400770143001dc00fc007702cd001dc255c00770487001dc12140077045f001dc117400770101001dc1bfc007707ab001dc1f64007702a5001dc0a8c0077011f001dc19940077092d001dc0b2c007704c1001dc1efc00770619001dc0b1c1069002f846a800be11a6002f846e800be0a1e002f8206800be0a26002f806a800be0a2a002f8288800be08a6002f822a800be08a2002f84a8800be08ae002f801d800be005e01298283804a60a060129827f804a609f6012982c9804a609ee012982c1804a602ca0129827a804a609e601298039804a607d601298154804a607ea01298293804a6125e01298357804a6002201298478804a60f96012983ce804a6125a012980df804a6017e06d68017c00ec005f050f0017c1034005f05130017c0354005f05110017c24e4005f06750017c1424005f05050017c1404005f04fd0017c115c005f04550017c114c005f04510017c0f74005f091f0017c245c005f041d0017c0fd4005f09210017c1ec4005f07af0017c0aac005f00bf0017c02ec005f002f0094c04a4027b0585009ec0b94027b035d009ec13d4027b0101009ec0024027b0165009ec13cc027b0669009ec14a4027b01470401404a611c201298289804a60a1e0129806a804a60a2a01298244804a608ae0129822a804a608a601298228804a6002201298006804a605d601298174804a605c601298295804a60c5a0129845c804a602ca0129844d804a608f6012980e1804a6122a0129836b80bea007708d7001dc234c007702cd001dc143c0077040d001dc145400770511001dc114c00770455001dc114400770951001dc115c00770253001dc00ec025305070094c140c025304ff0094c15d4025304fb0094c2614025304f70094c160c025302250094c13d4025305890094c13cc025300730094c0fac025305270094c0044025307cb0094c1e74025300770036401ce08a60073822a801ce08a2007384a8801ce08ae007383d8801ce0f5e00738008801ce07da0526801dc144400770515001dc094c0077050f001dc103400770513001dc035400770939001dc122400770457001dc0f740077091f001dc245c007703f5001dc2484007707b1001dc1ebc007702ab001dc02fc00770815001dc00ec00e700110039c0d1400e703650039c07ec00e704ad0103400ee0a22003b828a800ee04a6003b8244800ee08ae003b8178800ee05c6003b80fd800ee095a0206801bc2364006f049b001bc25cc006f0513001bc143c006f0939001bc1174006f045b001bc2274006f087d001bc0194006f00e1001bc0724006f0037001dc00ec00e701050039c044400e7010b0039c04a400e7091f0039c141c00e7051d0039c09bc00e7075d0039c250c00e50129844e804a6059a01298169804a60a2601298287804a601aa012984ab804a60a2a01298288804a608be012980ce804a6025601298397804a60e8201298168804a6017e01298165804a602c6012980b2804a60c4e01298448804a604de012981a6804a6075a012981c4804a604aa012980fd820fa00e708dd0039c236400e708d30039c235400e7010b0039c044400e701050039c0ad400e7050f0039c227400e705130039c21f400e701c90039c05f400e700e70039c104400e702cd0039c103400e702d30039c035400e709570039c145400e705110039c24e400e702b30039c117400e7045b0039c247c00e706af0039c141c00e708f10039c140c00e7051d0039c13fc00e7026f0039c21fc00e704fb0039c189c00e702a10039c13dc00e702d10039c13d400e704f30039c01cc025305890094c088c025305930094c0594025306e90094c1824025306a10094c129c0253013d0094c0314025307bf0094c1ef4025307030094c10e40be500738287801ce113a00738289801ce10fa0073806e801ce01b600738032801ce081a0073828a801ce00da007383d6801ce055200738369801ce125e092c8036c114c00db04550036c114400db09510036c115c00db03ed0036c00bc00db05270036c040400db06ff0036c1eac00db03e30036c007c0a51) (ReplayFast.packedGroup 3 0x5150177c0bbc05e305070178c140c05e304ff0178c15d405e304fb0178c164c05e3046b0178c13dc05e300690178c059405e304a90178c13d405e3007d0178c13cc05e305890178c04f405e301010178c004405e307ab0178c1ef405e302a30178c0b24106502ef801b80bbe093602ef84b980bbe0a2602ef849c80bbe091202ef81ee80bbe0bee02ef849d80bbe123e02ef848b80bbe11e202ef828c80bbe04ce02ef80a380bbe05d602ef80088082204cf0417003a4051e0a2a014782288051e125a014784978051e028e082a8104c12240413093b0104c145c041305f70104c143c041303870104c17b40413006903bc4051e0916014781698051e12ae014783198051e106a0147808d81e020077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b801f800ee00f2003b8048800ee02ea003b80d0800ee0372003b801d80bc605de02f181af80bc60b0602f1817280bc606ba02f1827d80bc6020202f180b280bc609fe02f183df80bc60a0602f1816380bc60a0e02f1841a80bc6123e02f1813380dba05df08d70177c235405df08d30177c00dc05df05130177c143c05df049b0177c035405df) (ReplayFast.packedGroup 0 0x2f8469800be006e002f824d800be12e6002f84ab800be0a26002f849c800be005e))))
def a3 : List (Nat × Nat) := [(23,0x1c407f03e41c00a8051826012008003881840b405802b00c0040019), (27,0xe203f81f20e005182601000710308104060019), (54,0x580088028c12007103080dc06002d010006402e008), (57,0xb0011805182400b00380148080032014), (148,0xdda1c40be03e41820a303f81c40d4069033018405a029), (158,0x2c0028c120010), (163,0xed67410e203e41a80c105c028c13007c), (260,0xd5e1c40bf04a01fc0f907003001700ae05182000fe07102000c0052008), (307,0x5f010007f03e81840aa03b), (375,0x7102fc17c0b804b825011007f03e41c00ae051826012008003881840b405601800a4040019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38d80d881dea028308d300a0c12240283042500a0c160c028304fb00a0c13fc0283050300a0c141c028305f700a0c23c40283051900a0c04ac028302d300a0c144c0283050f00a0c03540283095700a0c14540283036f00a0c051c0283063300a0c24bc0283045900a0c11f4028302a900a0c0ccc0283068b00a0c06ec0e61003b8017800ee084e003b801b800ee0a1e003b8206800ee0a26003b824d800ee01aa003b84b9800ee0a2a003b8288800ee1272003b833a800ee0a12003b8282800ee0076014182bb8050605d60141827d80506020201418008805060282038d827b80e360752038d827a80e36125e038d827980e360552038d83d680e36017e038d839780e36036e038d80df80e360dfe038d83d580e3607c6097a801dc238400770511001dc145400770253001dc144c0077049b001dc00bc0077019d001dc109c007702cd001dc143c007700d5001dc25cc00770457001dc115400770453001dc114400770985001dc08940077003b01c6c0034071b001101c6c0014071b001501c6c14ac071b02ed01c6c0b9c071b004501c6c01fc071b041301c6c0fdc071b04c501c6c183c071b01c701c6c0574071b072f01c6c0bec071b02d101c6c122c071b029703d2400ee0a22003b828a800ee04a6003b8166800ee130a003b8112800ee0936003b8017800ee0256003b8289800ee033a003b8212800ee084e003b8287800ee081a003b806a800ee12e6003b8229800ee08aa003b8228800ee12a2003b822b800ee0076038d829380e3605ce038d827980e3609ea038d827b80e3609f6038d827f80e360a06038d828380e360bee038d847880e3605de038d808c80e3602ba038d83bd80e3603a2038d80d880e360c02038d83e280e3602e204b2801dc234c00770511001dc145400770253001dc0b3400770985001dc08940077046b001dc126c0077002f001dc04ac00770513001dc0674007702c1001dc10940077050f001dc1034007700d5001dc25cc007708cf001dc13c400770487001dc11840077045f001dc0504007702ef001dc23c4007705f7001dc141c00770503001dc13fc007704fb001dc13dc00770589001dc13d4007704f3001dc0d340077003b01c6c1eb4071b072501c6c20bc071b03f101c6c12ec071b025101c6c1514071b020502b540bbe091202ef8177814620283010100a0c14440283051500a0c094c0283012b00a0c144c0283050f00a0c117c0283045d00a0c04640283082500a0c12cc028302cb00a0c0504071b066501c6c0a940dfd02ef816980bbe0a2602ef828780bbe01aa02ef84ab80bbe0a2a02ef828880bbe125a02ef80a380bbe0c6602ef849780bbe106a02ef823e80bbe058e02ef834580bbe037e08208094c144c0253050f0094c0354025305110094c1e74025307cb0094c02fc025301bf0397400be11ba002f846b800be11a6002f801b800be059a002f824d800be12e6002f8288800be1272002f822f800be08ba002f8017804a6020a01298085804a6123e01298357804a60a0e01298478804a60a060129827f804a60aea0129827d804a60c5a0129827b804a60b060129827a804a609e60129809e804a6020201298008804a6071a0129801f804a600f201298048804a602ea012980d0804a603720129837f804a605de01298152804a6130a01298332804a6044a01298165804a60b12012983df804a60f7a012980a6804a602b2012881c6c234c071b08d501c6c13ec071b058301c6c13dc071b04f501c6c13cc071b013d01c6c0044071b010101c6c144c071b050f01c6c0354071b095701c6c115c071b045501c6c114c071b045101c6c0e3407cb059301f2c059407cb05fd01f2c009c07cb002501f2c0eb407cb02c701f2c20d407cb092d01f2c0f9407d703eb01ffc0fcc0a5103e5800880f960a1e03e5820680f960a2603e5806a80f960a2203e583d680f9607da03e5805f80f9612f603e580df81b5a075b051101d6c143c075b082101d6c05e40f7d038d846980e360b06038d827b80e3609ea038d827980e36027a038d800880e360202038d831680e36059a038d828780e36081a038d828980e360a22038d822f80e3608ba038d84c280e36044a038d82c480e360826038d801d80e36125a038d80cc80e36069a038d83d680e36080e038d83ff80e3609aa038d80cf80e360596038d837f80e36054a066481a6c04f4069b001101a6c1444069b050f01a6c02ec069b006d01a6c01dc10f5003b809e800ee0022003b8287800ee081a003b84ab800ee0a2a003b8288800ee125e003b841a800ee0552003b8163800ee0f5a003b8410800ee00ee006c8017c00dc005f050f0017c1034005f05130017c126c005f00d50017c25cc005f05150017c24e4005f06750017c1424005f05050017c1404005f04890017c121c005f04850017c120c005f002f001dc108400770183001dc00c40077012d001dc145c0077034d001dc13ec007704ff001dc140c00770507001dc17dc007708f1001dc0bc40077003b01c6c1984071b059501c6c101c071b02a901c6c0594071b070b01c6c24bc071b07c701c6c24b4071b01d101c6c21e4071b084d01c6c148c071b053b029c40d3611a6034d827b80d360b06034d827a80d3609e6034d809e80d360202034d836380d36028607dc801dc04b40077050f001dc060c007702cd001dc103400770513001dc035400770515001dc0bc400770661001dc00ec069b02a901a6c0b94069b092f01a6c0404069b036f01a6c0664094902f1809680bc60a2602f1828780bc601aa02f180a180bc6037202f183ee80bc60fb602f1839980bc6020202f1816180bc605aa02f180cc80bc605d602f183a5824b2007708e1001dc144400770515001dc094c0077050f001dc00c400770423001dc103400770513001dc114c00770455001dc114400770951001dc115c00770661001dc1cd4007706c7001dc0ffc007702a9001dc0fcc00770005001dc0bac00770527001dc24bc0077052b001dc2614007704f3001dc24b4007704f5001dc0664129d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14d00b7c1d1c0bd50145824d8051602560145828980516033a0145821280516084e014584b9805160a2201458287805160202014581c68051609fe01458281805160a0e014582fb8051611e2014581778051605ae0145820b8051602320145825980516104a014580a2805be0362016f8410805be02de064881c6c2354071b051301c6c143c071b00d501c6c13ec071b059301c6c13dc071b016501c6c13d4071b07c501c6c13cc071b01bf01c6c070c12fd003b824d800ee005e003b8095800ee0a26003b80ce800ee006e003b8166800ee12e6003b828a800ee0a22003b8129800ee0076038d81af80e3605ca038d84c280e360202038d811280e3606b6038d80a080e360232038d80ae80e360966) (ReplayFast.packedGroup 2 0xa2c00ec028b049b00a2c00bc028b012b00a2c144c028b019d00a2c1094028b042700a2c143c028b040d00a2c0354028b051100a2c0acc028b014500b7c0ba402df016500b7c01a402df07c500b7c06fc02df01c300b7c208402df07cf00b7c1bc402df089b00b7c1f7c02df))))
def a4 : List (Nat × Nat) := [(23,0x7101fc0f907002a014609804802000e206102d00c0040019), (29,0xe204601fc0f907002bc1500a304c024010007103080c0040019), (148,0xe2046010007f030816c0b00300148080032008), (160,0x7101fc0f906082e01500a304c02000fe07c030816c050020), (162,0x38811807f03e41c00c1054028c13009004001c40c20300148080032008), (375,0x3a087102300fe07c83041700a8051826010007f03e01c80bc0300148080032008), (376,0xe821c408c83e414609004001fc0e206102c015c080020), (422,0x2c00710146090038818406002d0148080032017), (454,0xc681c408c02b81500a304c02000fe07a03881780600290100064024011), (470,0x1c408c02a010007103701a00a00300148080032008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50f01ffc035407ff051101ffc24e407ff067501ffc142407ff050501ffc140407ff04fd01ffc115c07ff045501ffc114c07ff045101ffc0dcc07ff058b01ffc059407ff061501ffc13d407ff008301ffc13cc0a51038d808c80e360a26038d820b80e360256038d80ce80e360a1e038d820680e3601aa038d81c680ffe0c9203ff832c80ffe02ba03ff820280ffe06e603ff803480ffe099603ff80df81f3a071b050f01c6c1034071b051301c6c0354071b01d101c6c06c4071b060101c6c1f14071b01710259405be0a26016f8287805be01aa016f8288805be072e016f81c1805be02ca016f8209805be00fa061480a0c235c0283002f00a0c00dc0283051300a0c143c0283049b00a0c03540283097300a0c14540283093900a0c19d40283050900a0c14140283048900a0c117c0283045b00a0c115c0283045500a0c114c0283045100a0c050402df016f01c6c15d4071b030901c6c0e94071b057701c6c0e1c071b050301c6c145c071b04fb01c6c0594071b050701c6c13dc071b05f701c6c00ec071b04f501c6c0034071b000501c6c13cc071b052901c6c226c071b01c301c6c05ec071b009301c6c17b4071b089501c6c1f04071b061f01c6c0dd4071b02c901c6c0e74071b046d01c6c07bc0ea1016f8166805be0a1e016f8206805be0c56016f828a805be0a26016f849c805be0cea016f8244805be08ae016f8235805be0c5a016f8421805be052e016f81c6805be082e016f81f2805be07d6016f827f805be0a06016f8283805be07ba016f849d805be0076016f8002805be002a016f80b780ffe026203ff809780ffe025a03ff82a680ffe123e03ff848b80ffe021603ff81fa80ffe04ce03ff822780ffe0f5e03ff82df80ffe055603ff81fb80ffe0e86034681f5c235407d708d301f5c144c07d7050f01f5c035407d704fb01f5c164c07d7060702c440f96090e03e5824180f9608be03e5822d80f96047608fe81c6c2394071b08d301c6c18b4071b051501c6c11ac071b050f01c6c1034071b051301c6c0354071b08cf01c6c13c4071b048301c6c115c071b045501c6c114c071b045101c6c0c44071b092d01c6c0e5c071b08f101c6c01a4071b05f701c6c141c071b050301c6c13fc071b04fb01c6c13dc071b04f501c6c13cc071b021501c6c0034071b000501c6c14a4071b098701c6c226c071b056b01c6c024c071b009501c6c0864071b088501c6c0974071b053701c6c08ec071b058901c6c104c12ed0215846e80856081a0215839a808560d5e021580858085607ea07b080a0c235c028302cd00a0c143c0283040d00a0c25cc0283051500a0c14440283093900a0c094c0283099500a0c15d4028303a500a0c140c0283050700a0c0f740283003b00a0c00140283001500a0c0504042b092f010ac0ea4042b016f010ac0b14042b0131010ac04b4042b034b010ac247c042b0917010ac07d4042b010b010ac0fd4042b0207010ac0aac0f5d016f8289805be0332016f820b805be0a1e016f8206805be01aa016f8315805be1272016f8159805be02de021580e28085603a20215803a80856109a0215848f8085603060215801880856020a021584048085610da0215840a80856018202158203808560882021583c18085610f205c280b7c143c02df040d00b7c144c02df00d500b7c144402df073300b7c1fe402df091f00b7c02fc02df010b00b7c0fd40f5d0141846b805060aea01418281805060a0e014181ee805060a220141828a8050604a60141828780506081a0141849c805060912014182308050608ba0141822b8050608a2014181548050610120141848f80506122e0141808580506124201418415805060f5e014181a5805060556014180fa80506042a0141844f8093a0077040d001dc1cd40077091f001dc042c007703f503d8400be11c2002f801b800be0a1e002f8206800be0a26002f824d800be01aa002f84b9800be0c56002f828a800be08a6002f822a800be08a2002f84a8800be1272002f833a800be0a12002f8282800be0a02002f827e800be0a16002f8243800be08c2002f822f800be08ae002f8017800ee0562003b801e800ee00b6003b8029800ee00c6003b8170800ee05d6003b816e800ee05ca003b8293800ee05c6003b8237800ee0c5a003b812c800ee04ba003b8279800ee040a003b814b800ee09ea003b8128800ee05f6003b827b800ee05aa003b8417800ee08fe003b8240800ee082e003b827d800ee08ee003b8160800ee08f2003b83d1800ee092e003b827f800ee0552003b8155800ee0a06003b8283800ee129a003b83fb800ee001a003b8002800ee0a56003b84a7800ee123e003b8133800ee089e003b80d5800ee0b7e003b844d800ee07ee003b8174800ee044a058a8017c00dc005f050f0017c1034005f05130017c126c005f00d50017c25cc005f05110017c1224005f04870017c1214005f04830017c00bc00770425001dc06740077012b001dc145c0077003b00a0c01240283007900a0c0684028301b900a0c1cbc0283061d00a0c1f14028300bd00a0c02fc028302cb00a0c057c0283016300a0c0594028304bb00a0c148c0283053b00a0c0514028305f700a0c14e40283088500a0c21340283014101af4051611ba0145846b8051611aa014584678051609e20145822f8051608ba01458283805160a96014582818051609fe014582ba8051609f6014582c9805160c5a0145827b805160cca014580fd815aa0077049b001dc00bc0077012b001dc00dc00770973001dc144c0077050f001dc00ec028b014500b7c0d7c02df02e500b7c0d7402df014100b7c040402df016500b7c046410490145801d805160936014580178051602560145828980516033a0145821380516006e014582878051601aa0145849c805160cea01458284805160a0a014580b780516028a038d82bb80e36071a02ea80b7c238402df045700b7c115402df045300b7c114402df000d00b7c004402df000500b7c14ac02df02e900b7c226c02df016500b7c070c0f89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41980e681066112604198376810660a460419829d810660a72041980a88106602b607c081ffc121c07ff048501ffc117c07ff045d01ffc193c07ff04c103b940e360a26038d80ce80e360582038d821380e36059a038d828780e3601aa038d828a80e360a22038d849c80e360cea038d828480e360a0a038d828080e36090e038d823080e3608be038d822b80e3608aa038d822980e3608a2038d823580e360c5a038d842180e36132a038d814b80e3607ca038d841780e3604a2038d815680e3602de038d820b80e36071a03ff800680ffe000a03ff81ff8106607ee041984288106602ba041982ca810660c1e0419827b8106600fe0419827a8106609e6052881ffc144c07ff019d01ffc109c07ff) (ReplayFast.packedGroup 2 0x419846b810660aea04198281810660a0e041982fb81066059a04198289810660a1e0419806a810660a2a0419828881066090e041982428106609060419822f8106608ba041981298106607fe041981138106603fa041981ba810660cca041982098106607ee04198165810660f8a041980df810660382))))
def a5 : List (Nat × Nat) := [(23,0x1c407f03e41c00a805182601200800388184060019), (29,0x70235784600c205a01b8080032008), (160,0xe204601fc0f907002a014609804001c40c205a01800a4040019), (162,0x35707101dc0a3027010005c01e), (183,0xe203f015c0ac05182000fe07c03d01c406001a), (266,0x37604600c205a01b8080032008), (454,0x3880fe07c83041700a8051824410007f03881840b604001800a4040019), (498,0x3f01e00c105e02b4146091), (501,0x6340e202b815808003f81f40e2030), (511,0x1fc0f005f02c015e0a3), (524,0x1d583880fe06002bc14609104001fc0f407102f0100060029)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x141811b80506045601418289805060a1e0141824d8050601aa0141828880506090e01418242805060906014180a080dfe0112037f804880dfe02ea037f80d080dfe0372037f81c680dfe06fe044182128110602ca044184288110600fa04418302811061116044184968110609520441829b81106017a04418373814fa06ff051301bfc143c06ff00d501bfc0acc06ff037301bfc0dfc088303050220c0b9c088303830220c0594088301010220c105c088301990220c19040883084d0220c1b8c088304cb0220c1ef4088301f50220c04ac0883015702e440e360a2a038d823580e3612ae038d828880e360912038d822b80e360916038d849780e36052e038d841a80e3610c2038d83c080e36058e038d821080e360506038d824f80e360592038d83d380e360f1e038d814580e3608fa047a80a0c25cc0283002f00a0c263c0283023700a0c08ac0283049b00a0c115c0283045500a0c114c0283045100a0c0504071b038d0220c1094088308510220c0c44088302fb0220c24b4088301010220c23c4088309910220c17dc088305070220c140c088304ff0220c13ec088304f70220c13d4088304f30220c109c088307b70220c1eac088300270220c00940883001f02944109e11b20427815a8109e08ba0427822d8109e0542042780098109e10fe051c8212c2354084b05130212c104c084b050f0212c0354084b09390212c0ba4084b05930212c0e5c084b01010212c13fc084b01990212c1904084b015d0212c140c084b01f50212c141c084b091f0212c04ac084b01190212c1924084b01b1025940e36131e038d811580e360c5a038d828a80e3608d6038d828780e36081a038d828980e3601aa038d84ab80e3608c2038d822f80e360916038d849780e36052e038d841a80e360552038d843080e360f02038d816380e3605a2038d81c68109602ca04258210810960f7e042580e681096094e0425816a810960e96042582e680942084301010210c03ec05d9038d817480e360caa038880a0c234c0283051300a0c143c028300d500a0c24e40283058900a0c0dcc028302e700a0c13ec0283016500a0c0404028304ff00a0c140c0283050700a0c17dc028308f100a0c0504071b092d01c6c105c071b019901c6c1904071b01f501c6c247c071b012b01c6c0464104901f580c1807d6025a01f58082812920283050f00a0c10340283095700a0c14540283093900a0c19d40283050900a0c122c0283092f00a0c0a5c028302a900a0c218402830655028f400be006e002f8166800be0a1e002f8206800be0a26002f824d800be01aa002f84b9800be12ae002f8315800be0a2a002f8288800be090e002f8242800be08c2002f822f800be08ba002f822d800be005e0141820e80506028201f58158807d6007a01f5802d807d600a601f581c6807d6067201f581a5807d608de01f58102807d604aa01f58128807d605aa01f580fa810860f26042181c38108602ca04218034810860afe04218274810860b52042182728108609c2042181488108606ea042183c3810860826042181fb8108600fa042182db810860b46042182d9816ba052304870148c07ac052308330148c194c0523047f0148c0a44105d01f58288807d60a2a01f5812a807d6091201f581d2807d60a2e01f580fa8108608320421816281d82071b02cd01c6c1454071b051101c6c121c071b046101c6c117c071b046b01c6c18b4071b084301c6c0974071b099501c6c0a5c071b023b01c6c0824071b038d0210c2144084303490210c0cdc084302050210c09440843082f0210c11fc084304810210c194c084301ff03b040e36090e038d823080e3608be038d819a80e36068e038d810280e3604a2038d841780e3608fe038d824080e360ca6038d80ff81d82041308e50104c144c0413050f0104c120c0413092d0104c0e5c041303830104c1084041300690104c104c041300930104c0254041308850104c25dc0a6d0141846b8050612e60141824d80506006e0141801780506083a0141828780506081a014182898050601aa01418159805060912014180a08082600f202098044808260122020980ba808260342020980dc80826071a020982ba808260612020981d2808260a060209828b808260a0e020982fb808260bda0209821180826070e020981048109600d2042584a48109611360425837881096000a042582f581f5a084708d70211c15d4084705030211c141c084705f70211c1224084703a50211c145c084702cd0211c1454084705130211c14440847050f0211c121c084704850211c120c0847045f0211c1174084702530211c0ffc084702270211c07f4084703750211c1994084704130211c0fdc084702cb0211c224c084706ed0211c1f04084705230211c056c0847053b029c40e36083a038d816680e360a26038d828780e3601aa038d828a80e360a22038d849c80e3608d6038d831680e361086038d81c68108e132a0423814b8108e07ca042382108108e082e042380cc8108e07d60423803a8108e0e660423827f8108e123e042382838140a084305130210c143c084300d50210c0e5c084303830210c0594084300690210c01f40951041d8166810760a26041d82878107601aa041d828a810760a22041d81af8107608d6041d8316810761086041d84ca81076052e041d81ae8107606de041d81f2810760c0e035a80a0c235c0283002f00a0c00dc0283050f00a0c10340283051300a0c126c028300d500a0c25cc0283093900a0c19d40283050900a0c14140283048900a0c121c0283048500a0c120c0283045700a0c11540283045300a0c114402830141020ec109c083b0425020ec0674083b012b020ec145c083b038d020ec15d4083b0577020ec140c083b04fb020ec141c083b04f7020ec17dc083b04f5020ec13cc083b0419020ec0e1c083b0165020ec01a4083b07c5020ec06fc083b01c3020ec2214083b089b020ec1bc4083b07df020ec14e4083b0523020ec14ec083b014d020ec224c083b085d020ec0fe40a51) (ReplayFast.packedGroup 3 0x91501bfc081406ff01fb01bfc11ec06ff020303ba401b611ae006d849c801b60cea006d8284801b60a0a006d82bb801b609f6006d827b801b609ea006d8279801b60aea006d8281801b60a0e006d8175801b600c6006d815a801b6059a006d8287801b6081a006d8169801b60a26006d806a801b612ae006d822e801b608b6006d832a801b60736006d8137801b610fe006d8313801b60542006d8168801b60076006d83d6801b60e5e006d80db801b20283097300a0c00bc0283098f00a0c00dc0283049b00a0c14540283046b00a0c18b40283022b00a0c08dc0283014101bfc0ac406ff006301bfc096406ff02e901bfc0b9c06ff029701bfc214405f5014184728050612e60141801780506131e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x50701bfc0f7406ff093901bfc122406ff045701bfc114406ff091f01bfc245c06ff010b01bfc20ac06ff086701bfc1f7406ff039f01bfc0b1406ff013101bfc0d2c06ff) (ReplayFast.packedGroup 0 0x2f1808280bc206ff08d701bfc144406ff051501bfc094c06ff057501bfc140c06ff))))
def a6 : List (Nat × Nat) := [(23,0xe203f81f20e0054028c1300800388184060019), (54,0x7102300fe07c83801800b8054828c12008003f81c40c204001800b4032014), (160,0x1c407f03e41c00c105182601200800388184060019), (250,0x10007f03d01840ae05001f00dc040019), (260,0x7101f80ae056028c0fe07c03880e0060029), (328,0xfe07d82f015a0a30500274134091), (376,0xe821c408c83e414609004001fc0e206102b8100040019), (447,0x38816007e830015e0a304c025410007f03881840b40560280100040019), (526,0x1c407f03e41700a8051824410007f0388100060028), (528,0x1900a304801c40c2051), (529,0x7102e012c09403f81800af05182441000710340100060029), (530,0x3880fc07002b814609004001fc0e206101700b4040019), (531,0x1a181f20a90518064022009)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f1815e80bc6059607708145c17dc0517050f0145c144c051701990145c03540517007d0145c1c8c051704170145c24e4051704870145c1214051704830145c1ccc051707130145c247c051705230145c099c0517053b0145c06a40517070f029c40a2611aa0289846980a260a260289828780a2612720289822b80a2608aa0289822980a2608a20289801d80a260a0e0289828180a2609fe0289827d80a260b260289827b80a260b06028982c480a2609ea028981fb80a2600fa0289844480a2609e60289804680a2601260289806780a26027a0289836e80a2610ea0289838680a26098a028981f7814a2050f036f0143c0bec050f092d0143c0044050f08f1010a400be005e03ce8142c01b4050b089d0142c18b4050b05150142c11ac050b050f0142c1034050b05130142c0354050b05110142c1224050b04870142c1184050b045f0142c116c050b01750142c05ec050b03cf0142c0da4050b03cb0142c0bd4050b037d0142c0044050b05170142c0fdc050b05250142c23c4050b02150142c0b04050b012b0142c20bc050b02510142c0ab4050b002f0142c0694050b04b90142c0aa4050b07ad0142c02ec050b07cf0142c02fc050b01bf039740696058201a5828980696079e01a5820b806960a2201a5828780696091201a5822b80696059e01a5824680696050a01a5832c8069608f601a5845a80696034a0287810180a1e102603528017c143c005f02f50017c0da4005f00110017c1224005f03cb0017c145c005f05250017c23c4005f02150017c0464005f02c10017c144c005f01990017c105c005f040d0017c255c005f01bb0017c0b1c005f002f0143c1804050f02d10143c1f94050f02cf03c0406ee12ae01bb8288806ee091201bb822b806ee0ece01bb83be806ee091a01bb8141811ea02f7029d00bdc08cc04b50175822f805d608ba0175822d805d6044a017583a7805d604b6017584c2805d604f607728036c227400db062d0036c145400db046b0036c143c00db040d0036c255c00db05110036c122c00db092f0036c0a5c00db08350036c1e0400db025b0036c0b1c00db02d10036c0a0c00db00370036c0a0400db03690036c0bd400db002f0036c004400db00790036c1de400db07d10036c01a400db03f70036c0e4400db022501be400de09120037822b800de0f4e003783c7800de05160037823e811ea005f05130017c143c005f00d50017c1444005f04890017c0da4005f03cb0017c0bd4005f05170017c0044005f05250017c2084005f08f10017c06fc005f072f010a4001e0936000784b98001e0a2a000782888001e12720007833a8001e0a12000782828001e119e000782308001e08be0007801b8001e005e000780368001e1286000780a08001e0aee0007827d8001e09ee0007827a8001e000e01758158805d600b601758029805d60a8a017581a5805d608de01758102805d604aa01758128805d6052201758007805d60752017581f5805d6045a093e8007c1444001f05150007c0954001f02050007c1224001f04610007c1174001f04570007c20c4001f09150007c11ec001f011b0007c080c049d0007846b8001e0282000782ba8001e0a06000782838001e1286000781378001e07360007807d8001e0222000782878001e081a000782898001e01aa000782888001e1272000780038003e0752000f820b8003e0332000f83208003e03ea000f848f8003e0256000f808c8003e0fba000f82528003e103a000f80a18003e017e000f82038203a000f09430003c09bc000f01410003c0e6c000f00fb0003c0444000f02c70003c1454000f092f0003c0aa4000f00070007c050c001f01750007c1f74001f07bf0007c04ac001f012d0007c0594001f037f01c34001e12720007833a8001e0a12000782828001e0aee0007827d8001e09ee0007827a8001e09e6000781848001e0a1e000782068001e0a260007806a8001e0a220007822d8001e08ae0007822a8001e08a6000782288001e0f62000784078001e0542000780078001e000e017b805d805ee0f52017b8294805ee070e017b8041805ee02ca017b83df805ee02f604a880a0c250c0283051500a0c14440283045b00a0c11440283062d00a0c210c0283084500a0c21dc0283028700a0c0a240283021900a0c22d4028304b900a0c1264028304750415401b611ae006d801b801b60a26006d8287801b60936006d806a801b61272006d8244801b6090e006d8242801b60906006d80a0801b60aea006d81d2801b605d6006d8281801b60a2e006d8031801b60202006d8283801b60bee006d8036806ee075201bb820b806ee033201bb8320806ee03ea01bb848f806ee025601bb808c806ee104a01bb8259806ee02be01bb80b0806ee036201bb8291806ee109a01bb829d814e200db00370036c050400db02eb0036c040400db00630036c25cc00db002f0036c263c00db02cd0036c126c00db05150036c117c00db045d0036c116c00db04710036c24bc00db006d00ddc0e1c0377078500ddc0594037701bb0178c00fc05e301750178c1efc05e307bd0178c0b1c05e302c90178c1e2c05e307510178c0a8405e302a303d5406ee11ae01bb8154806ee0aea01bb8281806ee0a0e01bb8031806ee056a01bb8287806ee081a01bb8169806ee0a2601bb806a806ee12ae01bb8288806ee127201bb8285806ee08ba01bb822d806ee0caa01bb8404806ee073601bb8137806ee10fe01bb8313806ee054201bb8168806ee050601bb801d806ee083601bb8397806ee0aaa01bb80dd80bc608b202f1839880ce200db08d70036c145400db09730036c24bc00db02a90036c00dc00db01410036c15d400db05030036c141c00db05f70036c23c400db02eb0036c040400db00630036c00bc00db098f0036c0b3400db02d30036c144c00db050f0036c126c00db00d50036c255c00db02230036c0dd400db006d0178c050c05e301b90178c0bc4071b037f01c6c04ac071b072f01c6c1f74071b02d101c6c0444071b062701c6c09bc0735) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2e90021c0b9c0087000d0021c00140087007d0021c14ac008709870021c0b8c008702170021c0b840087004301bfc00740bc502f1846980bc60a2602f180cc80bc6082e02f1828780bc601aa02f184ab80bc6127202f1833a80bc60a1202f1828280bc60a0202f1827e80bc6091202f1822e80bc608b602f1822b80bc608aa02f1822980bc608a202f1845780bc6001202f1800880bc6002602f1800080bc609f602f182ca80bc6060602f181b580bc60b0a02f181ad80bc606c202f1827f80bc60a2e02f1827a80bc600fa02f1813480bc60a0602f1827980bc60efa02f1828380bc60a5202f1816880bc6004a02f1800d80bc6051602f180db80bc6038602f1830680bc60f6602f183dc80bc60592) (ReplayFast.packedGroup 2 0x28981b780a2605f6028981da80a26002202898088804a2008708e10021c2274008706810021c18b4008705150021c11ac0087025b0021c2154008705130021c143c008700d50021c115c008704550021c114c008704510021c0a1c008704170021c0664008702890021c0bc4008702dd0021c0b940087))))
def a7 : List (Nat × Nat) := [(3,0x7101fc0f9070028c1300800388184060019), (7,0x1c407e83e41d20b8051828013e09d), (23,0x1c408c04001f80f907802e01500a304802000fe07003080c0040019), (27,0x10007e83d01d80d605e02ec146095), (33,0xe204602000fe07e03e41e20c105c02b81500a304802000fe06102d00c0040019), (54,0x7101fa0f906082e01500a304802000fe07003080c0040019), (160,0x1c407c83041700a90518260122040), (186,0x1fc0c105f02f01700b705782b4146040), (189,0x7c83c41820be05e02e015e040), (210,0x38810107e03e41ea0f006082e014608003801840bc05b01f0080034019), (221,0x7102000f907403681700a3), (322,0x1c408c03f81f20c105c02bc1500a304802000fe07003080c0040019), (323,0x4601f80a805182400f806102d00dc040019), (324,0x7102300fc06402a014609004001fc0f806102d80c0040019), (325,0x3ab1abc38817e07f02b014608003f81f40ec06102d00c005e02d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d30107c0354041f09570107c1444041f09390107c1224041f02870107c00ec041f02150107c0664041f05070107c140c041f04ff0107c13ec041f04f70107c160c041f04f50107c2084041f07cb0107c13cc041f02c70107c0444041f013d0107c03b4041f016d0107c164c041f094b0107c25fc041f0429028b405b611a6016d80e4805b60a26016d80cc805b60a1e016d806a805b60fd2016d8072805b601c6016d828a805b60a22016d815b805b604a6016d809d805b60b12016d81fb805b610f6016d8365805b60d92016d805e805b60dca016d836b805b609a2016d80b681fc2027702b7009dc117c0277045d009dc116c0277046d009dc08a40277074f009dc09ec0dd500ed80cc803b6082200ed83be803b60ece00ed8168803b6059e00ed8432803b6027607e48017c032c005f079700174032e11ae00cb82898032e0a1e00cb806a8032e12ae00cb828a8032e127200cb82458032e125e00cb8065803b601ba00ed80768083e0286020f80dc8083e107a020f82ba8083e0746020f81758083e06be020f82818083e10b6020f814a8083e0022020f82838083e0736020f83c08083e0ece020f80888083e01fa020f81688083e058e020f83fa8083e0fba020f83ec8083e0e5e020f82168083e025a091e8065c14540197092f0065c0aa40197048b0065c143c0197040d0065c255c019705130065c1444019700cb0107c216c041f02950107c1d9c041f02c70107c083c06ff02ed01bfc1ec406ff082101bfc044406ff00e301bfc20f40735020f81728083e0caa03608066c143c019b040d0066c1444019b07b10066c2084019b011101b04032e0a1e00cb82068032e0a2600cb806a8032e0a2200cb82448032e074600cb81b48032e079600cb817a8032e10fa00cb828b8032e002200cb80e48032e0a4a00cb83d68032e11e200cb805f8032e0e5e02148009c144c0027050f0009c0354002705150009c12240027046b0009c18b40027089d0009c010c002700130065c263c019702430065c08ac019702370065c0f2c019702f50065c0e440197037d0065c145c019704130065c01f4019705250065c23c4019705f70065c141c019704270065c01b4019700c90065c0854019701a10065c06e4034900c9828980326079e00c980cc803260a1e00c9806a803260a2a00c982438032608c200c9822f80326058200c9809580326105e00c9812880326055a00c9826280326019600c9806680326035a00c9840980e3200db04890036c0f2c00db05170036c149400db08f10036c17dc00db05070036c140c00db04ff0036c13ec00db04f70036c13d400db04f30036c109c00db05130036c01f400db04130036c0c3400db050f0036c103400db09570036c145400db04570036c115400db04530036c114400db048b0036c24bc00db02970036c218400db02a90036c0ec400db00fd0036c195400db003f0036c022400db00910036c1edc00db08750036c1c3400db002502944010e0562004380318010e0bea02f48009c22740027062d0009c14540027046b0009c144c0027050f0009c0354002709570009c1444002704870009c11840027045f0009c01b4002700130021c011c008700490021c01e4008700890021c0324008701a10021c06e4008700430107c0dfc041f02c10107c04ac041f072f0107c20bc041f02d10107c02fc041f02510107c22d4041f04bb0107c0e34041f05f50107c0a74041f020f020dc1e0408370357020dc0b3c08370417032c40e36055a038d828a80e360a26038d81e780e3606a6038d826680e36040a033c81bfc238406ff089d01bfc144c06ff050f01bfc035406ff045701bfc115406ff045301bfc114406ff01a501bfc0a7406ff068101bfc0bc406ff028901bfc004406ff000d01bfc001406ff02dd01bfc0b9c06ff02fb01bfc14ac06ff041301bfc0fdc06ff0199036c40bc611a602f1828980bc60a1e02f1806a80bc6127202f182c180bc606b602f181b780bc609f602f1820980bc6033202f1803a80bc609fe02f1839980bc6123e02f182838140a051308d50144c234c051305130144c143c051300d50144c24e4051302850144c105c051301990144c01d4051307330144c247c051305070144c140c051304ff0144c13ec051305930144c22240b11028581cb80a161112038280d2c2374034b051300d2c143c034b00d500d2c1224034b03cf00d2c0f2c034b041700d2c0664034b007500d2c145c034b073300d2c1494034b08f103574010e11ca0043844e8010e0c5a0043828a8010e08d6004382878010e081a004382898010e01aa004382888010e0912004382438010e090a004382418010e02ea004380bd8010e06fa004381e78010e06d2004381e58010e05ea004382098010e07ee004380cc8010e0a2e004380088010e0fa2004383648010e111e004382928010e0fd20043829f814da0027006d0009c18b4002705150009c11ac0027050f0009c1034002705130009c0354002705110009c1224002704870009c11840027045f0009c116c002702850009c004c0087029d0021c0da4008703cb0021c0c34008702f50021c0e44008705170021c0044008705250021c23c4008705f70021c0854008705070021c0b040087012b0021c140c0087082f0021c13fc008702510021c13ec008702ad0021c13dc008701a50021c13d4008704b90021c13cc008702a90021c1eb4008700bf0021c1cbc008701bf0021c070c12fd001381428004e00da0013844e8004e0c5a0013828a8004e08d6001382438004e08c20013822f8004e005e001383408004e0086001381608004e105e001380dd8004e04a2001381638004e04d2001381568004e0512001381768004e05ca0013800980d8205db00110176c005405d90289814480bc6023202f1828980bc6082e02f180ce80bc605e2037f81b080dfe0222037f839f80dfe103a037f807e80b9205e305130178c067405e3050f0178c035405e305110178c208405e301290178c033c05e301110178c131405e303770178c01f40711) (ReplayFast.packedGroup 4 0x2f846b800be12e6002f824d800be000e002f8009800be0196002f8287800be081a002f8289800be01aa002f8288800be1272002f80178083e041e037f82ba80dfe05d6037f81af80dfe0752037f828180dfe0022037f820b80dfe0a0e037f801d80dfe0252037f808880dfe0736037f813480dfe06fe038d839780e36037e038d80e880e360cb2038d820380e36080a038d83d680e36017607ce81bfc144c06ff041701bfc143c06ff040d01bfc0b4c06ff051101bfc0b4406ff00bd01bfc02fc06ff05fb01bfc182c06ff01a7032c4083e0026020f80658083e0a26020f82878083e01aa020f849c8083e0912020f82418083e0822020f843e8083e035e020f80e48083e041e037f813d80dfe09f6037f827f80dfe0a06037f828380dfe0bee037f849d80dfe11e2037f828b80dfe125a037f80cc80dfe00ea037f839980dfe123e037f809580dfe0c92037f832c80dfe1266037f821f814e204f708d3013dc13dc04f70583013dc13d404f70011013dc13cc0279020f82878083e0026020f82898083e10fa020f80e48083e035e020f80718083e0822020f80658083e081a020f806a8083e0a22020f8107809ee0e5e027b805e809ee017e027b83d6809ee0806027b8203809ee0f9e027b832c80dba041f08d30107c2354041f050f0107c004c041f05130107c21f4041f01c90107c06bc041f00e70107c038c041f04110107c032c041f))
def a8 : List (Nat × Nat) := [(9,0x3880fe07c83041700a304c024010007f0380184060019), (23,0x38811807f03e41c00a8051826012008003080c0040019), (33,0x30417c0bc05c028c1200700308100042019), (54,0x1c407e83e41e00c105c02a414607003080f806002f0168080032011), (100,0x7101fc0fc07802f81780a303f81c00c205b01e00a8040019), (101,0x7101fa0f906002e01500a304802000fe07003080c0040019), (102,0x1c409404601900a805181a00c20300100064028008), (118,0x2fc17c08003e41d00d805c02000fe07d030816408203b), (157,0x4041e20be05d82bc15a0a3), (182,0x17e038814108083f81e20af05182000fe07d03c01c00d204801e00c0052008), (210,0x7102fc17c07e03c014608003f81c00c205a), (317,0xbf00a80518240032009), (322,0x2500fc05702b014607c01b80c0052008), (324,0x7102fc17c09403f015c0ac05182000fe06102d00c0052008), (374,0x1900a304800a4032009), (376,0xe205f82f80fc05602a014608003f81840b4028)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7208079c255c01e705150079c144c01e705110079c143c01e7045f0079c117401e704710079c122c01e7092f0079c0a5401e707670079c1e0401e7085b0079c0a0c01e7024b0079c00dc01e702c90079c09e401e702810079c09d401e707730079c03cc041f035f0107c0e6c041f03750107c0e1c041f00150107c104c041f03f70107c01f4041f08890107c02340fa900f3822f803ce08ba00f3814a803ce12ae00f38245803ce0ece00f3828a803ce08e200f38497803ce0a2200f383c0803ce050600f3801b803ce04f200f38287803ce049600f38140803ce0ee600f3813a803ce04fe00f38139803ce058e00f3842d803ce055200f38289803ce10fa00f3806e803ce01c600f380a4803ce019a00f38107803ce06c200f381b1803ce022200f38079819a2041f00150107c0ddc041f067d01c4406b60a1e01ad8206806b60a2601ad806a806b60a2201ad81d1806b606d201ad8208806b610fa01ad806f806b601ba01ad8070806b601d601ad80d7806b6039201ad80d68083e0f2e020f81e78083e034a020f81608083e0cb2020f83978083e0376020f82028083e017a020f816381bd2035b08df00d6c1224035b03cb00d6c145c035b052500d6c23c4035b030d00d6c1454035b051300d6c1444035b050f00d6c115c035b092f00d6c0aa4035b080900d6c25d4035b035300d6c0954035b091500d6c06a4035b047b00d6c1564035b045900d6c1cc4067901a98230806a608ba01a98141806a60406024e8065c143c0197040d0065c144c019700d50065c1444019702150065c1eb4019700bf03974032605a600c9828a803260a2200c982438032608c200c9822f8032608d600c9831680326113a00c9842180326028200c9814e80326052e00c984ca8032607ca00c981c880326019200cb81588032e00b600cb80298032e04ba00cb819e8032e06a600cb81028032e04a200cb84178032e08fe00cb82408032e0ca600cb80ff81d820193050f0064c144c019303cf0064c0664019300d50064c0df40193007d0064c1c8c019304890064c0f2c019305170064c1494019308f10064c0da4019303f70064c01a4019304170064c0c340193040d0064c0acc019300c90065c032c035301a100d4c069c035301a900d6c0854035b089500d6c21cc035b070f00d6c0034035b0005036a4032e11ca00cb82448032e079600cb828b8032e0a4a00cb82898032e079e00cb80cc8032e082e00cb82438032e090a00cb82418032e111e00cb80d28032e0a6e00cb80e08032e0d92053e8017c06a4005f01ad036c4004e000e0013824d8004e12e600138009800be005e00cb80328032e00c602ea8017c2354005f08d30017c25cc005f049b0017c001c005f00130017c144c005f050f0017c0354005f05150017c24e4005f06750017c1424005f05050017c1174005f045b0017c115c005f04550017c114c005f04510017c00bc0197098f0065c032c041f00dd0107c00fc041f00890107c0244041f083d0107c0e8c041f03090107c15dc041f02eb0107c08bc041f02390107c13ec041f05930107c0dd4041f04f70107c22bc041f04130107c01f4041f04f50107c21d4041f070d0107c13cc041f05290107c0094041f001b03da4032e11ae00cb84b98032e005e00cb84c78032e093600cb80038032e002600cb82898032e0a1e00cb806a8032e127200cb833a8032e0a1200cb82828032e091200cb822e8032e08b600cb822b8032e08aa00cb82298032e08a200cb81078032e0196021f810f80ad6045e02b5811c80ad60f1602b5815080ad6056a037f82ba80dfe0612037f81d280dfe0aee037f817580dfe0752037f81c380dfe06ea037f828180dfe0a2e037f827d80dfe082e037f80cc80dfe00fa037f828380dfe09ee037f839180dfe0bee037f801d80dfe09ea037f827980dfe06fe038d80e080e360386038d80e380e3610ea038d838680e36098a038d8022814a206ff012b01bfc144c06ff007d01bfc066406ff041701bfc143c06ff040d01bfc0b4c06ff00d501bfc144406ff048701bfc121406ff048301bfc1cbc06ff07c501bfc0b4406ff00bf01bfc059c06ff05fb01bfc148c06ff065901bfc14ec06ff01a901bfc1c3c0a7102b5828780ad6081a02b5816980ad60a2602b5806a80ad612ae02b5828a80ad60a2202b5824380ad608c202b5822f80ad6082202b5843e80ad601b602b5807080ad601ca02b5807380ad601d602b580d780ad6039202b5815a80dfe0582037f809580dfe0e5e037f841780dfe05a2037f805f80dfe0efe037f840d80dfe0976037f82fd80dfe08c6037f832c80dfe0682037f81ab80dfe040a037f812a80942056b08d5015ac234c056b0513015ac1044056b050f015ac0354056b0939015ac115c056b0455015ac114c056b0451015ac00ec056b0215015ac141c056b08f1015ac140c056b092d015ac13fc056b0199015ac13ec056b0593015ac13dc056b0589015ac13d4056b007d015ac13cc056b04c5015ac04f4056b03ef015ac2014056b0875015ac14a4056b0025015ac006c0f6900cb82898032e0a1e00cb81d18032e079e00cb806580ad6082202b5843e80ad6080e02b580d780ad6039202b5832c80692041f09570107c1454041f048b0107c24bc041f02a90107c032c041f02950107c087c0ecd00cb815a8032e0a1e00cb82068032e05a600cb82898032e01aa00cb84ab8032e091200cb822e8032e08b600cb81d18032e079600cb817a8032e10fa00cb828b8032e0caa00cb80e48032e0a4a00cb81d88032e11e200cb81378032e10fe00cb83138032e054200cb81688032e0e5e02148017c235c005f09730017c126c005f00070017c004c005f050f0017c1034005f05130017c0354005f05150017c1444005f09390017c032c005f002f0107c0374041f00790107c0684041f01b90107c20f4041f05750107c0bac041f035f0107c0ea4041f05030107c0044041f04170107c0664041f00750107c141c041f07330107c247c041f06590107c1cbc041f04050107c02f40f9d) (ReplayFast.packedGroup 3 0x16d8236805b6108e016d8249811ca01db01c90076c06bc01db00e30076c037401db05130076c104401db050f0076c103401db00d50076c144401db00ed00b6c1cbc02db00bd00b6c02fc02db07ad00b6c100c02db040700b6c1f3c02db065901b7403b611a600ed846a803b611b600ed80e4803b6035e00ed8071803b601ba00ed8289803b6082200ed8169803b612ae00ed828a803b60a2200ed8287803b6127200ed8244803b608be00ed801d803b6042a00ed8283803b611e200ed8281803b6125a00ed827f803b6033200ed827d803b60b0600ed83e5803b6104200ed8088803b6058e00ed8076805b602da020f81448083e0b26020f82368083e108e020f84a58083e0a5a020f828b8083e0886))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4510107c0c44041f092d0107c0ed4041f08f10107c09a4041f02630107c17dc041f076d0107c141c041f06730107c140c041f04ff0107c13ec041f04f70107c13d4041f04f30107c14a4041f016d0107c1624041f03f70107c01fc041f07d30107c0f8c041f067f0107c19c4041f05930107c0d5c041f0253042c405b60906016d822f805b608a2) (ReplayFast.packedGroup 1 0x41f08d30107c2354041f09570107c1454041f05130107c1444041f050f0107c115c041f04550107c114c041f))))
def a9 : List (Nat × Nat) := [(9,0x7101fc0f9070028c1300900400184060019), (23,0x17d03d00f807803b01800b404800b), (100,0x3880fe07c83041700a304c024410007f0380184060019), (101,0x1bb038817e08c02000fe0610100064028008), (118,0x7102820fe07e03e41e20b8054028c12208003f81c00c20410180080032008), (121,0x3880fd07c83c41800b8054028c10007f03080c0040019), (182,0x7883141760b8056828c122044), (212,0x3e41ae0be05c02dc14609f), (214,0xe203f81f20f007003001700a805182000fe07003080c0040019), (263,0x1c409704b023c0fc07c83c41700a304882200f804801f00f0060029010006400c004)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7180388047e02ea011f836c80c6201db050f0076c102c01db05130076c105c01db089d0076c18b401db05150076c11ac01db00d50076c18ac01db05110076c099c01db011f0076c113c01db01b10076c06ac01db07d90076c226c01db042b0076c0c6c01db05bf0076c05d401db03f7018c4032611c200c9828780326081600c9828980326033200c9844e803260c5a00c9828a8032608d600c98467803260a8200c9827a8032609ee00c9827d8032609fe00c98281803260a0e00c982a180326060200c9806a803260c5600c9828880326127200c9822b8032608aa00c982298032608a200c98064803b6123e00ed80c1803b6025a00ed8399803b6094a00ed80db803b6038a00ed8218803b60f6e00ed83d5803b6018200ed81f1803b600d600ed8034803b60a5200ed818d803b6003e00ed80ba80c62019308e10064c143c0193040b0064c144c019304170064c22740193062d0064c14540193046b0064c150c019303010064c18ac019305110064c115c019304550064c114c019304510064c099c0193011f0064c113c0193019f0064c06c4019307d90064c1edc019307ab0064c10ac019303e30064c16fc019303f70064c0fe4019303190064c14a4019301750064c009c0635001384708004e113a0013828a8004e08d6001382448004e0652001384678004e0a820013827a8004e09ee0013827d8004e09fe001382818004e0a0e001382fb8004e11e20013828c8004e07ba001382898004e0a1e0013806a8004e12ae0013849c8004e05ae001382458004e125e0013814b8004e106a001380a38004e0552001384218004e058e0013823a8004e08b20013823e8004e05be0013801b8004e0a92001383a58004e0202001381648004e05aa0013824f8004e02ee001380e68004e0e62001383998245a000f049b0003c25cc000f05150003c1444000f04870003c1214000f04830003c1184000f045f0003c001c002700130064c032401db00ed00d0c0ac40343005b00d0c014c0343006500d0c0ce40343034b00d0c0e8c0343046f00d0c08140343025500d0c21640343025100d0c0a440343012900d0c20bc0343047f00d0c12040343065300d0c1d84034301ed00d0c07dc0343020100d0c07fc0343075300d0c1e540bb5012984ab804a609160129814a804a6001e07668076c25cc01db049b0076c001c01db00130076c032401db05130076c143c01db04890076c03b4025309430094c09bc0253026b0094c0ec4025303a30094c0f2c0253030d0094c04440253087d0094c145c025300df0094c0374025301490094c06bc025301c90094c1494025308f10094c24dc025303530094c03cc025303cf0094c06940253012b0094c04640fb500f3846e803ce0a2200f3828a803ce04aa00f380d4803ce091200f381e5803ce0a2e00f38292803ce11e200f38289803ce0a1e00f3822b803ce125e00f3848a803ce055200f3823d803ce101200f3815f803ce08b200f38357803ce0e62033c8076c235c01db08d30076c25cc01db049b0076c001c01db00130076c032401db05130076c143c01db00d50076c255c01db05150076c24e401db06750076c142401db05050076c115c01db04550076c114c01db04510076c06b401db00f30076c03b4025305750094c0c24025305770094c0d7c025303a90094c140c025304fb0094c105c025301990094c141c025304f70094c13d4025304f30094c04a4034302a100d0c00340343000500d0c00540343052900d0c0e6c0343026900d0c098c0343076b00d0c1db4034302bb00d0c19cc0343016d00d0c1624034303f700d0c00bc0343007f00d0c01d40343010500d0c247c0343065900d0c0114034302cf00d0c13140343077f00d0c071c034302d103974041603060105801880416025a010580828068610da07328094c235c025305750094c140c025305070094c144c025303a90094c0664025304170094c143c0253040d0094c0354025305110094c24e40253012900d0c01e4034301a10107c06e4041f00750107c1ccc041f091f0107c1964041f072f0107c1014041f00bd03e7404a611ae012982ba804a60a0601298283804a60a26012981d4804a6082e01298287804a6081a0129806a804a60a220129849c804a60076012980948083e0222020f81cd8083e04d2020f81078087e0e5e021f80df8087e03a2021f832c8087e080e021f82028087e0f5a021f805d81f3a041f05130107c105c041f050f0107c1034041f02d30107c1444041f02d10107c02f4041f00bf0107c17ec041f07ad0107c1964041f04030107c069c0f9d00ed8064803b601e600ed8287803b6081a00ed8169803b60a2600ed806a803b612ae00ed8288803b6082200ed843e803b601ba00ed8070803b601c600ed8072803b601ce00ed80d7803b6039200ed80768083e043e020f83978083e05a2020f805e8083e017e020f8107809c606de0271832c809c6059e027182fd809c604e207808107c0a84041f050f0107c1034041f02d30107c144c041f000d0107c0014041f00150107c083c056b0659015ac1014056b05fb015ac0b1c0fad021f84698087e0392021f80d78087e0a26021f82088087e0a1e021f806a8087e1272021f810f80ad60b0602b581b780ad609f602b580cc80ad600ea02b5827f80ad60e6602b5848f80ad60a0e0502810fc2374043f08d9010fc234c043f02a1010fc0724043f01af010fc03ac043f00e9010fc039c043f00e5010fc0384043f0513010fc1044043f050f010fc0354043f0957010fc1454043f0939010fc1224043f0487010fc1214043f0483010fc115c043f0455010fc114c043f0451010fc0034043f0005010fc0054043f020f010fc0664043f0075010fc1ccc043f091f010fc1abc043f0507010fc140c043f051d010fc13fc043f0269010fc098c043f04fb010fc1db4043f04f7010fc19cc043f04f5010fc05b4043f04f3010fc1624043f03f7010fc1b2c043f06d9010fc1b24043f0539010fc1af4043f0529010fc14ec043f0429010fc145c0a45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc9842880c6200e305130038c143c00e304870038c121400e304830038c04ac00e301190038c12cc00e308250038c06c400e3015f0038c058400e3084d0038c148c00e3053b029c4000e11c2000382878000e0816000380808000e0a26000380cc8000e082e0003844e8000e0c5a0003828a8000e08d6000384678000e0a820003827a8000e09ee0003827d8000e09fe000382818000e0a0e000382a18000e06020003806a8000e0c56000382888000e12720003822b8000e08aa000382298000e08a2000380648000e001600038001801c60a5200718076801c6123e007180c1801c6025a00718399801c6094a007180e0801c60386007180e2801c6038e00718218801c6113600718060801c60636) (ReplayFast.packedGroup 2 0xe000e000384b98000e0936000380098000e065a000383168000e059a000384678000e0a820003827a8000e09ee0003827d8000e09fe000382818000e0a0e000382fb8000e0912000381948000e0a2e000382888000e05be000380808000e00e20003800180326062e00c984c780326131600c9811b803260636))))
def a10 : List (Nat × Nat) := [(1,0x1c407f03e41c00c105182601200800388184060020), (3,0x3880fe07c83801460980400184060019), (9,0x3880fd07c83041700a304c02000fe07103080c0040018), (56,0xeac6ed0e203f81c00a304001fc0fa071030816c0a0020), (121,0x1c408e04601fa0f907802e014609f0380184040019), (130,0x8003f81e80c205702300f806e019), (148,0x1c407e83e41e20b8051828013e09d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b10007c003c01db09430076403f6056200fd8244803f6065200fd8467803f60a8200fd827a803f609ee00fd827d803f609fe00fd8281803f60a0e00fd82fb803f611e200fd828c803f605a600fd828a803f60a2200fd8235803f60c5a00fd844e803f60bea00fd842a803f604ba00fd8193803f6052e00fd8319803f6023e00fd807e805de13160177811b805de06360177842880c62023f0327008fc18b4023f0515008fc11ac023f0511008fc2654023f03e5008fc0c6c023f0851018c403f611c200fd818b803f60a2600fd8244803f6065200fd8467803f60a8200fd827a803f609ee00fd827d803f609fe00fd8281803f60a0e00fd82fb803f611e200fd828c803f605a600fd8158803f60a2a00fd8235803f610aa00fd8319803f6082e00fd814b803f60c5a00fd844e803f60bea00fd8193803f604ba00fd84ab803f60a2200fd8287803f6090e00fd8230803f608be00fd816f803f6020200fd802a803f600ba00fd818a803f60a9200fd8102803f604a200fd8417803f608fe00fd8240803f60ca600fd83d1803f6092e00fd83b0803f6054600fd8232803f6049a00fd8152803f60efe00fd8163803f601fa011f818c8047e0f1a011f80ae8047e07ee011f83268047e03f6011f80b180c8a01fb089d007ec18b401fb0515007ec11ac01fb0513007ec143c01fb00d5007ec144401fb0175007ec07c401fb031b007ec0c8401fb0165007ec01a40c41000384678000e000e000382a08000e09ea0003827b8000e09f60003827f8000e0a06000382838000e0bee000382448000e06520003828b8000e0a26000382878000e09360003806a8000e12e60003849c8000e090600038001803f6064e00fd8064803f6065a00fd820b803f6033200fd807e8047e063a011f843e8047e035e011f80e48047e00ea011f83998047e123e011f80958047e0c92011f832c8047e1266011f8226814e201fb00c9007ec0cb401fb08cf007ec150401fb04f5007ec13dc01fb04fb007ec13fc01fb0503007ec141c01fb0489007ec0ca401fb0517007ec144c01fb050f007ec035401fb0515007ec11ac01fb062d007ec227401fb029d007ec133c01fb025b007ec1a0401fb017b007ec0b7c01fb0243007ec0c6401fb031b007ec0c5c01fb067b007ec03d401fb00ef007ec0b0401fb012b007ec046401fb01bb007ec12cc01fb0269007ec03f4063d00f58289803d600fa00f58287803d6037e00f580e0803d6038600f58388819fa01df05130077c066401df050f0077c035401df09570077c24e401df07330077c0a2c01df091f0077c0b4401df02670077c1df401df01a70077c0b1c112900c984ab803260a2a00c98289803260a2200c982878032608be00c9822e8032608e200c9824580326125e00c9814a803260ece00c983c08032604d600c9814180326049600c9818b80326006e00c981408032604ea00c9813c8032604fe00c9842b803260ee600c9818c80326063a00c9818d80326082606788001c233c000700070001c1504000704f50001c13dc000704fb0001c13fc000705030001c141c000705f70001c1224000703290001c145c000705130001c143c0007049b0001c0354000709390001c120c000700030064c0c74019304110064c21f4019301af0064c0724019300c90077c0cb401df01990077c213401df00750077c1ccc01df05390077c247c01df012b0077c24cc0c9100c9828780326000600c9828980326000e00c9818e8032610fa00c980be80326093600c984b9803260a2a00c982888032608be00c98064803be01da00ef84a1803be058e00ef8137803be063e00ef807d803be0f7e00ef80b1803be02ca00ef8191803be063600ef81298197a01db05150076c25cc01db092f0076c0aa401db050f0076c144c01db00070076c0c7401db087d0076c072401db017d0076c039401db00e30076c102401db04110076c233c01db05410076c13d401db04f70076c13ec01db04ff0076c140c01db05070076c17dc01db04890076c0ca401db05170076c126c01db062b0076c144401db04870076c121401db04830076c117c01db045d0076c0c5c01db05ed0076c004c01db00ef0076c03d401db03230076c0c8401db00e90076c0c6401db03f70076c225401db08930076c16ec01db06ed0076c0c6c01db05230076c094c01db01f90076c14ec01db06650076c14e401db02cb030b403a603de05d28064c1454019309730064c24bc019302a90064c11c40193050f0064c000c019305130064c001c0193031d0064c21f40193017d0064c1024019304110064c233c019305410064c13d4019304f70064c13ec019304ff0064c140c019305070064c17dc019304890064c0ca4019305170064c126c019304870064c1214019304830064c11740193045b0064c0b7c019301010064c004c019303170064c263c019300c90074c0a8401d3078b0074c0b1c01d3049f0074c1efc01d3015f0074c058401d301650074c148c01d3031b0074c14ec01d302230074c14e401d3015b018c4032611c200c984b980326131e00c9816f803260a1e00c9828980326063a00c9843e8032602fa00c980748032601b600c9820480326059a00c982a180326060200c981698032601aa00c984ab803260c5600c9828a803260a2200c9822f8032608ae00c9822a8032608a600c98228803260f6e00c983d580326054a00c981518032607c600c98064803b60f0a00ed818c803b604a600ed841f803b6003e00ed8165803b60a5200ed83df803b607be00ed81f0803b6058e00ed8060803b605a206268064c117c0193045b0064c088c019307510064c0c6c019302c90064c05940f79001380e48004e02fa001383158004e090e001382428004e0906001382f68004e093e001383df8004e02be001380b08004e0a460013829d8004e0a72001381fd8004e087e05ba8001c0b34000700070001c126c000709730001c1454000705110001c11ac0007062d0001c004c0007032d0001c000c019309950064c0f940193031b0064c21440631) (ReplayFast.packedGroup 3 0x8e10001c144c0007050f0001c126c000700d50001c25cc000705150001c1444000708cf0001c11840007045f0001c001c000700030007c0ac4001f00fd0007c0c74001f04110007c21f4001f005f0007c015c001f01af0007c0724001f05490007c0c54001f046f0007c0814001f02550007c06a4001f02510007c0b54001f07330007c019c001f01290007c003c064d006784678019e0a820067827a8019e09ee0067827d8019e09fe006782818019e0a0e0067849c8019e0a16006782438019e065a006784178019e00ea0067823b81552001f08e10007c001c001f00030007c25cc001f049b0007c03f4001f031d0007c019c001f02df0007c015c001f03150007c233c001f005f0007c1524001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1650007c01a4001f030f0007c0f4c001f051b0007c0be4001f05190007c0404001f00110007c23c4001f05fd0007c17dc001f00270007c0094001f05070007c140c001f04ff0007c13ec001f04f70007c13d4001f04f30007c14a4001f03f30007c1b14001f00790007c06fc0195000781ca8001e05d2000780898001e02aa000780088264a0007) (ReplayFast.packedGroup 1 0x1f050f0007c1034001f05130007c0354001f05150007c1224001f04570007c1154001f04530007c1144001f00070007c18d4001f))))
def a11 : List (Nat × Nat) := [(1,0x1c407f03e41c00a304c02000c2030), (3,0x3880f805702a014609004001c40c203001700a4040019), (7,0x3880f805702a014609004001fc0e206101800a4040019), (9,0x1d58dda1c40a083f81f20e006002e014608003f81c40a003c01c00c0052014), (100,0x1c407e83e41e20b80518260040018), (116,0xfd06682b4146091), (119,0x3ab1abc38817e08003f81f20b805602a014608003f81f40c205a01800bc05a029), (122,0xe205fc07c03001780b4052011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40d00b1c144402c7045d00b1c116c02c7011300b1c058c032b019500d0c06e4034301cf00d0c209c034306bf00d0c0b1c034302a103c54065611ba01958089806560a1e019580bf80656090a0195824380656059a019583c9806560a260195806a806560a22019582448065609060195839780656032a01a180b28068600fa01a18318806860c1201a183e3806860dce01a18383806860a2e01a18096806860a4601a18357806860a7201a1829d806860e0201a180c681c0a032b051300cac104c032b050f00cac05fc032b00d500cac044c032b081500cac24e4032b067500cac1424032b050500cac1404032b045700cac1154032b045300cac1144032b030700cac0ba4032b059500cac0404032b04f700cac1c14032b04f500cac0514032b04f300cac05dc032b02a100cac0004032b000900cac23e4032b052900cac1ddc032b001b00cac01fc032b018500cac065c032b019500d0c0644034307b300d0c12d4034304a300d0c22cc034301b50262405de022601778287805de081a017784aa805de007601778096805de028604a280b1c234c02c7011300b1c143c02c7017f00b1c103402c7093900b1c162402c7037300b1c0b9c02c704fb00b1c040402c704ff00b1c140c02c7050700b1c019c02c701cb00b1c073c02c704a300b1c1f6402c707ed00b1c04ac02c7012d00b1c10bc123d012182428048609060121822e8048608b60121842f80486046e012183ad8048603d2075e804ac234c012b02cd004ac18b4012b050f004ac1034012b0513004ac0354012b0511004ac24e4012b0489004ac121c012b0485004ac120c012b000f004ac2654012b00ed004ac0254024305830090c0db40243036b0090c0d740243035b0090c13ec024301130090c145c024301650090c104c024304ff0090c18c4024305030090c141c024305f70090c019c024305390090c06e4024301c10090c070c024301cf0090c222c024306c30090c14ec024306ed02914025611ca00958289802560a1e0095806a80256091200958241802560242009581e9802560a36009581ca8025607020095828c8025602ca0095803e8025608260095833b802560cde009580ad8025601260095804a8058e12ee05368090c23540243050f0090c1034024305130090c0354024305150090c24e4024306750090c1424024305050090c1404024304890090c121c024304850090c120c024304570090c1154024304530090c11440243017f0090c044c024306350090c0554024300fd0090c0c1c024303930090c1654024305930090c0dcc024307770090c0034024300050090c145c024304f70090c13fc024304130090c0fdc024301890090c1bec024304f50090c140c024308930090c148c024304f30090c141c0243053b0090c14a4024305f70090c14e40243007f02f0403b6113a00ed8421803b60c5a00ed828a803b608d600ed8288803b608c200ed822f803b608b600ed822a803b608a200ed811d803b60c7200ed83a7803b604ba00ed80f5803b6052600ed8146803b6043200ed825c803b604a200ed8415803b608ee082c8007c2274001f062d0007c1454001f046b0007c143c001f040d0007c144c001f00d50007c1444001f09390007c19d4001f05090007c1414001f05010007c13f4001f08cf0007c13c4001f02b30007c117c001f045d0007c003c01db01750076c03b40243036d0090c0c0c0243036b0090c1614024302e50090c0d6c0243017f0090c044c024301010090c2054024307050090c0d940243056b0090c07ec024306650090c0b2c0243012100b1c072c02c701cd00b1c073c02c704a300b1c1f6402c707bd00b1c1c0402c7080d00b1c1fb402c7012b00b1c04b402c7042f00b1c05640b9101218469804860b060121827d8048609fe01218281804860a0e012184678048609e20121849c804860cea01218284804860a0a012182808048609fa012182c28048606da0121828780486020201218382804860ad60121827a8048609e601218289804860826012180898048602fe01218181804860c5a0121828a8048608d6012182068048601aa012182308048608be0121822b8048608aa012182298048608a201218397804860c960121825380486025a0121816a8048612aa0121848f8048604a201218000804860012012181fa80486040a012182948048606660121800d80486024204aa8076c234c01db08e50076c003c01db050f0076c103401db05130076c035401db05110076c122401db04830076c03b402c7050700b1c140c02c704ff00b1c13ec02c704f700b1c09ec02c7058900b1c13d402c7041300b1c13cc02c7013d00b1c0d3402c7010100b1c03f402c703d300b1c146c02c7051900b1c23c402c7011f00b1c085402c7019d00b1c04ac02c7072500b1c12ec02c7012900b1c0eb402c707c500b1c054402c701bf00b1c070402c70977029b404a608be0129822e804a60596012980b1804a612d20664808fc2394023f03f7008fc144c023f0413008fc120c023f0079008fc0224023f0977008fc1f44023f0151029b403f6022600fd80aa8264a01db08e10076c143c01db040d0076c144c01db00d50076c122401db04870076c121401db04830076c115c01db04550076c114c01db04510076c17dc01db093b0076c23c401db05170076c146401db051b0076c05fc01db01130076c055401db09930076c1ddc01db00110076c003401db00050076c062401db02dd0076c0b9c01db052b0076c104c01db03f70076c1bec01db007f0076c224c01db05e10076c148c01db053b029c4003e11a6000f82878003e081a000f849c8003e001e00ed82c1803b606da00ed8172803b606ba00ed827d803b602fe00ed8089803b6020200ed827f803b60a0600ed8283803b600ce00ed80e5803b6039e00ed8251803b60fb200ed83f6803b6025600ed8096803b6085e091e8033c059400cf050f0033c05fc00cf05130033c035400cf05150033c144400cf072f0033c129c00cf07c70033c031400cf012d0033c1c1c123d) (ReplayFast.packedGroup 3 0x47b00d0c124403430203024b40256059a0095844e802560c5a0095828880256090a009582418025608ba0095822d80256012a01a184c580686024201a180b180686128601a18120806860eb601a180f481d7a02c7051300b1c143c02c700d500b1c122402c7045700b1c115402c7045300b1c114402c7016300d0c0c3c034303d300d0c146c034302f900d0c0e540343038100d0c14640343010100d0c0594034308f100d0c2644034305f700d0c141c0343050300d0c13fc034304fb00d0c13dc034304f500d0c13cc0343019500d0c00040343000900d0c14a403430025034a4065608ae0195822a8065608a601958228806560f6e019583d580656004e0195801280656003e052880b1c143c02c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f700d8c0554036303f700d8c0814036304f500d8c1ddc0363025100d8c13cc0363018900d8c062c0363019100d8c0b54036307d700d8c1f44036306d900d8c01ac0363000d0294406b60a2a01ad8289806b60a1e01ad81b9806b60c6a035a80d0c14540343051100d0c12240343045700d0c0b84034302e300d0c24540343020500d0c20c40343) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x93900d8c19d40363050900d8c14140363050100d8c11840363045f00d8c115c0363045500d8c114c0363045100d8c0c1c0363059500d8c0d740363034900d8c0cdc0363) (ReplayFast.packedGroup 0 0xd8c144c0363041300d8c18b40363051500d8c11ac0363050f00d8c10340363))))))
def a12 : List (Nat × Nat) := [(7,0xe203f81f00c105c02a014609804802000fe07103080c0040019), (51,0xe046af0e205f813008003f81e40e206101800bc040019), (74,0x7101fc0fd07c03041700a304c02000fe07103080c0040019), (118,0xe203f41820b8056828c130091), (126,0xe203e015008003c81c40c20300148080032008), (143,0xe801c408c828c0e203801800b4052008), (144,0x3e01e00c105c02b41520a3), (148,0xf805f02bc14607f03c01c40de01e), (177,0x3880fe07c02e015c0ac054828c13009004001fc0e206102000c0040019), (187,0xe046af0e203e010007f03c81c40c205a0280080032008), (202,0x16002200a302800c005e02d0100048022008), (208,0x3880fd05f02e01460a00480078038010), (214,0x3880ae05602a014608003f81e40e202c), (216,0x1c406082b81500a304001e40ec07102c00f806002e0168078038019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45300d6c1144035b008900d6c0244035b018700d6c21d4035b070d00d6c2434035b052900d6c10140db90185822e8061610be0185811b80616117a018580908061604fa025a807bc18b401ef0511007bc066c13150095828780256081a009582898025601aa0095815980256012a00f780b1803de033600f780c2803de02fe00f78089803de01ee01ad80d8806b6035a01b5817b806d605ba01b5817d806d605d201b58173806d6082e01b580cc806d612a601b58223806d600d201b5803e806d607ee01b58391806d6039e01b580d9806d60bce01b5838a806d60e5e01b58399806d600ea05c880d8c143c0363017f00d8c144c036300d500d8c0dbc0363095300d8c073c036301b300d8c1cbc05e101858289806160a1e0185806a806160912018581e9806160a36018581b68061605f2018581ca8061607020185828c8061600220185833d8061600fa018582098061611e2018584448061600f2018580468061601260185806780616042a0185841b806160cfe018580ce8061602560185801580616098a0185821a812ca01ef08e1007bc058c01ef0299007bc135c01ef04ef007bc13b401ef04e9007bc066c01ef062d007bc227401ef0515007bc11ac01ef05f5007bc025401ef0451007bc114c01ef0755007bc143c01ef040d007bc144c01ef00d5007bc255c01ef062b007bc144401ef0485007bc118401ef045f007bc117401ef045b007bc115c01ef0455007bc05fc01ef0113007bc16a401ef04e5007bc138401ef00f700c2c0b74030b02e500c2c0ba4030b02e700c2c01a4030b007d00c2c104c030b03f700c2c168c030b05b700c2c16ac030b05b300c2c16c4030b05ad00c2c16d4030b05a500c2c137c030b04dd00c2c138c030b04db00c2c169c030b04d900c2c139c030b000d00c2c0014030b04eb00c2c14ac030b056500c2c261c030b024d00c2c173c030b02e300c2c15a4030b047500c2c085c030b003300c2c20ac0acd00f78469803de022600f78287803de02fe00f7816b803de081a00f78289803de01aa00f7849c803de0cea00f78284803de0a0a00f78280803de09fa00f78159803de08ae00f7822a803de08a600f78228803de035a00f782c1803de060600f781b5803de0b0a00f781ae803de06b600f7827d803de09ea00f78209803de09fe00f78279803de0a0600f78283803de036200f78000803de001200f78294803de00de00f78486803de080a00f780da803de0dba00f780e081cba00df001b0037c009400df05130037c104c00df007d0037c143c00df00d50037c061400df018b0037c063400df07b30037c1b7400df076f0037c1bcc00df08a30037c03dc00df03fd0037c01bc036f05c703f0406d60a2601b58209806d60a1e01b58206806d6080e01b58202806d6089601b5836e806d6123e01b5804481982036308d300d8c160c036304fb00d8c13fc0363050300d8c141c0363011300d8c143c0363017f00d8c10340363051300d8c03540363093900d8c25540363003100d8c04b40363073500d8c12f4036307dd00d8c061c036301b900d8c03c4036300f700d8c1ddc036307c700d8c0d940363036300d8c0b1c036302cb0400406b611aa01ad8089806b60a1e01ad8206806b60a2601ad806a806b60a2a01ad849c806b60cea01ad8284806b60a0a01ad8280806b608ae01ad822a806b608a601ad8228806b6002201ad84c4806b60f9601ad8044806b6030e01ad80dc806b6121a01ad8200806b6080a01ad83e7806b600d601ad8034806b6060e01ad82ca806b60b2601ad81b9806b609ee01ad827f806b60dba01ad827a806b60a0601ad8279806b60a0e01ad8294806b612aa01ad843a806b6018a073280cdc18b40337089d00cdc14540337046b00cdc17d40337048700cdc12140337046100cdc117c0337045d00cdc11540337045300cdc1be40337023300cdc193c0337092500cdc12fc0337021300cdc0844033708b500cdc0944033705cf00cdc11e4105d016384728058e11ba016382878058e081a016382898058e01aa016382448058e090e016382428058e0906016381e68058e07960163817a8058e06d2016380bf8058e02260163828b8058e0022016382928058e1312016384c98058e11e2016383e58058e029e016380a98058e030e016380dc8058e0a6e016384868058e0e5e0163829f8058e0896016380cd8058e0e6606ae804ac2274012b062d004ac1454012b046b004ac1444012b0487004ac1184012b045f004ac116c012b0455004ac1144012b0175004ac025402c705f500b1c08f402c7092700b1c18e402c7074f00b1c07cc02c7066300b1c083402c7020b00b1c12e402c7025100b1c125402c704770417402560a1e0095820680256079a0095817a8025606d2009581c8802560226009580088025600d2009584c4802560f96009583e780256030e0095820282432001f089d0007c18b4001f05150007c11ac001f00030007c126c001f09730007c1444001f02cd0007c0254001f07910007c0964001f08430007c0ac4001f000f00b1c262c02c7012100b140256113a00958316802560a2a0095804a806b6056201ad801e806b600b601ad8029806b600c601ad80d0806b601da01ad843b806b611ca01ad8288806b60c5a01ad8166806b6132a01ad828a806b608d601ad8289806b60a1e01ad806a806b6091201ad8243806b6090a01ad8241806b608c201ad822f806b6035a01b181e9806c60a3601b181b6806c6072a01b181c0806c6067e01b181aa806c60a3201b180b2806c600d201b1803e806c6082601b18102806c60cee01b18254806c604a201b180ad806c602b201b180e1806c605aa01b1829b806c60dee053e80d6c18b4035b089d00d6c1454035b046b00d6c0974035b085500d6c144c035b050f00d6c0354035b051100d6c1224035b046100d6c117c035b045700d6c05fc035b01ad00d8c06c4036b063500dac23b4036b033300dac2454036b020500dac0944036b084900dac0a3c036b047b00dac194c036b049100dac07fc0ec1) (ReplayFast.packedGroup 3 0x7648037c143c00df040d0037c144c00df00d50037c0acc00df04890037c117400df045b0037c115c00df04550037c114c00df04510037c0f3400df03cb0037c0c3400df02f50037c0e4400df037d0037c05fc00df01130037c145c00df05250037c23c400df05f70037c141c00df05030037c13fc00df04fb0037c13dc00df04f50037c13cc00df01ad0037c06d400df02a10037c000400df00090037c1e2c00df05290037c0b1c00df07770037c073c00df01b30037c01bc036f072f00dbc0b5c034901b58089806d60a1e01b580bf806d6081a01b58289806d601aa01b58288806d60d7e01b5810a806d6039e072e80d6c144c035b041300d6c01f4035b050f00d6c0354035b045700d6c1154035b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ad8289806b601aa01ad8023806b6009201ad80c3806b6037201ad84a9806b60e5e01ad848380d02012b0513004ac1444012b050f004ac0e0c012b0335004ac22dc068d006f844e801be0c5a006f828a801be08d6006f822e801be08b6006f8229801be08a2006f804a801be01ee006f80c2801be00de01ad8121806b60eba01ad83af806b604da) (ReplayFast.packedGroup 0 0x1ad8287806b602fe))))
def a13 : List (Nat × Nat) := [(7,0x7101fc0e0060828c1300800388184060019), (55,0x7101fc0f806082e014609804802000fe07003080c0040019), (74,0x7101fc0fc056028c13c09c03f8184058020), (123,0x1c407f03e01820b805782a4146090), (177,0x1c407c03c01500a304802000fe07003080c0040019), (194,0xf806082f81780b805682a4146040), (205,0x1c407f03e01e20c105c02bc146090), (214,0x1c408c83f014609e04e02000fe0790308160070020), (216,0xe203f01580a805182000fe0790308160070028)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21181d48084605aa091080a1c235c028701ff00a1c15d40287050300a1c141c0287093900a1c19d40287050900a1c14140287057700a1c13ec0287011300a1c143c0287017f00a1c10340287095700a1c114c0287045100a1c1d540287035f00a1c09ec0287099300a1c2554028701b500a1c0b1c028708fb00a1c00c40287012d00a1c21ac028701430108c0e6c042307dd0108c0aec042302bd03b5407fe022601ff8287807fe081a01ff8289807fe01aa01ff8288807fe127201ff822e807fe08b601ff8208807fe10fa01ff8360807fe01ba01ff80c9807fe0bb201ff84b2807fe0d7e01ff8163807fe0a0e01ff8150807fe0a0601ff83c5807fe09fe01ff827d809ea02c7050f00b1c103402c7051300b1c035402c7051500b1c144402c7045d00b1c116c02c703cd00b1c0bd402c7016300ffc0e8c03ff011300ffc191c03ff094500ffc176403ff02a100ffc0b1c0f1501778287805de081a01778289805de01aa0177828a805de0a2201778244805de02ee01ff81e9807fe0a3601ff817c807fe074e01ff828c807fe0c8e01ff8080807fe11e201ff806e807fe01c201ff80a4807fe02fa01ff80e4807fe03de01ff80ff8084604aa02118124808460496021184b680d5203ff08dd00ffc122403ff03d300ffc146c03ff051900ffc23c403ff051300ffc143c03ff00d500ffc144403ff01ff0108c25740423010b0108c1abc0423019d0108c04ac0423072f0108c1d04042300bf0108c0594042308910108c04a4072901ff8244807fe07a601ff828d807fe0a3201ff8478807fe0a1e01ff822e807fe08b601ff849a807fe0fb201ff83ee807fe086601ff810a807fe054201ff83c5807fe058e01ff83df807fe02ca01ff809480e5203df08d300f7c17dc03df050700f7c140c03df04ff00f7c13ec03df051500f7c144c03df050f00f7c035403df040d00f7c191c03df01c900f7c037403df041100f7c144403df027b00f7c160c03df021500f7c032c03df072f00f7c100c03df00bd0411405de11ae01778289805de0a1e0177806a805de0a2a01778288805de12720177833a805de0a1201778282805de119e01778278805de08be017780bf805de02260177840a805de00de017782ba805de0aee01778175805de073e01778281805de09f601778080805de0a0e0177827b805de0e0a017782b5805de038a017780bb807be054201ef847c807be0eee01ef80e7807be032e01ef8033807be0f7e01ef81c3807be059601ef80fd807be04aa083e80bbc044c02ef050f00bbc103402ef017700f7c107c12a901c5849c807160cea01c58284807160a0a01c582bb8071609f601c581af8071604f600fc8037c044c00df050f0037c103400df05130037c035400df05110037c24e400df04110037c21f400df09810037c1b0400df09650037c13ec00df05070037c140c09fd000f80018003e12e6000f828a8003e0a22000f82448003e08c2000f822f8003e08ae000f82358003e0c5a000f844e8003e001e006f803780716056201c5802d8071600a601c58021807160bea01c5842a8071604ba01c583c880716067a01c581a980716040a01c5848a8071604a201c5842480716051e01c5823d807160ca601c582488071603fe07608037c003c00df089d0037c18b400df050f0037c103400df00030037c126c00df09730037c145400df04850037c120c00df045d0037c116c00df006f00e2c210c038b01c500f7c21dc03df024100f7c250c03df084500f7c086403df075f00f7c0a8403df01e700f7c1d6c03df029900f7c083c03df011300f7c06b403df07b100f7c220c03df03f101984071611ca01c584b980716093601c5800180716001e01c5803780716038e01c5844e80716108601c58316807160a2a01c58235807160a1e01c58206807160a2601c5806a807160c5601c5824380716090a01c582418071608be01c5822d8071603de01c582fa80716048e01c5814c80716043201c5810e8071603f201c581078071602fe01c5808980716038a0211810080846035a021180b48084602ce021181648084603e2021183a780846012a021180d8808460826021181fb8084600d2021182f3808460a6e0211829f80846125a021182238084612a6021182e080846031e0211801980302041f05130107c1444041f050f0107c0f5c041f033f0107c22dc06a90201828780806081a0201808980806035a020180d98080606ae0201844680d020367051300d9c143c0367041700d9c111c036706b900d9c06cc12a501f98289807e60a2201f98287807e6072e01f981a4807e6116e033680f8c143c03e3088300f8c06d4068901ef8472807be12e601ef824d807be000601ef8007807be00de01ef80e3807be113a01ef8421807be0c5a01ef828a807be08d601ef8287807be081a01ef8289807be01aa01ef84ab807be0c5601ef8244807be090e01ef8242807be090601ef8230807be08be01ef822e807be08b601ef822b807be08aa01ef8229807be08a201ef81e6807be079601ef8186807be0eb201ef81b4807be0f2601ef81c8807be0f2201ef80bf807be022601ef828b807be00d201ef8076807be0a4a01ef82f3807be06fa01ef8478807be0a6e01ef8209807be07ee01ef803e807be0bee01ef8283807be0a0601ef827f807be09f601ef827b807be09ea01ef8279807be03da01ef8006807be000a01ef8294807be130e01ef81a9807be043201ef82c0807be0b4a01ef82d6807be0b6601ef82db807be09c201ef8272807be0b5201ef8274807be0b4201ef82bf807be029e01ef80b3814fa03db050f00f6c2624111101c7844e8071e0c5a01c7828a8071e08d601c782898071e0a2201c782878071e08be01c7822e8071e046201c784ca8071e0e5201c7842b8071e0ee601c7849f8071e059601c780e28071e07ae01c7819f8071e116e035480e2c143c038b040d00e2c144c038b00d500e2c05fc038b011300e2c06dc038b01cf00e2c1c24038b095301ab406de0dae01b783e3806de0262035680dac26240f95) (ReplayFast.packedGroup 3 0x21182338084604aa0211810280846049e021181288084604060211841780846091e047a80ffc234c03ff045d00ffc116c03ff02a100ffc22bc0ebd01b98289806e60a1e01b9806a806e60a2201b9810a806e60f3a01b9805f81cba028708d300a1c05dc0287016300a1c24e40287067500a1c14240287050500a1c11740287045b00a1c07fc0287057700a1c0bac028704fb00a1c050c0373018700dcc0a84037308af03af4061e11ae018782ba8061e0a06018782838061e0226018782878061e02fe018782068061e0a260187806a8061e0a2a0187849c8061e12aa018780188061e025a0187839a8061e097a018783ed8061e030e01b980dc808460586021184868084612a60211839980846059e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3581e9800d60a360035817c800d6074e0035828c800d60c8e00358478800d601ba00358070800d60392003582fb800d603de00358283800d60a060035827f800d609f60035827b800d609ea003580ff800d6042a00358065800d6037200358160800d60e5e00358154800d607e20035801a8084605a2021182a2808461122021182378084606aa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x35824d800d601aa003584b9800d60a2a00358288800d6119e00358244800d6090e00358230800d608be0035822e800d608b60035822b800d602ee003580b1800d60286) (ReplayFast.packedGroup 0 0xd6001e00358287800d6081a00358001800d60a26))))))
def a14 : List (Nat × Nat) := [(7,0x3880fe07003041460980400184060019), (26,0x7101fc0e0051826012008003080c0040019), (55,0x7101f00c005c028c13008003f81e40e206102080c0040019), (195,0x3880f807883801800a304001fc0f20610200080032008), (217,0x1c407e02000fe07d03c81b00b0038), (218,0x7102300f804001e40b00300148080032008), (219,0xbf03f81f80a304f02000fe076037018407c03b), (220,0x1bb038817e08c02000fe06102c0080032008), (226,0x3880f806002a014609004001e40e206102000c0040019), (227,0x3880fe07c03041700af051826012208003f8184040019), (246,0xe203e010007902c00c005e02d0148080032008), (248,0x1c408c03e01500a304f02000f20580180080032008), (252,0x7101fc0fc057028c13c09c03f818405c020), (255,0x2fc03c41700a90518064022009), (256,0x1c407e028c13c09c04c02000fe0790360184040019), (263,0x7101fc0fc07c028c13c09c03f81e00c2020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6dd0005c056c0017000b03684003e0006000f82898003e0a1e000f824d8003e01aa000f84b98003e0a2a000f82888003e08c2000f822f8003e08aa000f82298003e08a2000f8007800ce006600358158800d6007a0035802d800d600a600358032800d600c60035819c800d606960035824e800d605d600358237800d6040a0035812a800d602fe00358128800d605aa00358148800d606ea0035801a8019e1286006781638019e0eee006780e78019e0942006782688019e058a006781cf8019e03ee0760801ac235c006b0575001ac140c006b0507001ac17dc006b0489001ac0e94006b0517001ac143c006b0451001ac1154006b0453001ac1274006b017f001ac1034006b0513001ac0354006b0483001ac0d7c006b006f001ac0e8c006b00cb001ac0e1c006b0069001ac01f4006b05e7001ac14e4006b0163001ac19bc006b01c303f5400ce11a600338007800ce00060033824d800ce12e600338289800ce0a1e00338244800ce08ba0033822d800ce006a003380198019e07a60067828d8019e074e0067828c8019e10fa006784788019e01ba006780728019e01ce006780e48019e0bee006782838019e0a060067827f8019e09f6006780338020e0b06008384a18020e0106009181e680246048a00918136802460ebe009181d980246054200918088806e2010708d30041c2354010708e50041c250c010708f10041c17dc010705070041c140c010704ff0041c13ec010705130041c143c010700d50041c1444010704870041c1214010704830041c11740107045b0041c0b340107075b0041c079c0107084f0041c1ea4010705890041c164c010706050041c222c010706e90041c14fc0a6d0067846e8019e11ca0067846a8019e0912006780018019e0066006781e98019e0a360067828c8019e11e2006782fb8019e0a0e006782818019e09fe006782878019e001e006782898019e074e0067843e8019e0392006780738019e01ca006780718019e01c20067806e8019e08220067801a8019e081a0067824d8019e01aa006783158019e0a2a006782888019e090e006782428019e0906006780338020e079a008380418024612ba00918085802460d5e0091839780246017a0091805f802460302009184b08024611220091829b8024606aa0091829f8024604aa0091842c802460dc205928041c2354010704890041c0f4c0107051b0041c1464010708f10041c17dc010705070041c140c010704ff0041c13ec010704f70041c13d4010704f30041c143c010705130041c0e9c0107087d0041c0724010700eb0041c0394010700dd0041c037c010704110041c0c3c0107040d0041c0354010705150041c1444010708cf0041c115c010704550041c114c010704510041c24d4010701b90041c0d540107000d0041c0014010702550041c2164010705290041c164c010700690041c020c012306910048c22cc012303e30048c1314012308b10048c20dc012301990048c1514012303810048c0f5c0123046f0048c08fc124d0067846e8019e11ca006782448019e07a60067828d8019e0a32006784788019e0a1e006782068019e0a260067806a8019e0a22006782438019e090a006782418019e00ce009184ae8024602160091835780246033a00918095802460e5e0091830e802460e820091805e8024602be00918442802460a7e05368033c234c00cf08e50033c122400cf03d30033c146c00cf05190033c23c400cf05f70033c141c00cf05030033c13fc00cf04fb0033c13dc00cf04f50033c13cc00cf05130033c104400cf030f0033c143c00cf00d50033c120c00cf04570033c115400cf04530033c114400cf09350033c06e400cf03550033c003400cf00050033c14a400cf089b0033c0e5400cf09790033c162400cf007f0033c25dc00cf061b029b400ce11ae0033801a800ce001e00338287800ce081a00338001800ce0a260033824d800ce01aa003384b9800ce0a220033849c800ce0cea00338284800ce0a0a00338244800ce09060033822b800ce08aa00338229800ce08a2003380bf800ce0066006782ba8019e0612006781d28019e0aee006782818019e0a2e0067827d8019e0a0e0067827b8019e0bee0067827a8019e09e600678033802460746009180c38024605420091848980246128e009181af80246001a00918002802460a520091806580246070e00918034802460bce0091829c8024602c600918401802460122014380e18050a02c7048700b1c121402c7016900b1c059c02c70523029d4050e0226014382878050e02fe014382068050e0a260143806a8050e1272014382438050e090a014383978050e0286016384868058e031a016384a48058e10060163829d8058e02ce052280a1c101c0287044b00a1c2024123d00cb82878032e02fe00cb82898032e01aa00cb828a8032e0a2200cb822f8032e08ba00cb81298032e10b200cb811a8032e069600cb83b98032e026200cb83848032e059607c68033c235c00cf00330033c15d400cf05030033c141c00cf01130033c143c00cf017f0033c144400cf09390033c121400cf04830033c116c00cf02cd0033c01bc00cf09430033c0b1c00cf075b0033c07a400cf07770033c1ea400cf01cf0033c019c070d006f8287801be02fe006f828a801be0a26006f81af801be0c6a006f80aa801be070e006f83bb801be032e006f80c4801be031604228019c234c006708d50019c044c0067050f0019c05fc0067040d0019c144c006700d50019c18ac006705150019c1444006709390019c233c006704f10019c0acc006704890019c10440067087d0019c01bc006706450019c207c006706c10019c0374006701930019c0724006705d90019c0fb4006700310019c2594006706c30019c1afc0067090d0019c1cbc006702c70019c141c006709590019c00cc019704430065c1124019709430065c140c019705170065c13fc0197090f0065c13ec019704f70065c160c0197056b0065c053c019702550065c2164019705c90065c1b840b25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb818b8002e113a000b83168002e0a2a000b82358002e119e000b82a08002e09ea000b827b8002e09f6000b827f8002e0a06000b82838002e0bee000b82878002e0656000b80bf8002e081e000b82448002e0652000b828b8002e0602000b82898002e01aa000b82888002e1272000b81598002e090e000b82428002e0906000b831a8002e02aa000b80808002e0636000b80ba8002e0632000b8005800ce0eee00338406800ce112e00338084800ce0a720033848f800ce0256003382f8800ce02be003380b0800ce0a46053a8005c0fdc001705130005c104c001701550005c143c0017017f0005c103c001700d50005c065c001701890005c062c001706fb0005c23a4001707d10005c1f5c0017) (ReplayFast.packedGroup 2 0x9e08ae0027822a8009e08a6002782288009e037e002780e18009e0d8a002784018009e0fbe00278013814a2006701630019c143c0067017f0019c144c006700d50019c1454006704870019c1214006706e70019c1fac006705230019c03140067053b0019c19bc0067014f0019c06340eed))))
def a15 : List (Nat × Nat) := [(5,0x7101fc0f806082e01500a304c02000fe07103080c0030011), (7,0x1c407f03801460980400184060019), (19,0x5800bf82a014606e01f00e006002f0148098024011), (25,0x75638b87102fc0fe05182000fe07902c00c005e029), (101,0x1c4078830015e0a304c024410007f03c8184080019), (177,0xeac71705181fc0de02f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb80018002e05b2000b84b98002e12ae000b828a8002e0a26000b80058003e0756000f80688003e0822000f84b78003e00ca000f806c8003e120a000f80f28003e01ba000f80718003e07b6000f81e88003e0916000f84978003e0ece000f81548003e10b6000f81638003e04d6000f81db8003e019a000f800a80dc2001704890005c0f540017050d0005c1464001708f10005c17dc001705070005c140c001704ff0005c13ec001704f70005c13d4001704f30005c0c4c001702d90005c14540017046b0005c18b40017089d0005c0964001708430005c096c001702b10005c0bf40017000b0007c0f64001f000f001ac20e4006b003d001ac08dc006b0427001ac0e64006b03d1001ac0e14006b0991001ac040c0329000f80058003e07b2000f844e8003e05b2000f84218003e05fa000f83168003e0a2a000f82358003e04b2000f81588003e0912000f81ea8003e0a1a000f828c8003e11e2000f82fb8003e0a0e000f82818003e09fe000f827d8003e09ee000f827a8003e09e6000f81898003e0a26000f82878003e08ae000f822a8003e08a6000f82288003e06e2000f813d8003e001e003581e8800d602f600358340800d60732003581c2800d601a60035803e800d6111200358209800d607ee0035803b800d6011a0035836e800d6032a0035841b800d610ea00358294800d60126003580158195a001f04890007c0f54001f050d0007c1464001f08f10007c17dc001f05070007c140c001f04ff0007c13ec001f089d0007c0b64001f08430007c09ec001f03710007c002c001f03d90007c0bf4001f062d0007c1454001f046b0007c0964001f02b10007c13dc001f04f50007c13cc001f03130007c143c001f040d0007c255c001f04570007c1154001f04530007c1144001f01e10007c040c001f03db0007c24bc001f08350007c0aa4001f02c70007c260c001f003f0007c01e4001f04c90007c1eac001f07d10007c2174001f03e30007c0fe40a51000b84698002e113a000b816c8002e1086000b817e8002e0c5a000b828a8002e08d6000b812c8002e0562000b812d8002e0912000b81ea8002e0a1a000b828c8002e11e2000b82fb8002e0a0e000b82818002e09fe000b827d8002e09ee000b827a8002e09e6000b81898002e0a1e000b82068002e0a26000b822e8002e08b6000b822b8002e08aa000b82298002e08a2000b81698002e0226000b80f18002e07a2000b80cd8002e0486000b83408002e115e000b81cc8002e06e2000b81c28002e01a6000b80348002e00fa000b84448002e07ee000b82098002e102e000b83868002e011a000b836e8002e10ea05288001c2384000705150001c144c000705110001c143c000709390001c233c000704610001c117c0007049b0001c0354000700030005c003c001705410005c0cac001704f50005c103c0017017f0005c13dc001704fb0005c13fc001705030005c141c0017000b001ac0c74006b087d001ac0524006b0193001ac0724006b072f001ac00d400ab005f002ac015c00ab0549002ac0c5400ab046f002ac081400ab0255002ac094400ab02d5002ac128400ab0733002ac04fc00ab091f002ac112c0fd900358289800d60a1e00358195800d602fe0035806a800d60e5e0035818e800d6119e003582a0800d609ea0035827b800d609f60035827f800d60a0600358283800d6081e0035828a800d61272003584af800d60fda00358481800d6059e00358225800d6065a0035848f800d608e200358096800d60e66003583ed800d605aa00358161823ca001708e10005c233c0017000f0005c1504001704f50005c13dc001704fb0005c13fc001705030005c141c001705f70005c1224001703290005c145c001700030005c0cac0017049b0005c25cc001705150005c1444001709390005c142c0017046b0005c18b40017089d0005c020c001702df0005c002c006b0067001ac0154006b005d001ac03dc006b0185001ac00f4006b02b1001ac0c54006b0549001ac0c6c006b0319001ac0c9c006b0855001ac0814006b00350048c1e44012308310048c2574012301090048c1554012304910048c080c092d0083844e8020e0c5a0083828a8020e08d6008382878020e0656008380bf8020e0a26008382428020e09060083822e8020e08b6008384218020e0106009181938024600de00918120802461286009183af8024603d2075a8041c2384010708cf0041c17d4010702990041c08640107021d0041c0cb4010703150041c22ec0a91006f818b801be0c5a006f828a801be0a26006f8288801be0a1e006f8166801be0c6a006f84ca80c6a00cf089d0033c18b400cf05150033c11ac00cf08cf0033c003c00cf05410033c13d400cf04f70033c13ec00cf04ff0033c140c00cf05070033c17dc00cf050f0033c126c00cf00030033c0cac00cf017f0033c122400cf03290033c145c00cf05130033c035400cf09730033c144400cf09390033c0b7c00cf000b0033c03dc00cf01850033c0c6c00cf03190033c104c00cf007d0033c00f400cf03270033c059400cf01010033c00d400cf095d0033c042400cf091f0033c067400cf012b0033c1cbc00cf06150033c072c00cf04350259400f608ba003d822d800f608a6003d8228800f60486003d83ae800f60ebe003d813681d92006b0513001ac01f4006b050f001ac05fc006b00d5001ac121c006b0485001ac120c006b0165001ac0404006b0631001ac14e4006b0033001ac14ec006b0523001ac1b9c006b0159001ac07340f7900338380800ce031a07028005c2384001702df0005c233c001705410005c13d4001704f70005c13ec001704ff0005c140c001705070005c17dc0017050f0005c0cac0017017f0005c103c001704890005c0ca4001705170005c150c001703010005c144c001700d50005c24e4001704830005c0c5c0017000b0019c0c9c0067019b0019c0c6c006700690019c179c006705390019c058c006700270019c1cbc006707c70019c00cc006b012d001ac0424123d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f70014c01e4005305070014c0854005302c10014c06ec00530029001fc09a4007f0111028e400a606de00298008800a6102e002983dd800a60052003f83d8800fe06ae003f81f8800fe042e0340801ac1454006b046b001ac255c006b0511001ac122c006b092f001ac20d4006b0781001ac0a04006b0283001b4003e0a2a000f82358003e0c5a000f80218003e0a1e000f82068003e12ae000f817a8003e079e000f81b48003e125e000f841a8003e0022000f81548003e058e000f8007800d600f60035803c800d601e6003583d6800d6005a03528007c18b4001f05150007c11ac001f05110007c143c001f07d10007c1de4001f03f70007c01a4001f037d0007c05d40721000b82878002e081a) (ReplayFast.packedGroup 2 0x7c2364001f08430007c1454001f046b0007c18b4001f00430007c096c001f02590007c143c001f040d0007c144c001f000f0014c05ec005306810014c00d4005302fb0014c0dbc0053092d0014c0e5c005303830014c0044005308f10014c01a40053007d0014c22240053))))
def a16 : List (Nat × Nat) := [(1,0xe203f81c00a304c02000c2030), (5,0x1c407f038014609803f0184060019), (7,0x7102000fe07c83041700a805181f00e006102000f8060019), (25,0x2b8100079038819c0b003e01b80c005e02a), (26,0x1c408003f41f20f106082e01620a3), (30,0x3c41820b8054828c130090), (55,0xe203f81820a8051826012208003f81e40e2018), (65,0xe203f81f00c105c028c13009104001fc0c2018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed812e803b6056200ed8287803b6081a00ed822f803b608b600ed8076806c610ae01b18105806c6043201b1810e806c6041e01b180fc806c6040201b18089806c6059201b183a7806c6012a01b1804b806c2041705150105c11ac0417050f0105c1034041702b90105c02b4041701c70105c07a40417036d0105c044c036101e98050807a6012e02e680e3c18b4038f051500e3c11ac038f051100e3c121c038f046100e3c117c038f045b00e3c1154038f045100e3c18e4038f074f00e3c07cc038f066300e3c0834038f020b00e3c12e4038f025100e3c1254038f04770417402b60a1e00ad8206802b6057200ad849c802b60cea00ad8284802b60a0a00ad8280802b608be00ad822d802b6072a00ad8174802b60b2a00ad81ae802b6072e00ad8089802b6015a01c780d98071e029e01c7816481d3a01db00d10076c18b401db02b90076c145401db046b0076c227401db09730076c096c01db07910076c0da401db03910076c028401db00970076c0bd401db00ed01be405060c5a0141844e805060a2a014182358050604ba01418158805060a22014180e380506033609848068c18b401a302b90068c145401a3046b0068c227401a309730068c096c01a305110068c0b3401a307910068c261401a300b90068c02a401a300ed0057c02bc01a300a30068c027406b500af81ae802be015e0372805cc121401730483005cc11740173045b005cc1d740173075f005cc07a40eb500a9805c802a6015200d1805180b92017302e9005cc02e406b9009b83168026e0006009b815c8026e0a2a009b82358026e113a009b84b98026e04b6009b82888026e053a009b814b8026e130a009b84808026e01a2009b81c88026e06fa009b804b8026e0136014181b480506028202f48068c145401a3062d0068c000c01a302b90068c11ac01a3089d0068c25cc01a3025b0068c0a7401a302970068c240401a305110068c261401a3025d0068c0ac401a3000b0068c0bfc01a3098f006840bfe056202ff810c80bfe043a02ff80fc80bfe013a00948068c034405ff00a9017fc028c05ff009d017f40346084a03728005c143c0017040d0005c000c001702b90005c25cc001705130005c14440017045d0005c116c0017000b0068c0eac01a300d101bbc104406ef006501bbc035c06ef00dd01bbc038406ef00eb01bbc064c06ef01af01bbc0ddc06ff03d901bfc25c406ff011301bfc1afc06ff02a103af40dde06d6037781e880dde05720377828a80dde0a220377848c80dde06e20377805a80dde013e037784be80dde05fa037781cc80dde06b2037781298216206d702b901b5c145406d7051101b5c0b3406d700a701b5c0e6406d7025301ff40d96115e08d281b0c22b411a5034d845582352069308bf03a440ca6117e07388190c1cdc11b10313846381a92062308bf035140c3e117e06a68186c2364061b06b1046d40c260d5e08dc8183c1aac11a5030183778237205e308bf035440b0e117e0698815dc1a1411a502b5845f81a5a052708bf034140a3e117e068e8146c22fc0d19028b845f81a7a04ff08bf034e409f6117e066a8139c22fc0cd90271831f8235a04d3063d046e409260c4a08e48123c188c11b90245845f818ba047f0637046e408f60bf208d2810fc22fc0d35021384648167a0423059d046a407de0abe08e480f7c14dc11c901e784708151a03c708e102a1407861196058c80e6c232c0b0d01cb84648166a032f08c902cb40636118e057880c5c231c0ae5018184628148202ef08c302a7405a61186053080b3c14b411b5014f82c48234a028705830469404fe0a9608dc8096c14cc11b9012b845f81572021708bf029a404260aea08d68081c15c411ad010182cc8235201ef0593046a403ce0a3a08d8806cc14f411cd00d38466815ba019b08e10295402f60ab208de8048c23040aad006d84708152200cf08cb02c84017e0b1e08d2802ec158c11c90055845f81582008708c302a9400fe0aa208da8014c231c0af9000f82bd8235a001700030005c0ae4001709730005c14540017046b0005c18b40017089d0005c096c0017000b0007c0f64001f01130007c003c005303d10014c1c74005302fd0014c066c0053003d0014c0e64005300a101b84003e0c5a000f815c8003e0a2a000f82358003e113a000f84b98003e04b6000f80058003e0a22000f81668003e130a000f83c88003e0732000f80548003e013a000f817e8003e01da03848005c18b4001702b90005c1454001705110005c0a74001702970005c0f44001709850005c2404001703990005c02740709000384b98000e0a2a000380018002e05b2000b80058003e065e000f80ef8003e03b2000f80ea8003e03b6000f818e8003e0656000f81968003e064e000f82358003e0c5a000f801a8096a001700030005c0b64001709730005c255c001705150005c144c001705110005c143c0017045f0005c1174001704550005c114c001704510005c002c001f00d50007c077c001f01d90007c0754001f01db0007c003c0053049d0014c0ea4005303a30014c11c40053048b0014c24bc005307670014c1e04005302c70014c09ac005302830014c092c0053035f0014c00dc005302730014c0a04005302750014c09e40053039d0014c1dcc005303750014c0e1c005304130014c22540053007d0014c02341141000f82878003e081a000f82898003e0912000f822b8003e08aa000f82298003e08a2000f84218003e001e00298187800a607a60029828d800a607ae002981e6800a605f20029828c800a60df200298340800a6007a00298478800a6072a002981c0800a606da002982fb800a600d20029803e800a60826002981fb800a6002200298283800a60f9e00298281800a6011a00298049800a609fe0029836e800a610ea00298386800a609f600298294800a609ee0029827a813ca001f08430007c1454001f046b0007c18b4001f00430007c096c001f000f0014c20e40053003d0014c08dc005303910014c0bd4005303cf0014c01b406f9) (ReplayFast.packedGroup 3 0xb781c3802de016e035c8076c0ae401db098f0076c02a401db03910076c0e8c01db009f01b44026e0a2a009b82888026e04a603fe8043c002c010f050f0043c1034010f00030043c0ae4010f09730043c18ac010f05150043c144c010f045d0043c116c010f046b0043c18b4010f089d0043c0974010f02b10043c026c010f00ed0043c0614010f075d0043c1d7c010f00b90043c0b1c010f02a10043c215c010f003d0043c0864010f021d0043c083c010f02010043c0254010f017f0043c044c010f04130043c021c0283077700a0c06b40283073f00a0c17040283088300a0c0fc4066100ed84b9803b6000600ed815c803b6001600ed804d803b6028200ed8316803b6113a00ed828a803b608d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3910059c1654016703870059c03dc016703890059c02cc022f0411008bc0194022f00d7008bc13fc022f0111008bc03ec022f014f008bc0374022f0149008bc140c022f07d9008bc11b4022f084b008bc1cd4022f0507008bc14bc022f0117008ec0474123d00b7805b805060146014181d180506013e03688051c029c014700a301af402de0722) (ReplayFast.packedGroup 1 0x59c02dc0167050f0059c1034016705150059c144c016709390059c19d4016705090059c1414016705010059c117c0167))))
def a17 : List (Nat × Nat) := [(1,0x7101fc0e005182600c2030), (5,0x1c407f038014609804001f80c2019), (7,0x65e06002e808003a), (20,0x63506002e808003a), (31,0x6b0067033009c04c), (33,0x687067033009c04c), (42,0x6d907003680c005a), (46,0x71607203800c8060), (47,0x5fa05602a0058028), (51,0x5d105602a0058028), (54,0x57f04e0260038018), (67,0x1c407f03801820a304c02000c2019), (72,0x6b106b03500ac054), (77,0x3880fe07802c015e0a3), (81,0x1800a805181c406202f), (84,0x15c0a805182400e2031), (86,0x3880fc07c02f015c0a8051824010007f03080c405c019), (87,0x15c0ac054028c0e2031), (89,0x3880f0064030015c0a304882000c203e01880b8032008), (91,0x1e00c005702a0146031), (92,0x1f00f005c02c01520a3), (94,0x6ec06d03580b4056), (102,0x1240900450218108012008002800c004), (104,0x1c407f03e01c00c105182600e2031), (105,0x5a9051027804401e), (108,0x73e07503980d4066), (118,0xf907803001700ae0518260120031), (121,0x1a18190048), (123,0x18d015c02e), (128,0x18d016c036), (129,0x197017403a), (132,0x1970180040), (133,0x1b6c1b405a), (149,0x1b6c1c0060), (150,0x1b081a8054), (159,0x1ab819c04e), (161,0x17e0150028), (167,0x17e015802c), (179,0x1ab819804c), (180,0x1a2419804c), (187,0x1a2419c04e), (192,0x197c190048), (197,0x18dc17403a), (198,0x18dc180040), (203,0x17ec15c02e), (227,0x3880fe07e03e01820b0056828c142090), (229,0x17ec16c036), (230,0x174c150028), (240,0x174c15802c), (241,0x1604130018), (243,0x160413801c), (244,0x1580a304800c405e029), (247,0x1c501c8064), (251,0x1c501c0060), (264,0x63605b02b806c02e), (265,0x5f905b02b806c02e), (271,0x1abc1c00d402f815009e01f), (286,0x2fc03a01ce0b805b82c015a028), (287,0xdb00f303c817c0b2019), (290,0x1abc23c0f302f015007c03700f807403600e), (291,0x37603681ac0d4), (292,0xe800e003501980c8060), (308,0x6d807981e40b2019), (312,0xcb80f306082bc15a03a), (313,0xd620d4030817c0a804f), (318,0x6b107e03801a807d03c81840a804f02680f005a020), (319,0xd620d403f817c0a804f), (325,0x3ab1ac42c20fe06a033810007f03701900a804f024811407c00e), (326,0x6b106a01680ac054), (327,0xd6216006a02000c2054027813404001d), (329,0xd5e09303f817c0a804f), (346,0xd620d403f81840be054), (349,0xc680c005702b00d804101d80e0048020), (353,0x358835c0b4054), (376,0x75635883500fe07b03c81dc0c8054), (384,0x19c09303501980c804e), (387,0x5f807602f015a08c02080c4058011), (388,0x37601680ac054), (390,0x1ab838a065), (391,0x6b12aa04781a809e02f015007c02000f807401c004), (392,0x6b12aa03500a801f00e806c02e004), (393,0x3ab18dcaa80fe04f827413608404001fc0dc06402f016c0a004f02480f8078004), (400,0x1ab838a085), (404,0x6b107003681ac060), (420,0x35783801a807f02f81740a804f), (422,0x6ae0b803381900ae04001c40d0030), (432,0x5f807883601a00c90630064022009), (434,0x5f807882e01620a60520064022009), (437,0x7101fc0a303f01c4082031)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5381638014e0542005383bb8014e030e005380e78014e031e005381588014e00b6005380298023e0672008f81a58023e08de008f812a8023e040a008f81288023e05aa008f83f58023e12ce008f804780306055600c08058c14540163045f0058c116c0163046d0058c249c0163074f0058c0ea4016302c900d9401960572006580928019605d60065805080d7a00c705130031c143c00c700d50031c103400c702b90031c117400c7045b0031c104400c700650031c035c00c700df0031c037400c701930031c06bc00c700630058c06b40163075f0058c0a84016300ad0058c02c4019703810065c0264072900b1828a802c60a2600b1822f802c608b600b18236802c6109600b18493802c60c7200b183a7802c603d600b18164802c607ae00b181dd802c60d76033e8056c143c015b040d0056c1444015b0113035f4018e05720063828a8018e024a0063847e8018e08da006384938018e015a006380528018e013e02e4800bc0ae4002f0515000bc1444002f045f000bc1174002f0253000bc193c002f0925000bc1dcc002f02a5000bc0b2c002f00170031c216400c700630058c032c074d006382898018e0a1e0063806a8018e081a006382088018e00ca0063806b8018e01c2006380e48018e0232006381aa8018e069e006380bf8018e025e07c6800bc0ae4002f0125000bc02c4002f02eb000bc0d7c002f03a7000bc005c00c7006300c3402c608be00b1822e802c6057200b18288802c60a2a00b18129802c60ee600b18165802c60c9e00b18289802c60a1e00b1806a802c6081a00b18208802c600ca00b1806b802c601ba00b180e4802c6024600b180cc802c6033a00b08092c1174024b045b0092c114c024b04510092c1d74024b075f0092c09b40ec900b18032802c6057200b1828a802c60a1e00b18143802c608e200b18493802c6023a00b181ad802c6016202e48091c144c0247050f0091c0354024707410091c1fac0247012f0091c05fc077d00fb815c803ee017200fb804d802da01e300870078c144c01e3050f0078c002c01e300d50078c000c01e302b90078c25cc01e305150078c117c01e3045b0078c03ec01e309190078c03c4024701250091c06b40247035f0091c0e1c024700970091c0dd40247046d0091c249c024708470091c18e40247074f0091c0ea40247039d0091c0a8c024701eb0091c0b24024701990091c048c0347033900d1c1dec034703f100d1c016c034701a303fe406b60a1e01ad8206806b60a2601ad8208806b600ca01ad806b806b601be01ad80d780506028201ad80a4806b606ba01ad804c80d6a0293009f00a4c02ac06e5014182898050608220141815c805060a2a0141822f8050608b60141823680506124e01418423805060c72014183a78050603d6014181648050602620141804f8050606de014181b1805060d7603328098c1454026305130098c0e5c0263038b0098c1aec066d0125815c80496123201258092804c605d6013181af804c6014203868092c0b34024b05130092c143c024b00d50092c1034024b02b90092c1454024b09390092c117c024b045b0092c1154024b04510092c1044024b00650092c035c024b08fd0092c06bc024b01c90092c11b4024b09270092c18e4024b074f0092c07cc024b06630092c0b24024b02af0092c24c4024b01990092c01d4024b077b0092c1924024b07330092c048c024b091f00b3403c6057200f1828a803c60a2600f18288803c60a1e00f1822f803c608ba00f18129803c60c9e00f18492803c60ee600f18152803c6059600f180788049610b20125808b80496024a013181d4804c6073e013181a5804c6025e01318016804c600a601318309804c6037a073a8092c0ae4024b09250092c0a94024b09190092c144c024b050f0092c0354024b040d0092c1044024b00650092c035c024b00e10092c0724024b01110092c0464024b03450092c02ac068d01198032804660262063a808bc255c022f0511008bc122c022f0295008bc045c0233028303c04044608be0111822e804460a220111828a8044604a6011183b980446059601118289804460a1e0111806a8044612ae0111822d8044608da0111809d80446124e011183a780446036e0111813c8044605a2077c8078c117c01e3045d0078c0ae401e305110078c145401e302530078c1dcc01e302cb0078c249401e3064f0078c144c01e3050f0078c035401e309390078c115401e304530078c12fc01e301a90078c045c01e301110078c0ea401e301090078c0bac01e3039f0078c105c01e301990078c140c01e300630078c04bc01e300f1008cc07d402330641008cc141c02330825008cc0464123d0111815c80446123201118289804460a1e0111806a80446081a011182088044600ca0111806b80446035e0111808880496023a012581ad80496016202e4808ec02d4023b00ab01734045e12ae0117828a8045e08e2011782458045e125e0117814a8045e0ece0117813c800da022305130088c10440223045f0088c1174022302b90088c1444022305150088c094c022307730088c0b34022309570088c116c022304550088c11440223046d0088c04ec022309270088c18e40223074f0088c07cc022306630088c0b24022302790088c0abc022307670088c24c4022302cf035c403ee0a2600fb8287803ee01aa00fb8206803ee057200fb8244803ee08ba00fb822d803ee013600fb8076803ee016e00fb83ae803ee0ebe00fb8137803ee054200fb8059803ee01f6011181d1804460796011181d8804460822011180328044601ae0111828b8044602220117806e8045e0392011782928045e11e201b8807dc116c01f7045d007dc0ae401f7075d007dc09bc01f70515007dc144c01f70939007dc19d401f7045f007dc029c01f7009d007dc042401f7039b007dc247401f70375007dc140c01f70111007dc03ec022f0471008bc24bc022f084b008bc18e4022f052f008bc0aa4022f02a3008bc07ac022f0339008bc1054022f005b008bc04940955) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1780018005e0572001784b98005e0a2a001782358005e0c5a0017844e8005e04b60017812e8005e002e0053814e8014e10ae005380418014e03360053801e8014e038e0053818d8014e03d20316800bc18b4002f02b9000bc1454002f046b000bc2274002f0973000bc096c002f0327000bc026c002f00d1000bc0c6c002f0297000bc0274002f0901018c4002e0006000b815c8002e12e6000b83158002e0a2a000b82898002e0a22000b82878002e08c2000b822f8002e08ba000b822d8002e081a000b80058005e01aa001780438005e01e20017807d8005e002e005380318014e070e005381d38014e02fe005380898014e00ca005380588014e06ea0053804b8014e06be005383ae8014e0ebe) (ReplayFast.packedGroup 2 0x16e063a005b80298016e0a26005b82088016e065e005b84678016e0a82005b815c8016e0a1e005b848c8016e062e005b805a8016e013e005b80558016e05be005b818d8016e0632005b849f8016e07ce005b80888016e00ae005b80e48175200a702b90029c0c9c00a7009b0029c029c0635001780058005e065e))))
def a18 : List (Nat × Nat) := [(5,0xe203f81c00a304c02000c2019), (11,0xe203f81c00c10518260100061), (41,0xe203f81e00a304c0104062018), (45,0x7101fc0f906002e01460980400184062018), (50,0xf106002e0146098048010006202f), (86,0x38817808c03e01000790308080032008), (88,0xe203c41800b0056828c10007f03c8160080038), (125,0xe203f81f00f006002e0146031), (139,0x7101fa0f907883bc1700a3), (140,0x11e04f01fc0c204101b807c03200e), (142,0x1580a30480104062029), (145,0xe205f81f00ce05182000fe07a0370184082020), (146,0x3c41700b0054828c130090), (152,0x1c40be04701f80cc057028c13808003600f005c020), (160,0xe205f02380f105702a01460910400104062020), (164,0x15c0ac0518104062029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89815280226127e0089819d8022602fe0089833380d42001709390005c000c0017055b0005c17dc001705070005c140c001704ff0005c238c001703c90005c0c94001709730005c144c0017050f0005c120c001703c10005c002c011303c50044c05fc011300890060c0e3c018306290060c0594018303510060c02ac018301210060c02e40183037b0060c0fac018302410060c18c4018303c70060c0bcc0183005d0060c03040197033b0063c0164018f00210063c144c018f007d0063c104c018f01650063c143c018f00d50063c1454018f04870063c1214018f008b0063c0564018f05230063c14ec018f07030063c1c8c018f00c702ee403060a2a00c1831680306122a00c1828880306091200c1822b80306042e00c1810280306106200c1823d80306092200c181018125a011705130045c104c0117050f0045c0354011705150045c00840117076f0045c022c018301c10060c22c4018300c703f5402ae0a2a00ab8289802ae0a1e00ab831a80d9a0113050f0044c000c011303c90044c25cc011303250044c002c011303c50044c05fc011303c10044c18b4011309390044c156c011305f70044c141c011305030044c13fc011304fb0044c144c011300d50044c238c0113040d0044c1444011304870044c1214011304830044c262c011309850044c0894011309950044c0d9c0113027b0044c0dec011301550044c0fdc011307d10044c06fc011301890044c1bf4011307770044c2034011305230044c25740113010d0044c01740113053b0044c0c240113019d030e4002e0782000b844e8002e0c5a000b828a8002e08d6000b849c8002e0ab6000b82fb8002e0a0e000b82818002e09fe000b827d8002e09ee000b827a8002e09e6000b81858002e0792000b84ab8002e0a22000b800580226011200ab81c7802ae0c5200ab80b2802ae06a200ab80d4802ae016a00ab8179802ae015600c1821380306046e00c181bd8030607d600c181e380306091600c1849780306052e00c1841a8030610c200c1812c80306006e00c1816380306075e00c1815880306059200c183e08030601fe00c180b980652016b089d005ac24e4016b055b005ac17dc016b0507005ac140c016b04ff005ac210c016b023b005ac0a5c016b03eb01e3402ae0a1e00ab81b3802ae00d200ab80b2802ae127200ab82ad802ae0bee00ab8283802ae0a0600ab827f802ae09f600ab827b802ae09ea00ab8279802ae0a2600ab806a802ae11c600ab8206802ae061600ab8243802ae090a00ab8241802ae05e600ab813d802ae004e00ab8047802ae078e00ab820b802ae033200ab82f2802ae0dc600ab802e802ae0a7600ab8291802ae0de200ab80ab802ae012600ab80d5802ae0f9e00ab820281ae2011f05150047c11ac011f09570047c122c011f092f0047c0a5c011f08350047c00dc011f02c70047c0b24011f07c10047c05e40ef1008980058022607820089844e802260c5a0089828a8022608d60089849c802260ab6008982fb802260a0e008982818022609fe0089827d802260a26008982878022607920089806a80226081a0089831580226090e008982308022608be0089815b8022604620089811580226044a008981798022604f6008981b38022606f6008982098022607ee0089803180226078e008980cc8022602ba00898395802260112008f81588023e009e008f802c8023e06a2008f819d8023e040a008f81288023e105e008f81608023e0902008f823f8023e0612008f83b08023e0ca6008f80c18023e0442008f81518023e028a008f83e68023e038204d08044c0f040113015d0044c144c011301990044c0d9c011303f70044c104c011309390044c156c011305f70044c141c011305030044c13fc011304fb0044c13dc011304f50044c13cc0113050f0044c0354011308e30044c10340113030b0044c121c011304850044c120c011300830044c0174011300870044c1d140113014d0044c14ec011305230044c0204011306c90044c1c540113060f0044c0224011f008d0047c21bc011f04070047c0fa412f5008782438021e090a008780af8021e02c200878291814ea0107050f0041c1034010705130041c21340107015103004018e113a006383168018e0a2a006382358018e0a1e006382068018e12ae006382888018e0916006384978018e052e0063841a8018e0f02006381548018e04b2006381638018e0506006381588018e0fa20063801b8018e00f2006380bc8018e0592006383d68018e0f82006384058018e005a0063816580512001703c10005c22740017062d0005c14540017046b0005c24e40017055b0005c17dc001705070005c140c001704ff0005c0f240017025b0005c026c001702970005c0f1c0017090101f54000e12e6000380018002e00160063800b8018e00c6008384b78020e074e008380ec80eaa00c700170031c016c00c702d90031c0ae400c709570031c145400c705110031c143c00c7045f0031c117400c709190031c018c010703ab0041c0d7c010701d50041c0ea4010704710041c122c010709270041c045c010707810041c0dd40107024b0041c025c0107077301c34018e0572006380ef8018e120a006381b88018e07b6006380558018e08e20063849380e1200b70057002dc0eac00b701db01d14015e03be005780f280f42002f0515000bc11ac002f062d02614002e0006000b815c8002e12e6000b828a8002e0a1e000b822f8002e08ba000b822d8002e0016001781978005e002e0057818e8015e0812005780298015e00b6005781958015e02fe0057802b8018e06360063804f8018e01320063818b8018e0632006383ae8018e08da006384938018e0e9e006381368018e065a006381648018e063e00638087806ca00af050f002bc0c7400af0409002bc144c00af00d5002bc145400af0511002bc117c00af045d002bc094c00af064f002bc1dcc00af0323002bc0b2c00af012f002bc1f1c00af01c9002bc20f400af0647002bc015c00c702df0031c24fc0629) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x77836f801de0d7200778390801de010a0077803e801de0b8e05e88015c18b40057089d0015c14540057046b0015c17d4005702b10015c24e40057055b0015c17dc005705070015c140c005704ff0015c13ec005704f70015c13d4005704f30015c0c2c005705130015c143c0057025b0015c210c005706810015c090c005702f30015c0dec005703670015c09ec0057007d0015c2224005700770015c0234005700930015c0654005708370015c00ac0cfd0089831680226113a0089828a8022608d6008982fa80226056200898289802260a1e008981e48022601aa0089822f8022608ba008980bd802260df200898119802260c9e008984928022603360089839480226078a008981e380226077a) (ReplayFast.packedGroup 2 0x778287801de0792007781e2801de02fe00778289801de078e007780cc801de082e00778475801de01aa0077849c801de0ab600778471801de078600778159801de0906007781b3801de00d2007782f3801de00ba007780b1801de0dae007780e1801de039e007780e8801de0952))))
def a19 : List (Nat × Nat) := [(1,0x3880fe070028c130061), (5,0x1c407f03c01c00c10518260100030), (11,0x1c406082e0102031), (21,0xe204001e20e006082e014606001f00c005e019), (43,0x1fc0f005182040c2041), (45,0x1fc0f0060028c102061), (49,0x1ab83880fd07c83041700a304001c406002e0148090032008), (59,0x1c407f03f01f00e0054028c10007003000e006002f), (65,0x71015007f03e81c40ca0300148080032008), (67,0xeac71705181fc0e206f), (68,0x3880fe07883801820b8057828c100060), (69,0x1c404001fc0ec06e03600c005a02a0100074032011), (71,0x3880fd07c83581820b805182000e206e01800a404c008), (85,0x3880e0054028c10007f03c81c40c002f), (90,0x3880f907003041700b1057028c12208003f81c40c0030), (99,0x75638b87101fc0ae056028c10007f03b01c406002f0168074032011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20503cd4025e0a1e009782898025e07420097843e8025e01c6009780738025e0392009781c78025e1272009782ad8025e11c6009782438025e07920097806a8025e0a22009783748025e0a46009781e08025e0126009781b38025e0a2a009780b28025e0d6e009781528025e0c52009781a88025e090a009783c98025e02fa009782088025e0bee009782448025e08ae009782298025e058e009781378025e0f7e009781d78025e069a009782638025e057a0097825b8025e04be009781628025e095a009783508025e0f8a0097815f8025e0306009780ce80c22012705130049c143c012703c90049c0354012704850049c120c012700690049c2214012709490049c14ec00b900778287801de001600778289801de0006007781d0801de10fa007780e4801de01ca00778071801de01ba00778208801de1272007782ad801de0bee00778283801de0a060077827f801de09f6007781e4801de01aa00778192801de081a007784b9801de0a2a00778288801de08be0077822e801de04a60077803b8024e0112009383278024e0ee6009380408024e077a009381658024e078a009380bf8024e1022009383508024e02720093809b8024e06a2009381848024e10b2009380868024e05e6009380928024e04f609448044c144c011304110044c08d4011302290044c0bcc0113037b0044c01840113022f0035c0bcc00d709390035c156c00d705f70035c141c00d705030035c13fc00d704fb0035c13dc00d704f50035c13cc00d7030b0035c144c00d7050f0035c115c00d704550035c114c00d704510035c0d9c00d7027b0035c0fdc00d706dd0035c21ec00d7097b0035c01ac011303f30294402060a220081828a8020604a6008180e480206035e0081806e802060a2600818001802060016008181d0802060822008182878020607920081806a80206064a00818206802061272008182ad8020612e60081822f8020608ba00818327802060ee6008181de8020605960081808b80206078e008180cc802060dae0081826980206017e008180c180206027200818099802060612008181a8802060c860081842c8020600c202f2803bc144400ef0515003bc094c00ef050f003bc002c00ef0513003bc000c00ef03a1003bc21f400ef01c9003bc064c00ef03c9003bc035400ef0939003bc156c00ef08e3003bc0c9400ef040d003bc25cc00ef0487003bc121400ef0483003bc118400ef045f003bc116c00ef03c1003bc01dc010307990040c0f140103017f0040c20340103005d0040c021c010306e70040c1fac010306d70040c148c010302d50040c0f1c0103053b0040c11c40103014b0040c1c5c010302510040c22a4010302cf0040c173408cd0077804d801de078200778288801de0a2a00778129801de0a1e00778289801de07420077843e801de0392007780d7801de01ca00778208801de1272007782ad801de0bee00778283801de07920077806a801de11c600778243801de090a00778241801de00ee00818116802060446008181798020606f600818213802060112008181e38020603320081832d802060d960081830e8020601020093802e8024e0a46053a8044c0184011301c90044c0374011305130044c10440113050f0044c03540113040d0044c24e40113055b0044c1454011305110044c1224011304610044c1174011304570044c24bc011302a90044c1eb4011302ab0044c02fc0113002d0044c00c40113024f0044c0d44011302830044c2454011300bd0044c11ec0113019d0044c1164011307f90044c0cec01130437040c401de0136007781e0801de0a220077828a801de04a600778287801de0a26007781d0801de10fa007780e4801de02fa00778072801de01c60077806e801de082200778206801de078600778159801de090e00778242801de08be0077822e801de06ce0077803b80226010a008981538022603fa00898113802260cca008981bd802260596008982608022607ee008983e0802260c3e008983df8022605b6008983e8802261126008983768022602b60089800a802260b8a07ee8042c0d9c010b09390042c156c010b05f70042c141c010b05030042c13fc010b04fb0042c1444010b050f0042c0bcc010b027b0042c0184104100778169801de078200778289801de0a1e007781e4801de01aa0077849c801de0ab600778471801de12ae00778243801de090a00778241801de058e007780a6801de02a200778313801de00ba00778168801de010e0077829d801de0dce05228005c144c0017050f0005c000c001703c90005c0354001703250005c1034001709730005c14540017045d0005c116c0017046b0005c18b40017089d0005c002c00ef02b9003bc097400ef025b003bc01dc010b038f0042c0214011308570044c0a74011308eb0044c0f1c011303c50044c105c0113017f0044c0224012703670049c00f4012701850049c1d74012702190049c21140127037b0049c0b1c012703510049c0cec012707c90049c06440bad0089828980226082e008981588022605720089828a8022608d60089828780226064a00898206802260c560089822f8022608b60089805080226012e008981798022606f60089810c80226043a008982e8802260c72008981a8802260676008981dc802260546008980168022607e200898093802260bde08808042c18b4010b05150042c11ac010b089d0042c25cc010b02b90042c096c010b00030042c0f04010b00d10042c0274010b02970042c240406f500778316801de0a2200778044826120017089d0005c18b4001705150005c11ac001705130005c143c001700030005c0f24001700d50005c0c940017040d0005c25cc0017045d0005c116c0017000b003bc0b3400ef05f5003bc022400ef038f003bc00ac00ef0299003bc0a7400ef0257003bc23ac00ef03c7003bc0f1400ef0417003bc05fc00ef00770042c00f4010b01850042c1d74010b02190042c2114010b037b0042c0b1c010b03510042c0cec010b07c90042c06440bad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x513001cc143c007303c9001cc035400730511001cc0e840073038f001cc1ba400730523001cc21f4007301c9001cc039c007300e3001cc1044007305f7001cc141c00730503001cc13fc007304fb001cc103400730957001cc18ac00730515001cc121400730483001cc0d9c00730069001cc25240073053b001cc0174007303fb001cc221c00730873001cc1f3c007302c7001cc10e40073043b001cc10f4007303af001cc0a840073027b001cc16ec00730263001cc00e4012f076d004bc05b405750093849c8024e0006009382ad8024e11c6009382438024e0a26009382878024e07920093806a8024e0a22009380058024e07420093803b8024e071e009383748024e0a460093843e8024e0392009380c98024e01ce009381928024e081a0093828a8024e090a009382418024e0782009380b28024e0126009781e28025e02fe009784068025e0fd60097802e8025e018a00978381814ea012700030049c143c012703250049c10340127000b0049c144c012703a10049c21f4012700e30049c039c012701c90049c01dc0127038f0049c24e40127055b0049c238c012704870049c0f24012700d50049c1444012706e90049c148c012703c10049c024c012f0367004bc1454012f0165004bc1adc012f02a5004bc18a4012f0351004bc0954012f0411004bc25cc012f0957004bc0b4c012f01a9004bc025c013b0627004ec250c013b02d1004ec0934013b06a1004ec0b14013b0775004ec1d8c013b) (ReplayFast.packedGroup 0 0x730939001cc156c007308e3001cc121c0073))))
def a20 : List (Nat × Nat) := [(5,0x7101fc0e0060828c130080), (28,0x1c407f03c41c00c005c02b81500a30400180060019), (53,0x38812c09404601c00a805182400c003c01800b4040019), (59,0xe203f81c00af0518260100030), (64,0x7102820fe07c83c41c00b0057828c130080), (66,0xe204a02300e0054028c1200680300104060019), (68,0x1c409604a02300f107002c415e0a30300104060019), (73,0xe203f81e00e00518260100030)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x483000dc0b5c0037048b000dc24bc00370835000dc018c00370781000dc20ac003702c7000dc1d5c003705f7000dc24ec00370283000dc0994003707d1000dc23c400370037000dc01e4003702ef000dc1d34003702c5000dc09840f3d0019828780066081a001982898006612720019833a800660a1200198282800660a020019827e8006608ae0019822a8006608a60019822880066060a001982c580066068e0019819a8006609ea0019801680066082a001981f880066008200198279800660f5a001980238006600920019838d8006610e20019836d8006600320528800ac143c002b040d000ac2274002b071f000ac0ae4002b0511000ac11a4002b0515000ac144c002b0489000ac0f54002b050d000ac0f44002b0371000ac0e14002b02fd000ac1464002b0011000ac104c002b03f7000ac23c4002b011f000ac17dc002b0507000ac140c002b04ff000ac13ec002b000b000ac0f64002b08f9000ac1f44002b007b000ac0234002b01a7000ac00540037029b000dc0f6c00370447000dc0574003707e7000dc03140fa90015844e800560c5a001582888005608d20015828a8005608d60015828980056096200158257800560686001581ac800560042071a8005c143c0017040d0005c22740017062d0005c1444001704690005c14540017046b0005c1c9c0017072d0005c0d0c001703590005c0fc40017004d0005c00b40f59000384ab8000e0a2a000382898000e0a22000382878000e12720003822f8000e08ba000384b98000e0006000b81928002e0ab6000b81e48002e0bee000b806a8002e0a0e000b82818002e09fe000b80058005605b20015800d80056003e001581d08005608220015847a80056120a001581e38005608e20015824580056125e0015808b800560ece001583c08005610b60015813580056050600158125800560d5a001581b380056006e0015800a8009612c6002581648009605020025813a800960ee6002581bd80096071e002581fb8009600fa0025844480096011a07d4800fc0b64003f0515000fc11ac003f062d000fc2274003f0017000fc096c003f002b000fc08cc071d001b816c8006e1272001b82ad8006e0bee001b82838006e0a06001b827f8006e09f6001b827b8006e09ea001b82798006e0616001b81e48006e12ae001b828a8006e0a22001b82878006e0782001b80ee8006e03ae001b80e98006e02d6001b81d08006e078a001b81e38006e08d6001b83168006e002e001b812d8006e04b2001b84218006e0916001b84978006e106a001b81588006e05e6001b83c08006e058e001b81418006e006e001b81648006e0036001f81c78007e003e0025811b8009610c2002582138009606f6002581d78009601fe002580ca8009602e607c2800fc0e3c003f02c9000fc0bcc003f03c1000fc24e4003f055b000fc17dc003f0507000fc140c003f04ff000fc13ec003f0367000fc1e34003f027b000fc01a4003f0277000fc1de4003f03b9000fc05e4003f00f903e14006e0a2a001b81d08006e08d6001b82458006e125e001b82888006e12ae001b83c08006e0506001b801b8006e0592001b841a8006e058e001b81548006e1086001b81798006e0c5a001b812c8006e0562001b849c8006e0ab6001b82fb8006e0a0e001b82818006e09fe001b827d8006e09ee001b827a8006e09e6001b82898006e0a1e001b81e48006e01aa001b82068006e0616001b82438006e0906001b822b8006e08aa001b82298006e08a2001b841c8006e02ea001b81b38006e04f6001b81bd8006e0e9a001b82098006e07ee001b84208006e0fa2001b816a8006e00f2001b80468006e019e001b836c8006e100e001b83e68006e003e05288005c143c001700030005c0c940017040d0005c0f24001709730005c14540017045f0005c116c0017000b000dc0e840037001b0012c0ae4004b0025001cc00e4008b038f0022c0294008b009f0022c0264008b02f30022c0d9c008b037b0022c250c008b09190022c11b4008b09270022c1d3c008b026d0022c0f14008b03c70022c0b24008b03af0022c0454036500398001800e60016003981d0800e6003600398012800e605720039849c800e60ab6003982fb800e60a0e00398281800e609fe0039827d800e60a2600398287800e607920039806a800e6064a003984b9800e60a2a00398288800e608be0039822e800e604a600398327800e60ee6003981de800e605960039801c8011603920045804080116078a004580bf801160f8e004584088011602720045809b8011606a2004581848011610b2004580868011605e6004580928011604f60944801cc0e840073050f001cc103400730515001cc144c0073083d001cc191c00730051001cc0bcc0073093f01a8400960572002581e08009601360025805380e3a00370003000dc002c003703a1000dc144c0037050f000dc0f24003700d5000dc0c9400370973000dc21f4003700db000dc0394003700e7000dc03ac00370193000dc01dc0037038f000dc024c00370039000dc006c004b03c50012c05fc004b00250022c250c008b02c70022c09b4008b07770022c0454075d002581e2800960a2600258208800961272002582ad800960bee00258283800960a060025827f8009609f60025827b8009609ea00258279800960a1e0025806a800960616002581928009608ba0025822d8009608ae0025822a8009608a6002582288009605e6002580928009606ca0025811c80096128a002581bd8009612ba002580868009600fa0025843a8009606120025838680096033a0025829480096008a04c4800dc144c00370411000dc24e40037055b000dc17dc00370507000dc140c003704ff000dc13ec003704f7000dc13d4003704f3000dc0c2c0037050f000dc11740037045b000dc115c00370455000dc114c00370451000dc09ac00370919000dc250c0037078b000dc08e4003702f3000dc0a840037037b000dc01840037007d000dc21d40037070d000dc14a400370025000dc006c0f69) (ReplayFast.packedGroup 4 0x6305110018c11a40063062d0018c2274006300030018c1fec006305130018c143c006305150018c20ec006309950018c1144006304530018c1d54006300150018c0354006307270018c11ac0063072d0018c0a7c006302590018c0ac4006300190018c0fdc006304130018c10340063071f0018c0ae4006302b30018c006c006300450018c1f44006306010018c01ec006300790018c0234006300250018c1b74006304070018c110c006307ad0018c201c006303ed0018c00b4006300310024c0d5c009303310024c1b3c0093002104144011607ee00458289801160826004582878011601aa004582068011612ae004582888011608be0045822e80116058e004583be801160ece0045816880116059e004580128011610f60045805d801160072004580cc8011602ba00458308801160fd6004583f3801160596004580b880116033e0045833280116054a073c801cc143c0073040d001cc24b400730341001cc047c007303f103d6400960a2600258209800960a1e00258206800960c56002580d3800960b7a002581f8800960682002580ae81ae20037089d000dc144400370469000dc18b400370515000dc11ac00370003000dc0a7c00370259000dc0ac400370727000dc20ec003707fb000dc265400370451000dc114c00370755000dc00540037050f000dc1034003702b7000dc1c7c003702b9000dc255c00370487000dc12140037))
def a21 : List (Nat × Nat) := [(1,0x1c407f0380146098), (5,0x7102300fe07c83841820a303f0064022008), (10,0x1c407f03c01c20c105602a014609004402000fc019), (12,0x7101580a304f027007c02c0100064022008), (13,0x7101fc0fd07c83c01820af05182601000710148090032008), (15,0x3880f107003041700a3040818007c019), (18,0xe204a41f80a304e02000fe07403880b4048019), (24,0x3880fe07c83c01820af05182601000710148064022008), (28,0x1c407e028c13807c03880c005a029010006402c008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62d000dc26540037089d000dc1c7c003702b9000dc11a400370515000dc11ac00370939000dc19d400370509000dc141400370501000dc13f4003704f9000dc006c003b02f9000ec0bd4003b013d000ec05fc003b0155000ec13cc003b07d1000ec01e4003b0189000ec1acc003b0693000ec101c003b02fb000ec1eb4003b029b000ec00b4003b04af02b64006e0012001b828a8006e113a001b841d8006e0e3e001b815c8006e0c5a001b82888006e08d2001b82358006e0912001b800d80076079a001d81e5800760a2e001d829280076003a002181e78008605360021825880086095e0044800ec0fdc003b0513000ec104c003b050f000ec1034003b0487000ec1214003b0483000ec0664003b0447000ec1c64003b0715000ec14fc003b01ef000ec054c003b060104474006e0012001b81fb8006e0a26001b82098006e0a22001b83168006e132a001b828a8006e113a001b841d8006e0e3e001b815c8006e08d2001b82358006e0a1e001b800d80076095e001d814d80076003a0021815680086040a002180088008601760021843d800860cba0021801280086067e0021822380d02003b0515000ec11ac003b0511000ec11a4003b062d000ec2274003b04af000ec0a6c003b021b000ec0fdc003b050f000ec1034003b071f000ec0ae4003b0957000ec121c003b0461000ec117c003b0251000ec20bc003b0481000ec11fc003b0769000ec1d84003b0497000ec0af4003b02a5000ec0aac003b001d03434006e0a26001b82098006e0a1e001b82068006e113a001b838f8006e0572001b800d80086127a0021814d800860042002381aa8008e06ae0023847b8008e088e002380ae8008e0c0206b88010c0fdc0043050f0010c1034004304890010c00b40043001d0010c1f44004305ff0010c01e4004301bf0010c06240043092b0010c0014004307ad0010c101c004303f50010c1acc004303090010c0f4c0043051b0010c146411e1001d81fb800760a1e001d8206800760a26001d824480076090e001d8242800760906001d80a68007602aa001d80a88007607a6001d828d8007607ae001d80f7800760a32001d808f800760a7e001d83d680076080e0714800dc0fdc00370513000dc104c00370515000dc14440037050f000dc0044003700bb000dc00b40037087b000dc0cc40037008d000dc00840037065d000dc030c0fa5001181fb800460a1e0011820680046001a001180aa800460fa20011803c800460312001183d680046080e06b28006c143c001b040d0006c1224001b03d30006c146c001b033f0006c1464001b03f10006c047c0f5900098289800260a1e0009806a80026081a00098288800260c5a000984ca8002608d20009844e800260ff60009828a800261076000982358002612720009833a800260a1200098282800260a020009827e80026119e0009827880026090e000982308002608be000981be800260b16000981738002606b6000981c08002609ea000980bf8002602aa00098004800360562000d80278003600b2000d842a800360ad6000d82a2800360536000d8102800360706000d8128800360332000d834980036105e000d824080036039e000d83b08003609a2000d80fd80de2001305110004c11a40013062d0004c2274001307fb0004c053c001304fb0004c13fc001305030004c141c001303810004c14540013083b0004c0d6c001309390004c19d4001305090004c1414001305010004c13f40013058b0004c144c0013050f0004c03540013040d0004c1c7c001302b90004c11ac001308cf0004c13c4001309930004c17fc001306010004c041c0013010d0004c247c0013019d0004c00140013056b0004c12bc0013029b0004c0e0c001304470004c214c001304330452400160a26000582878001601aa0005801680016026a04ba8000c143c0003040d0000c14440003062d0000c2654000304690000c2274000300030000c1fec000305150000c20ec0003071f0000c0ae40003046b0000c18ac000305130000c115c000304550000c114c000304510000c1c9c0003072d0000c0a7c000302590000c0ac4000300010002c0b74000b02e50002c0b9c000b02e30002c0b84000b03f70002c104c000b03f10002c0104000b00090002c0034000b00050008c03340023007f0008c0074002305df0008c16e4116100098288800260c5a000984ca8002600020009809e8002609e60009827a8002609ee0009827d8002609fe00098281800260a0e000982fb8002608d200098001800260a2a0009844e800260e4e000981708002607e2000982878002608d6000983968002605c600098016800260a26000983fd8002605ce00098209800261076000981728002607ee000982448002605ee0009828b8002605ea0009814f8002604b20009815880026081a0009838f8002605720009800d800260f5a0009848d800e20003089d0000c1444000304690000c18b4000305150000c11ac000300030000c0a7c000302590000c0ac40003072d0000c1c9c000305130000c143c0003083b0000c1fec000309950000c1144000304530000c1d54000300150000c0354000309390000c19d4000305090000c1414000305010000c13f4000304570000c1154000300310000c0004001300110004c0024004703030011c1614004703450011c0d6c004703330011c13d4004704130011c0084004700410011c13cc004708b10011c14a40047004b0011c008c0ce10031844e800c60a2200318234800c60c5a0031828a800c608d600318001800c6053e0031812c800c6056200318396800c60e4e00318289800c60a1e0031841d800c60ff6003184ca800c608a200318229800c60eaa0031800a800c601aa00318206800c6003200318209800c6008a003180188011e068a004781998011e005a004781f88011e0042004780208011e0f5a00478023822c2008b05130022c104c008b050f0022c1034008b033d0022c0d4c008b03f10022c0084008b00410022c00b4008b08b10022c011c0f59) (ReplayFast.packedGroup 1 0x7606aa001d82238007602ba001d80aa800760c0606b8800dc0024003703f7000dc143c0037040d000dc14440037))
def a22 : List (Nat × Nat) := [(0,0x3880fe07c83c01820af0518260100019), (2,0x71023c07f02d808003e019), (4,0x1c407f03e01e00e106082bc14608003f80b0032008), (6,0x1c407c028c13807803880c005a029010006402c008), (8,0x3880f8051827010007f03880c005a029010006402c008), (13,0x3880fe07c03c01c20c1057828c10007f0148080032008), (14,0x1f80f8054028c13c08003f81f40e203c01d80c806002d014809003c019), (34,0x7101e00a304f02700e002d0100064022008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1228 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1228 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1228 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 3, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1228 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<195) : outRef i%2≠0 → outRef i/2<1228 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<195 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<195 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<195 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<195 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<195 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<195 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<195 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<195 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<195 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<195 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<195 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<195 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<195 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<195 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<195 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<195 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<195 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<195 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<195 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 12, newAt (1216+i.val)<195 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1228) : newAt i<195 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7458 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7458 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<7458 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 3, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<7458 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<195) : outRef i%2=0 → outRef i/2<7458 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H2_R2.H1 := by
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
