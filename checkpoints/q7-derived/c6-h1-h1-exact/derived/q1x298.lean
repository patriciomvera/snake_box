import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x72a5d0673a9cdc7314d0a3405ce9736dcc4729cc0004b8bf904b0bf612d87ca122848912844a01e9048029404a8129c7b01ebc4837369cc37299cc2729483f08bc838729067819b812319a81ab0c801130c8c321043810d08502130a5c0a202842060814001026c098025c1050408101 else 0x29f12f5258c96825812a425893504a812a34e247f11f9923c1fb07eb4d352381fb536248e84e1136923613784dd4a784e0137d2ea4a75d3e74d9d2b7481d0a73b9ce07325cac2a78a5d39dcf9a2128d121918686301867d13484c313084c8131ccb4132c4c032d84c57475d077375cc6) else (if page < 3 then 0x5ad969b5a556aa5a6169658055f07685d9f7655d4e749dd1073d5ce7733dcb342010897679d947535d26743dcf47399cce72c937c3ec0fb13ed9d4c7495cf37395ccd72c4e953a5cdd2375d2ab5008dd550b4cd33348cd94910cd533513ff3359d4b73c9ce47331cb04c813234dd8a7a else 0x6939a566831a126e6dc2665119466f49bfe641dbbb642590c704d79d6e39b896e21b8b6ec5bd34b6db9e6dc11674569aac6325092425d8523ef8fc468019f55dfda6467e578067e178d68ed9f2680575c62458905d2d89e5d3d8f55d696f35bd98635a998cf619d85f616d5e5578d6e6)) else (if page < 6 then (if page < 5 then 0x10b842410503f60f9c3d60ec039a0e0c36b53794cd52d94b1525549051d944a50fd4264fb53b14e7d3914db935a4cc12ac491cefa3a7ccda2e2caef2a0096a214068c18a44e40d5c2c20785b496d31c316d39c5f6d3dc6071b1af66c09ab26ae5be46a41a936f95a95711da7469e9bda else 0x3540d253260c953248c8d3210c713164c2f306ca2c289ca232874a1227e49f027849b326889902470918245090e24108f923c08e423608ab226888521907811df07781dc876a1d747541d2c7391c2c6fc1bb06c417105c116f05b7165c57715a855c153053b14a845b11584521128440) else (if page < 7 then 0x18a0bc818800c20304bbb187c0b418680b3186052c1460204041c100029009d0251de0777149a520d47f517145751493ce4f293c54efd2ce4b292c04ad928d4a0d27b4889216483d13544bd129448d11744210ff43d8e54393ce4a390ce383870e133818d973648d8e3620d7c35c4d5b else (if page < 8 then 0x61599966655b3d55d9bf86fddc68668d9a266859a0639587361d9b6a6125bf45ed1bfd6fc9bee6b91901690dae36aa58b36809aa860b984a6c51ad8610d9936635984660d83d60e58375f7d652567d54d4d59355523947b51e942e50b1388189934c41a895837010683e5c7db3318f95 else 0x17dc5ff17e0e603694ca245a8a4028fd3e34cd5360249878c502d4104fe53864e1402d51b542a52a947851e5ae1417daa63e25de1776ddda7765dd77759dd57751dd37749dd17741dcf77382f4132588933944e65ecc81d2a3c6342034aac18f182f02586362ae91512f64ab83af59a8)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xbc43080a28a9c17380463c3508419d98ac2f402db3ad90a6001c65103696682bd42f542ac49911d8e9c36b82fa1f3017105c030e18bc2dd0c45ddd13a5159450c5eb02f800e3ab0006037400d02acfaf0788fcc5ea400f337024d1f08dc858a84fd0054b072c08af8004c6031810601 else 0x1948af43388dbe0824b991884047124884536fcdb52e8cbdd02bc7da1ee87bb05e893960a0fd32a802555ed49453f7d67c53c592d11ec4ea219c2cd2b502590b1830732a9ddf47602121f896d853f577e24b00bc3e3d06324fc46f051493659e424f0a0d062331c4d61ed195a1f15680) else (if page < 12 then 0x671c28865515da576d5de57055b4654d5c35c657236c6db1c6c794f066a5b8567c54ee5a099ae53f95cc706c30d05391650b78a85291494109f417b17a892d1e7116909b8b9b3ed4bca2e9095419cccde1208fb30541b502f34b8e32ec2242f544aa32e8cb52e88e5f33150a7088c11d else (if page < 13 then 0x3f6d20742b50a84ae8ab92adcb922e8028006341890a10fd83f781420b682df0bacec33af8ebf0b58300053c14009f0254057c15d09805e3099814656e115d577182b59d1a5a0591b3059c971b61e1562557d7295cad5d25a3172a5cb1ac96b15ac74e49b1a6c21b2106453716eb55b0 else 0x3a80caf063908802c00bf02b47911e54fd418245e6372da4269ecfdd02e95b9625dc25333daea45782876b5d67e63fd61d58715186fb5afb12947c3123013d05b81442aa427e3aa8ba52a8ca943b181602a9c79403785cd3f706871774ab50468120089c5ed374026845811485b340d6))) else (if page < 16 then (if page < 15 then 0x4ce094c17b87f7665c8061fe10d918e8fd03f3d98f3b9989c11b15ce5dd1af250880e3285533742a98a26698f903ed0ec144309504f184c13e60938669462b625184f09b107d392ce5d3aad66d0b117b10b891a42f5062c2e685d808d50a436c092e12687ff2f601932f4816a42185e2 else 0x5b4154661819505d87bd5ddd929073999806cc17d05f04682680172061046e5c7c22a1394a004d907d0667d5cf0565773123576811e114e669d82d53185d92340797332dafd20288bd5b504751934dc6240585063f18921eb507b4ccd8c81e9ccbe663135c64ac7aa1ea41995315ae8) else (if page < 17 then 0x625402f62a44881e607d8172895239b0ee4055d67d458d6d55c99725065c15c13a022b0e80221069cc6805ac17800b81a5087c1a4054c3ca5c8415507181c505847d71f007d5061571e3bcd3344fec9271e35299369cca44b9534945b0e6248ac0084d746ac4ed972033901b21f04179 else (if page < 18 then 0xbcc49e5c9c49f3f2cfe02508ea6133c490236998a07904af06f41be538171c2af4abe12b8aad66904ca0c8988d0a6174c299815a2b6427f3a78ae23aa4adc24a42ef2b918e728599993b611560b6080909c480824204b312d47fb626989363a047911c188c0a68d5d64a81e308882ce else 0x77b09b63ac4eb25d7ceb33ab975e18ec46b12904ad29189b732c448663dd4df3eb42e8255c497017c46a177c7ef3ab587b3b9c93b24e8ea73abc637)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x102095c25b809b034601ac0d280fd01aa008c0f381e5007e12fc02684690bde025403881f30996024c0ef80030842004403b8039074600b402d84b3010e0fe408782110242010404780db07ca01142bc8037003e015404b812d01c6042c03e84e7006201fc064810d007a04c404c8057019e00a401d8009 else 0x8a4044806f003a008400c807503ea00bc024801703c6083c09d801b01f612a4032801503da014400681d7005600940488043014a018c013800103b60764025812f08a201a4019818b02360364029808b028a02340098005000e045c03c81e10246016406e811f044a002c0f88137)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2800d01ec049009407401ec02d01e007b00e805601ec069017807b01ec07b00840460010012014406601ec031016407101ec016018001a00cc0070004024005007b015400b01c8022018c002017406200d8076004c07701b007501c0068013402601ec0650108000012c04c00a005c else 0x1ec03801ac07b01ec07b01ec07b01ec07b01ec07b01ec07b003c07b01ec045006005201ec03701ec07b000c07b01ec00901ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec05f01ec07b01ec07b00f0005004402e00a8061006404e0140079007c07b01ec03f) else (if page < 3 then 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec04f01ec07b01ec07b01b407b010007b01ec006016001001ec07b01ec07b011c01b011007b014c07b012807b01ec07b0074008003807b01ec07b01ec07b else 0x1ec07b01ec07b01ec07300b004101ec06701ec07b00d403401bc04800a407b016c05a019007b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec03900ec07b01ec07b01ec07b01ec07b01ec07b01ec07b015007b01ec07b01ec07b)) else (if page < 6 then (if page < 5 then 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b00f807b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07a01ec04301ec07b01ec07b01ec07b01ec07b01ec01c01b807b01ec07b01ec07b01ec07b else 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b) else (if page < 7 then 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b else (if page < 8 then 0x1ec07b01ec01e01ec07b01ec07b01ec07b01ec07b01ec01701ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b008c07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b else 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec03001ec07b01ec07b01ec07b01ec07b01ec07b01ec05701ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec02701ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b003007b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b00ac07b01ec07b01ec07b00c807b01ec07b00f407b008007b01ec07b01ec06a01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b else 0x1ec07b01ec01501ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b) else (if page < 12 then 0x1ec07b01ec07b01ec07b01ec07b00bc07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b else (if page < 13 then 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b else 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b))) else (if page < 16 then (if page < 15 then 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b else 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b) else (if page < 17 then 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b else (if page < 18 then 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b else 0x1ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b01ec07b)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x12f088cb42532d08fcb423b2d08ceb01d80bc057d80bc05a02b94847e5211d94846652111ce037017809f7017809c00f9c06e029013ee029013801f701780a404f84082021008e1020808403384042019008c101080640238404201d008c101080740238404201d00cc201d00c80470810404201fc202100f80460808403e011c202100f80660808403e0198403e019008c7c23b1f08cc7c2231d08cc742236c07601f00df601f00d802fb00f807403719088d701b807c02f5c06e01900bee01900b801f700f806402f4402200d004c201f008803ef00f803c00f3c03e011007de01f008803ef008803c00ff008803c00f7804401e00bf804401e00bb403a011006da0110068017a0110068016d0088034017d008803401748064022009a4032009002d2011004801720110048016900c802400f48044012007c8044012007,0x9f509df09c909b3099d09870959092c0916090008ea08d408a60879084b081e07f107c3079507670739070b06dd06af06820654062605f805ca059c056f05590543052d0517050104d304a6047904630435040703da03ad037f0352032502f702ca029d02710244021801eb01be019201650139010c00df00b200860059002c0000) else (0x1840be05b00fe102f816c09ff40ba05500efd030817403b840ba04d00efd030817409b840ba05500efd03081740ab840ba055026fd02e816c09bf40c205d02df90308164033840b204900cf90308164093e40b205500ce102c8154033e40c205902ae102c8154093840b205700cf903081640af840b2057024f10308144023840a2049008f10308144093c40a204d008e10288134023c40c2051026f1028813c023840a204f008f1030814409fb40ba051026d042774109bd0425f41096d042534108fd0423b4108cd0422340060020008203e01e00e0041f80ec06e01ffc076037017c101f80ec06f7607b01d806eec0f603b015cd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805f88104062011e20310148046080c4052011e20310168046080c405a011e203101680a6080c405e011c405e029008c101880bc053880bc05a0119784b65e1299784765e119,0xab50a870a590a2b09fd09cf09a109730945091708e908bb088d085f0831080307d507a70779074b071d06ef06c1069306650637060905db05ad057f05510523050d04f704e104cb04b5049f04890473045d03f903cc039f03710342031302af02800251022201f401c60198016a013c010e00e000b3008500580042002c00160000)) else (if page < 3 then (0xed06682b411b620ad04882368413a091046e682b413a08dcd04e824411b5a09d048823724152099044d48264122089be85e6fa171be8586fa141be84b6fa129be847efa11dbe8466fa111fa07b02d80efe81ec0d603bbc85c6f2161bc8506f212dbc84a6f211fbc8476f2119bc8447c81dc0d2059ee06702b80dfc81dc0ae037f207703380dee2141b884b6e211fb88476e2119b88447881bc0ce02fe206f03580bfe81b40ca02dfa07103680b7e81c40da04dfa0710368197881b40d602dfa07103681afc81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029e206903280a7c81c40d2065e206903380a6c2141b0847ec211db08466c2111c205d02c81470817c0ba051c205f02e81670817c0ae01f,0x8b80889085a082b07fc07cd079e076f0740072a071406fe06e806d206bc06a60690067a06640636060805f205dc05c605b0059a0584056e05580542051404e604b8048a0474045e04480432041c040603d803aa037c034e032002f202c402960268023a020c01de01b0018201540126011000fa00e400ce00b8008a005c002e0000) else (0x3f41da0cd056fe83c41da0adf90748324153f20f107482a7e41e20e9064c041fe0e106fff837c1ae09fff06f836c13ffe0e106f833ffc1c20df06bee835419a09dfd06e835419bc20dd0668277841ba0d504efe83841ba0dbe10688324123e20e10688327c41a20cd064f0834419a0c9e1068833c193c20d10678337fc1de0df067f703781a00cf065023809db60cf066832f5c19e0c9063c001820be05e02e016004080030417c0bc05c0280081fe0bf05d82dfe817c0bc05d82c815409afb05d826c077f60bd05d80efd817c0b805b82c814c096f705b825c06fee0b905b80dfc41820b1054f882c415a0a9b105682a4123e20c105882bfc41620af054d882bc152091c105882bc153620af0568247041620af056d882bc15a0a9f107482c4153c20a104e82478414209d04ce0828413a099a104e8264123820a104f82668413e099048e0828413e09da104f8274123be09f04b823f7c13e09b047ef827c136097dd04e826c11b7609f04e826f5c16e09f04beb82dc132097b704f826412f6209104682264411e08d044d7827c12208f,0xc860c570c280bf90bca0b9b0b6b0b3c0b0d0ade0aaf0a800a510a2209f309c4099509660937090808d908aa087b082507f607c70770071906ea06940665063605e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x66028c12004c00864028c12004800860028c12004000857028c12002e00856028c12002c00854028c12002800851827812001e00851827012001c008518260120018008518240026010ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f481a7840c3be05fdd02eed816f5c0afaa055d1028e681372409362031af017d480a68c047420219f00fce80766c0372e0179500ac880463c01f1a00d89004c041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9060c041fe0f9078c041fe0fd060c041fe0fd078c041fe0fd07cff83ec1b60bbff07e83ec177fe0f706b82dffc1f20f705bf883b41d20d1f10778344163e20ef07482c7c41de0e9068f883bc1da0b1f107783b41d3fe0ef06782bffc1e20ef057ff83c41de0cf,0x8e308a7086b082f07f307b7077b073f070306c706980683066e06590644062f061a060505f005db05c605b1059c05870572055d05480533051e050904f404df04ca04b504a0048b04760461044c04370422040d03f803e303b303830353032302f302c3029302630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xc0056028c08002cae056028c05c02cfc054028c0f8028f8054028c0f0028a805181cc051e00a805181c0051c00a80518180051980a80518130051800a805181000515c0a805180b8051580a805180b0051f80a304f01f003df00a304f01e003d4609e039807bc014609e038007b8014609e030007b3014609e026007b2014609e024007b0014609e020007ab814609e017007ab014609e016007aa014609e014007bf014609c03e0073e014609c03c00728c13807300e78028c13807000e70028c13806000e67028c13804e00e66028c13804c00e64028c13804800e60028c13804000e57028c13802e00e56028c13802c00e54028c13802800e51827813801e00e7e028c13007c00c7c028c13007800c5182600e6018f005182600e0018e005182600c0018ce051826009c018cc0518260098018c80518260090018c00518260080018ae051826005c018ac0518260058018a80518260050018a304f026003c018fc05181f0027f00a303c004fc0146070009f0028c0c0013c005181000275c0a3017004eb014602c009d4028c050013a304f00780274609c00e004e8c130018009fe028c12007c0087c028c1200780085182400e6010f005182400e0010e005182400c0010,0xe300df40db80d7c0d400d110cd50c990c5d0c210be50ba90b6d0b310b020ac60a8a0a4e0a1209d6099a095e092208e608aa087b083f080307c7078b074f071306d7069b065f062305e705ab057c0540050404c8048c0450041403d8039c0360032402f502c6029702680239020a01db01ac017d014e011f00e300a70078003c0000)) else (if page < 7 then (0xea015ea0259402b6809400b4809400b680a404b5403a015e805400b54032015c805400bd00c80576013a804fc01a00b9c012007f004801ea00d002ca009002e802400bbb0db3b08d5ff80f805181f00f1f80a303e01cfe0146078039fe03c014607c0387c03c014607803878028c0e6070fc070028c0f8060f8070028c0f0060e005181cc0c1e00e005181c00c1f80ce05181f009df00ce05181e009de00ce05181c009dc00ce051818009df00cc05181e0099e00cc05181c0099c00cc0518180099f80c805181f0091e00c805181c0091c00c80518180091f80c005181f0081f00c005181e0081800a30398103c01800a30380103801800a30300103381800a30270103301800a30260103201800a30240103f015c0a303e00bbe015c0a303c00bab81460730177802b81460700177002b81460600176602b814604c0176402b81460480176002b81460400177e02b014607c0167c02b014607801656028c0e602cf0056028c0e002ce0056028c0c002cce056028c09c02cc8056028c09002c,0xc000bec0bd80bc50ba50b850b650b440b250b040ae50ac60ab40aa20a840a640a460a270a0709e909d109b9097d094e091f08e308a70878083c080007d107950759071d06e106a50669062d05f105b50579053d050104c50496045a041e03e203a6036a032e02f202c30287024b020f01d30197015b011f00f000b40078003c0000) else (if page < 8 then (0x35814609e04c025f5418a0bc05c028f7c1ae0be05c02dc147c20de06e03601a00c1e606b033818e086fd07a8357e41ea0d5fd07c83d7cc147d60a3e7051f2828f7c1b609bd7063825f7c1ae097f506a8317741aa095f506e8357c81b40d606a024b6c1afb60d5d706afe82f41777a0bb04ede82ec15b820bd05dfc82e416f720b704cdc82dc153820b905bfa02f01700b20520253d412bea0bdf505cdc8256cc147560a3a7051d2828f5413a095d504c825674132095a3049d1822e8c10f46085fa07502af903a8157e81e40ebdc0e7d40e7ec0da06bde06d035df02e816ec815402b740b2055fa03d01dfa03b00efa03b016c101e80efc80e406fc80dc033c80dc05304072037,0x83607fa07be0775072c06f006ce06ac068a06750660064b0636061405f205d005ae058c056a052e0519050404ef04cd04ab0489046704450423040103df03960381036c03570342032d0318030302ee02cc02aa02880273025e02490234021301f201d101bd01a90188016701460125010400e300c300a300820061004100210000) else (0x23207401e00e006402400a5040e803c01c00c80480148e81d007803801900900298d8bf20ae0175fa2e882b00597e8ba20a801465e31a8300081748b5209e00f5d02d3827803dc08dda0e00306da35783581a805602a6d836183580ad6a0afe09c00e5a82bf8260031d00e2a0ea07301a80cdcb0e2e0e603371637683900c9c08db20da02d6ec36183680b560012408a043021002400a0030013ab1d041e0070eac72d07501abb583e00f1da8e820f203975707901cb880bae200eb880b6e200db811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746e816a6d41606d315fedc15c09e02f010406e030017808003e00efc04001f40f407403881b80a003c01680477018209d04d0266e20b703c81d00e206e02c00f806e03001780aaf011c07c037010007c03c81d80e406002d015807803801000740340140097f83c81be0d4067824a7407a01f00f007602a00d50018008002080f007002f01047809e03e010007c0340168f01640ae03e010007c03500070030417c0bc05c027813809802000823c05e02d80f807602000f805bd01820bb05b829012982011007802400b1e02f00f804001f00d005ac008003081780b80500104001c20c105f02f017009f0204b80dc03e01800bc054026b001e40e206102f01600a0020b802000e206c0340140061d00e2e0a3,0xf9e0f470ef00e990e670e350e030dd10d9f0d6d0d3b0cef0cbd0c8b0c590c0d0bdb0ba90b770b450ad20aa00a6e0a490a1709f209dc09c609b0099a0982096a0952093a0922090a08f208da08c208aa0892087a0862084a07c0073606fa0662056f052604cf046b041403bd033202ce0285024901f2019b013700e0007c00250000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x23c09e02f00f807602000f807401d5c0a803400f807603801b80c005e02d014803a820ac03e818409a04101800b4019f00e004001e40e806102f01700ae0370107c026010007903b01d00b0038010006402c014e406a03200dc05e0270110048014004e200cef808003e81e80e206501df203501980c805a02a00dc04401f00bfe83541780b805902901335008003881940a004d01c00c0052026e202b80ec03801800bc04c02000f805801d7004001c40dc06802680c2f808003e81d00d805c01e4e0170088024010007802800c0049b01bc0ce03e01c00dc064016e405a02b0088032015009002800db80bc04e826412208cfc07c03d81a80cc06402d008b8814105701ec06002f010007c01d7c04001f40f407103280f3880ae04e00c005e02d00f80740232808c02a013003801800a404c02000c8058023d58e2e0ea07301c40de02f9601c40ca03b01780b65c0ae03700dc06002f014807c01d7d07c02a010007903a01a007803201800a4048019e205f415006801c00c005202000c80238811f05401a00700300148080032008ae04001f40e206e02800f807603001780b401d1807c83d81d00b804c01e00ea038010006402d1905d82b813c06e01f00ec06002f010007c02c00eae04001f40e807103580f8076030017803b761abef008003c81d00e406803001680a804801c0060025e20c105f02f01700a00204001820be05e02e01220409c04001f40e805b01d808003a014bc81d007803801900a403a005f207203501a4052022009002800c0048003e81e80e807103701b00d003c0184c0160088024010006802800c004e406a03300b404a022009002800dc80e206a03480a404401200500180095009001c00c0052026010007402200e002de010007d03c817c0ae0378e01f40e403c01b808804001f00e806802e012006002be81e80f207603881b00b003c01c7101fe0f206f835017c0b8053026c1252c05601c80e206a03300f006002d015008802400a0030013c015808003c81c40d806502800f006002d015480140078030010007403401400880380194107c02dc13008003c81a00b003801b80800337007802000fa071034014008202dea06d033019608ae406a03301900b405602a0088025c80d4066032008802400a0030012de07203501980c8022ac81c80d4066032008a1e07203501980c8022e405a02b015004401200500180097903a00f00700320120052fa07401e00e006402400a5840e803c01c00c8048014,0x1c421bd11b3a1ac91a3f19a8192c191618bf184317ed177016e5168e163715c8156414f514ac144a13d9138213111279122011d6116510c010420fc40f2d0e950df00d660d4e0ca90c530bfc0b8c0b280aac0a2f09c0095108d5084b07f4074206d30655059604ff047503dd036c033002c10252020801be0174010500ae00570000) else (0x50410007d03c819c07c03801b80c802dec07e03c01dc0de06a03201580457809702000fa07903380f807003701800bc0557c04001f40e806b01e00ec05b1e04f00f804001f00b00340177809402dc15008003e81e40d003801b80c0052024a082ec10007d038810407602d00af2035019006e0290138048014004c004001b008203e01e00e005a02000e80680237c09602ec10007d03880f0076030016806ef808003e81e40d603c01d80b78814104001f40ca03c01800b65807d03580f007603001680938813602c815c0820269402a00700300148098022005bc02000fa07902b80e006e019bc04601f00b704001e40b003801b8094040019b704001e40b004101f00f006e0270100066f011807c02dc10007902c00e006e02000c8022f811c07e02ec13808003e817007803b012808003bb00b8050026412c094bc03e010007903a01c40c204901c7c038010007d03c81c40c205c02801240700209e04e01780b803e01e008003e01d00d0038019fe0f2070837c1a8092b003800fa07103081600a002000ede010007d03c81d80d0038f506e028013a08cc8054026011208604278833c17c0af055029813f1e04f018409e03e010007c02c011e204780fc07903901800b4059020808003e01a00c804b801b80c005d8274130094048023004001ca804801a00c204901c00c0052019008803b0013c0980480184080021c0048014008203e01e00e005202000c80440193c05e02c00f806e029010007c0320110074b807c03701800bc0540290076e03600f007603701800bc05a029e046b1e2031408bc408f00f804001f00c8038017f00c004001e40e8068030810407c03c00cf702f815e0aa053023b3013809004682281099e0be05b82bc1540a9048fe02000fa06c02a80f007602000f80768209c03e80f007003201800b404001d002de01f008003e81e40c205701c00def80fc04001f40e806102d80f00777c08e027010007d02d80f007602000ec600c204901c0064028011e2013c08203001000440180088e01840aa03b00f8077701780a004e82681191004801c40c203000f804401c00cf005602000e206e036014007803001680900197c07e02000fa06c030816c07803bc004001e40e206e028010407c03c01c00a6800c005d820008203e01d80e00238008003c81d80b004101f00f006e01f00cf883841bc0dc06c02838010007d03d01840aa05001e0080033780b005682a814808c,0x1bbb1b3d1acd1a3519d1196d18c8185717e8175116c6166215fe159a155014ec148813f0136612ce122911e0116f10d810410ff80f870f300ef40eab0e550de40d320ca80c1e0bc80b310aa70a4309d409bc0999093508ab0862081907c3074606bb064a05d9055b050404a00456040d039c03050294020a0199010f00c600490000)) else (if page < 12 then (0x3b817c0b005782a814d2c03600c005a02a0064001c20dc06c0340141d00d80648318188088e806c03401920c40447403601a00c906302236017009904b0250111a00b0050024411c088e106f03701b00d00506c02e014009904a02238014209e04e0260121c00c005082781380908003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fb201500900448218109d00b805802a414c0a4f807803a41cc0e40647c03c01d20e607202a2a01300900448218109d80bc05682a814808cec05e02c015a0aa0526602b012008d04502136018209d04c8222000fd07d03b01b9f00b705702b010007903881b00ca03e01e00ec06e03001780b401d10048014005a0200088038011fe0fd06082dc1600408f02780bc03b010007c02c00ef003c81c40d8061028010407c03c0148083800f206102e01600a004101e00ec070030010007e3e09c04001f40b603b0100076c20bb04e02000fa06101d808003a00c8c01840ae03701000640111c04e01840b603b01000740290007d03d015407602000f80763809c03e818407602000f8074033c407083041600408e00ec03e01d00c8032a010007d03c819c06e0300148092f008003c81d00e206701bd601f40f206501e00e006002d01500a404d0007d03a01ac0760300168092000fa07402d80f807803b0150076c00e004001f40c2057010007402f2c05601f40ca03c01800b4055c405701d806002f014808003e019008de0100079038819c0b00378802400e2061018008002200e0047403601a00c906303130015008003c81d80d004101f00f0070030014809b00150080034010407c03c01c00c00520260125e02500b704001e40ca03801b80c00532e05700f8076030017809802200bbc04a015008003c81d80d003801800a404dc409701ac07c03001780a403e011bc04a016e08003c81d00ca03801b80c0053c409701c40d603e01800bc0532c03881ac07803b01800b4049e20ee05f02ec15e0ad05300baf008003e81e40ce03801b80a6f808003e81cc0b803c9600f0076030016809002200b8f00f806e02000f8068022007,0x17f617ad1763171916d01687163e15f515ac1563151a14d11488143e13f413aa1361131812cf1286123d11f411ab1162112610e910110fad0f640f000e760dd20d6e0cf00c990c350bd20b610b240ada0a6a0a130989092608b6084507e10763070c069b065205ae051704990428039d032c02a1023d01d90176011200c800640000) else (if page < 13 then (0xbc02000f207603a01600715803c01800b205602a0122f808003e81e80e806c01e5f010007d03d01d00b803cb701f80e006f035019809d6004001840bc0580280082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900197804001e40e806802c00e2f008003c81d80e806801c4400a003000880380180088f017807c01f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0075c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b807c03001780a804c00e880140060020008803801110018008002200e00600223805c01e008003a01a0064400a0030010004401c00c8c016007002000c80500111801c008003201600a00223803c01000740340140064700b803c01000740340148e017007802000e80500191002800c00400110060022dc15e0a90520244111c20c105f02b4152040e806c03341920c60446e02f014009d04d02537017809d04d0250119e00ef075039819c0ae8c016004001900b0022020fc07c03c01c00c0bc050027413409404670030014209e04c0243801800a104f02701319c0ae04f023c114086ae04f024011e08a0437802c415c0ac0540243c01800b105702a0121d00b80548298148088ec06e034019a0c40467803001620ac0540243c01800b105702b01210007c83d81e80d805c7c83d81e80e806c02e2000f907b03a01b00b8be02000fa07a0360173fc1f40f6077037817dfa0fa07a03b01b80bc8003fc1f40f607702fa5006801800a404c008bc02000f20760340163f01c00dd06d0350199a00b00488238118088,0x142413cd1376131f12c81271121a11c3116c111510be106710100fb90f620f0b0eb40e5d0e060daf0d580d010caa0c530bfc0ba50b4e0af70aa00a4909f2099b094408ed0896084d080407bb0772072906e00696064c060305ba0571052804df0496044d040403bb0372032902df0296024c020201b90170012600dc009200490000) else (0x2800c004001040760370184b00fa07101d80bc05a0299400dc06002d01480980117c04001f40e807103580ee5803c01800b4054011002cb007803001680a803a0058e00f004001d00d004400b1c04e017008201d00d00663c04f02080dc03e01a00cde010007903b01d00920388c81d00b805802a81100291c02e00ec04001f00e8052f808003e81d00c204d016f101fe0f106082e015bc407e83c41820b80585e010007903981a00711c016808003a01a002dc02b41520a60488223601920c10548274133c407f83e81f20ee06f5e00fa0790308124053fe0fd07703781820bbe106082ec15e0a90204b007602f01680a40190007e83e81d80b9ec05e02b414608cf106682b415209ddf04f027013608ada04f027013608ad404e026012a084fc07c03d41c80d48003fc1fa0f406e02ef0016e0ae04f017808203c01b80bc05402000f8046f011805b8260100079034016007003701000670015004101f00f006002901300900320119001c00c0052026012008002200e00600225011805b82a00d003701800a404001900460014008203e01e00e00600200088030011f808003e81e80e806102e01600a003c01056020008203b01c00c005e02d0120080019f808003e81d00e206e0308134078030a082ec10007d03a01b00760300168092000f207603a01840bc05802800e00418008003081780b805002080f80600208003c41dc0e8068030015c0a804800c30013004101f00c004001d00c80580110007d03a01c40c205e02680f00411e02f00f806e02000f8068033c80b4056011007402a00a003460092038010006402c014bc02000f207603881940717804001e40e805701c005e3006102b80dc04001900a58010006102e015c0a00208c00dc04001900a004400f2e02080dc05e02a008801e3805c01e008003a014005c700f605b01e008003a014be01f40f4074038818405b1c03e818404001d00a0033841820be05c02bc15a0408003841820be05d8264081fe0cf05f027c13409604743809c02e008003c014006,0x173a16e3168c163515de1587153014d91482142b13d4137d132612cf1285123b11f111a7115e111510cb108110380fef0fa50f680f2c0ef00eb40e780e3c0e000db60d120c7a0bf00b660adb0a5109c7093d08c0084207c5074806ca064d05dd0579051704c00469041203bb0364030d02b6025f020801b1015a010400ad00570000)))) else (if page < 16 then (if page < 15 then (0x3811abc1ae05a02a70028c1300410108077ab07102820ff07e83d01c00dc06002f81780a805182600f206902d01600a802000e805376071028206102d00f804001f00e806b8810007f83d81b60d405e02e0147c409704781e00ae05182400e006e018008003e01adb46af0e205e41ac0d4030808003e01d00d7101f20c0051826408003fa083f014609e03e01840b403e01d808003a016bc03f01e00c805181e40ec05802080e2f007d03c81d80b004101c7e03c01760b0056828eb81580a30480104063c407f83581a80a3050027c133b68d5e5800e205e41ac0d405181f403e01d0090047e01900b8054828c111fe0fc05f02f015e0ad0518247fc1fa0f4070836c1777e01700a304401e40e2069b0011c05180b404001d00d004801a006f0054028c13c079034807bf014609e03e01c80c205f02d0152f808003e81e80f205c01e7101ec0a304f8267a01bb4147c582f00e404001e40d005a02c00e006f7803c81d80e807102c00df880f007002b814609e04001f80c0030fc07803801820be05c02c414609e04e01b40c0040e0051827812002100efe03e01c00a303a8182e008003c81c40d806101800a4023f00a805180e406fe00e0067028c13c09003801b0078030016809004001dafc0a38c016006e02000e806402de80c10518274133c407b03041700a304b47007802000e806803200ce046af0be03f01ac08003e81e40c205902b00ef8817c08003fc1dc0cf057028c10007d03c81dc05dc408003c41c20c105e02b814602ed60687067033010007d03a01c40d005c01e00c3880f2070829013a09904a02481191e01f00dc03e01a00c804401dc407903b81c20d706a033c1940c904971023c041010007c0340190077101820419401e40ca03801800a404d1804c016008201d00c805a5007103380dc0600290124600b0037010007c032014a080ec06002d01000740177c04001f40d806102a80f38812e038819c07c02f016c700fa05501d808003e01de202b805e02d00f80740231c03e815407802000e806a5c04f01f00c005e02a0134a006e03001780b40520089401c40ca03801800a404d1802c00dc04001f00c8022f808003e81e40d806b01dc7009a03c0100074034014,0x193e18ff18b6179a171a16a91604157715201488140a13b3136a132112bd121611cd116a112110c810480ff20f820f2b0eee0ec90e490df20d740cd00c870c3e0bcd0b910ae00ac80a710a3509eb099408fa085507e4074a06d9067505f705930570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0xe203e010007902c00c005e02d0148080032008b00110051814006002f01680800240110047c03c01820b805682a4147d0038811905181c407003001680a4011c407c02a010007903881840600290100064011c407c02b81500a304802000e206101800b805202000cfe833415a0a3048fc835c17c0b805b828c13f7e01500a30480064013c408003e41d00da05c028f4303e41520a300c8044013bb023006102d00dc04001900470235784600c205a01b8080032008b000a30480042d4871015e0a304880b003dc407c02a010007903401600600290100064011c409483e010007902c0080032008e801c408882b814607101800bc05a012008fc82e01600a90518260121c401800bc05202000f8064017bb038813a08f0460146080030810405201f00c8050025f00af051823c0f004e00f7c038014609802c815e8207902a80f00700320120067880d9051f883241700a90518223880f804001e40b004100c8044011d00b8054828c123c409404600b00410148064023c405802bc14609f048f101000580248104032016008f102000e10608274081c0c147fa0f905d82e0146094e820fc05181f30010005802080f006e01f00c8053880c005181f80f80600200073811abc38817804c02000f2068030816003e01a00cf102f00a804001e40e205802080f8053fe0fd07c83701771e030815c07c037010007c0357807f83f41f40de05f02e014609c04402000f207402c00e0039c405802bc14608e8c016005201f00c8058023c407c02000f207403380f8052016e205e41fe0c005f02a014608003e81e408002de006d82f81760a303f0180039c407f83e4146096ff06d82f81760a304efa02f016e0a304e82663005802a80dc04001f00cf5637685f014608003e81e40d20660308154077c08d5e05a02b0153880ff07e828c1351807403001700a9051816008003800e8067c41800bb051827012004001880a7e41e20b805802a4147c08d860d502d015bf41b60be05d828c13fc4054828c13008003c816008201d00cf1010007903a016008201d00cf1023208003c81600920290047101fe0fd070836814607cfd07d03e01e80f107003701800bb,0x18c01828179b174516c5162d157b153f14e9149d144613ed1387131412e2128911f1118010f3109d10390f850f2f0ee60e820e5f0e160da50d690d050cbb0c570c0d0bf50bac0b7a0b0a0aa609ff0981094508e1081507d8078107100678061505d8058f054604ef0455041603d9034e02de02950256020d018f012b00c700700000)) else (if page < 17 then (0x3880e106a028c13a099fc05181f00140060027c83541780b8051826788100078838415e0a304f02601200400180080032011e2038415c0a8051827812004101800a004001c00cf10282100078838415e0a304f02601200410180067880a304f02400ec03e01800bc05202000c8058029c407e03841820ae051827812007c02000a003be20c005b828c13009002000c405fe20bb057028c13809002080c7880ac051827807c03001780a404001d00c8044011e20bb056828c119c407883841820af0207101e20af051823b880f105782b414609e0487882ec15e0ad05182701212803881940700300148022c0071015c0a8051827813006e01f00c005e029010007c0320120045800a0828c07603801800b405202000e806803201600971023c03e017808003e019005d882b414609e01400780211c01e00ec04001d00c8044017f20a300c8044014009ba20f90518220090028e046af08c01e40b4037010007c032008e2050415006801800a404001900451827003800a0030012b014602c00c80440140098e00f007602000e805002200bb000a300c804802200a004d800e204782300a302d80f804001f00c8048022008c105882b814602e0140043e01900b8054828c130090e202b813c06e01f00c005e02000f806402801100471015c0a8051827813809001f00c0040019004f1014609e04800c005e0290100064013c407c028c13807803880c005a029010006402c008e204b025011807883801620af051818008203000cf1025812808c03801500a304801800780300168080033c408003c41c00c105c028c0c003e01800bc033c40bc04601f008003c81840400190047882e01600a905182601215c0a805182400e2031dd805a02b01538a03900c960413801cb0209800c6ae0660132fc02b00597e0150028d5c0ce0276c206a01532e03000818d015c02ed0c0c8024490240114086042004802000a00300137603681ac05a02b57f04e0260038018e2c0e407001900c1e20c105c02a41460980485702000f2071033816007c03701800bc0557e01e20b8054828c032011004f101f00c0054028c12008003c81c40c20400180080033c408c03e01500a304f02000f20580180080032008,0x194218f818af186617b4170f166a15c5152d14bd145a13b51379132f12f2129b124511ee1113105f0ffb0fa50f410ef80eac0e2c0dbb0d720d1c0cb80c5f0bb80b620b0c0a6709cf095108ac0807075506bd063f05e905a0056e0549052404ff04da04b50490046b0446042103fc03d7035a031b02dc029d024701bd015700a50000) else (if page < 18 then (0x1c40a083f01580a8051827813809002f010406001d0075f80e205041580a304f02700fa041018008003a011e202c015e0a304f02438811e07c02b814609e03c01680a803e0100074023cb42820a805182000fa07903880ec07178054028c10007903981c4071c407e030013808003e815408202000ed041fe0de05f02000fa07903881940780380187102820f105602a014609f04e026012004101800478812c09404702300ac054028c1380980480104060019008f1028210007c03c01bc0a304e02000fa04100e7c03c016e0b0054828e3811807c030014609803c016808203e01e00dc06002000e806402200ae204a02300fc07c03c01500a304c01f0060020008fc02a014609803c0044013f80a805182600f8011004f101f20e10518202000e106f03601a00c004f0260121c407802b01500a304f02701300900380083880fc05602a014609e04e026012007c0107101580a8051827813809801f00b0040011e203f01800a304f027013008003d01d00b80410107101fc0a3fd07883001780a302000c405e011e203c41800a3020007c02200fe203501460a004e8267c41800bb051810003a011006f101fa0a304e82641231c067028c13806102d015809c03b00fc401c00ce057028c06002e010007c022008a304e02400c2041010c401f80e006602b814609e04801f00600200067101f80ae056028c13c09c04801f005fc00a304f0240082021e205041c00ac05182000fa07403801980c0051027013009003c0187e038014609003e0104043c40a083f015c0ac051827813809002080c003c01de205041f80ac054028c13c09c048010406001e00e803b8014609e04e0104043c406f835017c0bc05c028c13c09cf807802a014609e034807b741b60be05e02ec147e00c0057028c120040018f101820b805802800811104001f40f407902d80f807801f00d005801de40e206102b814007c037010007c0350006102d814007802000f807403400c8003081700ae05001f00dc04001f00d51827013208903c81c40d201ce203e41c00a304c8240080021008f0030014609c0200084023e40ec07103081540780370100074035c4080030413a099e203501820a304e82677c1b60be05e02ec14609e04e4781f00e106082f81700a304f01e008003e0160080034016008c701fa0c0051810007802000e8068028011d805b827c13a099d5c0fd051807402200dfd070028c11806002600b3880fd07c83501700a304ff102820fc05181f00ec05002080c005202000e804401e00a8e03601800b804c82580a004101f00ec070030010007402200b8803f01c00a303e01c4060029010007402200e,0x1e1d1d6b1cc41c7a1bd51b551af11a7319db1936187717df179616b0160b15b5155f152214b11426139b1310126b124811d81174112a10c7107d0fff0f740f2b0e930e150dcc0cf30c9d0bf80b460afd0a8c0a3609ed0997094d08b5083907bc073f06dc066b06150599055c051204af03e30358031c02d0027a0223016400980000) else (0x7020e2047823011007082b813a07902d0164082030014807c032011e205041e20e1051827413008003e810406001ee205041f00f1070828c13a09803c0104061c407e03841800a304001f0082030e203c41c20a304e8247880fc07803841800a30400104061c40a083e01e00ac051824410007d03c00f0061c407e03c01c20ad05182741234104001f40f205b01f00f007602000f805ac007102820a302d810403e01900900478814107c03c01500a304c02000fa07902080c005202000f804788141054028c13008003e81e40e203801800a4040011e205f025011807c03c01500a304c024010007d03c00e006002000ff102820f807802a014609e04c024008203000f7400e205e025812805182000f207102080c005a029e204781f80f805182000f804100f8064023c4070828c13e09de203841800a304e0203811abc2f008003c81d00d005a02480df961bb438817805182000fa07901800a404001f00d003b961abc2f817805182000fa07903881a00b403c01b80778817c08e03e01e00c005182000fa040018008003e01d008d800e203e014608003c81d00e2057014808003e01a0090044009abcb001c407e03e014609c04001f40f201d00c8048023c408e83e010007903a016007802000c8053811abc0f205a02c8067ab1bb438814106f028c10007d03c81c4078030e204001f80f8070835c1700a304e0263880fc07c03c0146041018f101f80f807803001580a304f027012208002080c004001de203f01f00f006002f015c0a8051827813808003e81b00820300100077881780b804a01f80f0056828c12208003e01e4070030e205041f00f005602a014608003e81e00780308f017807c03b010007c03a016,0x139b12c01228119d112c10e210710fd90f750eea0e6a0d9e0cec0c130b7b0ad40a490a0c09c20942088e07da071b064d0599050e04c2042803aa0353029401ae00fc00640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1186 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7660 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank) i else 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000410100000000000200000000000040002000000002000000060000020001020082020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7661 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7661 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7661 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7661 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7661 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7661 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7661 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7661 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7661 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7661 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7661 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7661 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7661 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7661 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7661 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7661 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7661 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7661 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 34, refAt (1152+i.val)<7661 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1186) : refAt i<7661 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7661, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1186) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7661, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1186
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x121823980486086a0121821880486085e0121821680486102e0121821e8048608820121822580486088e012180568048611be012181958048604ae01218135804860472012183db80486052e01218177804860fde0121842e8048610ea0121812e8048604b2012180908075e0d4e01d780ef80c7a004f044d0013c234c004f04490013c0724004f09210013c1e7c004f05910013c012c004f027b0013c205c004f043d0013c1104004f044b0013c111c004f09230013c0b6c004f00ad0013c095c004f026b0013c08e4004f07b70013c237c004f032b0013c0e7c004f038f0013c0f44004f07cf0013c1efc004f03ef0013c0ecc004f03ab0013c076c004f03c70013c0d74004f087f0013c0eb4004f01a30013c155c004f01e50013c1ca4004f05ed0013c18d4004f01f50013c08d4004f022d0013c08ac004f01730013c08dc004f024b0013c0c7c004f011b0013c075c004f0027025dc198409770147025dc247c0977015b04534075e049601d7831e8075e019e01d7801f8075e064201d7820c8075e03ae032281aec1efc06bb053101aec110c06bb043f01aec11cc06bb043501aec10c406bb042f01aec10b406bb081701aec10f406bb044101aec12f406bb035701aec112c06bb044701aec0b6c06bb00ad01aec0cac06bb039f01aec0e1c06bb038f01aec0fbc06bb032901aec113c06bb029701aec13cc06bb03e901aec0ee406bb03b301aec0eac06bb03a901aec0e9c06bb03a501aec0aa406bb002b01aec011406bb05e101aec16bc06bb04bb01aec1b0c06bb03c301aec08cc06bb05ef01aec057c06bb016301aec120c06bb069301aec191406bb035d0421c1164108700190296417be097a05ef81cf817be071e05ef83df817be07da05ef81f5817be07d205ef837c817be08aa05ef8230817be08be05ef826b817be022a05ef80ad817be12220664825dc113409770449025dc234c097701c9025dc0ee4097703b5025dc0f54097704bb02f7c0ffc0bdf026300e041786008a05e1822581786088e05e1805681786029a05e182f0817be108a05ef800c814b20bc3014d02f0c05240bc3004502f0c112c0bc3044702f0c02b40bc307bf02f0c210c109d04bb8022812ee086204bb8217812ee085a04bb8225812ee088e04bb8056812ee073e04bb81c3812ee0f7e04bb81f6812ee07d604bb81f4812ee0b5e04bb82b0812ee0cc604bb834d812ee0f1a04bb83ad812ee08be04bb8115812ee08c204bb822a812ee0df204bb80af812ee02c6084280edc113403b708d300edc112403b701c900edc248403b7079f00edc164403b7004b00edc09ec03b7081700edc10f403b7044100edc095c03b7026b00edc08e403b707b700edc237c03b7032b00edc0e7c03b7044700edc0e1c03b7044b00edc0e3c03b707bf00edc14c403b7044300edc10fc03b7047300edc10d403b7092300edc0b6c03b7032900edc0a5c03b707cf00edc0fbc03b703b300edc0eac03b703a700edc0e9403b702ef00edc047403b7087500edc0aa403b703c900edc21fc03b703ad00edc068c03b7024d00edc079403b7072900edc17b403b7022d00edc08ac03b705e100edc091c03b701f500edc092c03b701d900edc076c09770323025dc1cac09770321025dc008c097700ed025dc198409770147025d407d60bde01f580fa817ea019f00cf049cc04a41273063d049cc04cc080508778223821de070e08778225821de0892087781f5821de07d20877805c821de02a60877847b821de0b2e087782308117a10eb044b043ac111c10eb00ad043ac0e1c10eb038f043ac1efc10eb002b043ac011410eb07ef043ac132410eb07e1043ac131c10eb0911043ac056c10eb0413043ac0e540ea5059184698164604d207828025c2484009709230025c1134009703d10025c237c009708d30025c1f3c009704490025c0edc009703b50025c0ecc0097004b02c8c09140b23090b02c8c08940b23093b02c8c23ec0b23076702c8c17540b23008b02c8c0f1c0b23082d02c8c177c0b23087f02c8c068c0b23021102c8c07940bf5008b82bc8022e04ea008b8045809e20af3008f02bcc025c05d90145814480516011e031c8025c1134009709210025c0f44009704490025c234c009701c90025c1f3c0097044b0025c111c009703b50025c0ecc009703a70025c0e94009709390025c08940097093b0025c24f40097004b00a2c0f24028b087f00a2c0eb4028b01a300a2c155c028b01e500a2c17b4028b063500a2c06fc028b05fb00a2c0714028b01df00a2c1824028b05e100a2c082c028b020f02ef4012e1242004b849d8012e11a6004b81128012e088e004b82258012e0dfe004b84918012e089a004b81e88012e11be004b83e78012e0892004b81f78012e07d6004b81d58012e074e004b802580516078e0145841680516107e014580d38051603be0145846e8051603da014582a78051603de014581fe8051607ee059c8025c2504009708df0025c24fc0097093b0025c234c009702250025c02fc009700b90025c02cc009704470025c0e040097044b0025c02a4009709230025c13cc009704490025c012c028b026f00a2c09d4028b002b00a2c011c028b087500a2c09e4028b006100a2c20e4028b00a300a2c1c14028b0145035b4012e1282004b846f8012e127e004b81cf8012e1276004b80b48012e02a6004b805e8012e0172004b82238012e0702004b82258012e0712004b80548012e1246004b82248012e0e76004b81f78012e07da004b81f58012e07d2004b8025815e6056a05798232815e6054605798227815e6085e057982cb815e60b0e05798218815e6086a0579821c815e6087a05798220815e6097a0579822f815e608c20579822a815e60af2059182c8821de054a0877843180a9a009709410025c012c10ef08df043bc24fc10ef093b043bc234c10ef0225043bc02dc10ef00b3043bc02c410ef044b043bc0e2410ef0447043bc02a410ef0923043bc08e410ef07bf043bc00ac10ef0875043bc24cc10ef087704a1c250c0f51) (ReplayFast.packedGroup 3 0x1d7811a8075e0a0a01d782fd8075e045a01d781158075e046e01d7812a8075e049601d7832f8075e007e06608090c234c0243044d0090c1124024301c90090c24840243079f0090c16440243004b0090c009c024303270090c0894024309230090c0f44024308df0090c1f3c024303ef0090c0fac024303ab0090c0e9c0243012100ebc0f1c03af082d00ebc20fc03af01a700ebc077c03af08dd00ebc07b403af054f00ebc07bc03af03fd00ebc0fdc0b39012182268048611a60121822480486039201218490804860f3e012182c8804860096012181548048604f60121801380486064e012181128048612460121816d80486008a0121843c80486061e012183df804860a620121822180486087e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2782238009e1242002784918009e089a002784698009e0892002780e48009e0f3e002782c88009e00960027816d8009e015a002781e88009e0f9e002781f78009e0766002781d58009e04f60027801380486064e0121811280486119e012180908075e079201d7843f8075e075a01d780d18075e0aae01d780f28075e0e5201d782f68075e0c6a) (ReplayFast.packedGroup 0 0x9e0896))))
def a0 : List (Nat × Nat) := [(19,0x7101c20c00518240100030), (37,0x7101f80e1060028c100041), (69,0x15c0a80518240082031), (103,0x10007d03881a009a0300100044018008), (162,0x3f015c0a304801f0082031), (250,0x1fe0e106e03601a00a0), (430,0x3880fc07c03001780b8051827813008003e81c4080011), (700,0x15c0a80518104062011), (712,0x1c407e83841b40a3), (752,0xd5e5800e205e414607900f8064024011), (759,0x75635785f02f00a304001f40f207103300ec070019), (1083,0x37687102820a805182000fa0790388198060029)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b500d2c0914034b07c100d2c1024034b04b700d2c237c034b044b00d2c111c034b01a500f0c09a403c3090d00f0c0ffc03c3073500f0c098c03c301db00f0c02b403c301e100f2c0b3403cb08db00f2c0acc03cb02f500f2c0dac03cb068700f2c00ac03cb0873018b4078603b601e1801380786089201e181e2807860e4201e182268078611a601e180e480786045201e1834280786079a01e182048078611be01e183e08078604d201e184868078607fe01e1839a8078604c601e1822580786071e01e18223807860e7e01e180e580786047a01e1825b8078609e601e183df807860e7601e180f080796101a01e5813780796056e01e5841180796051601e5823280796054601e5801a80796073e01e5821780796023a01e58218807960cc601e5821a80796029601e580b780796096601e5821c807960e1a01e5828d80796122e01e5821e807960f2e044080f0c076c03c3002700f0c112403c303c500f0c1c8403c3044d00f0c234c03c301c900f0c08a403c3068500f0c0f3403c3040900f0c237c03c307c100f0c09a403c3090d00f0c0ffc03c3073500f0c098c03c3044700f0c1cfc03c301cb00f0c08f403c305b500f0c091403c304b700f0c112c03c3002b00f0c077c03c3039f00f0c078403cb02bd00f2c047403cb066300f2c052403cb014f00f2c1adc03cb000d013840786073e01e181d280786074e01e182ec807860f7e01e181b58078609ee01e1825a80786122201e1822080786087a01e1821c80786086a01e183f7807860eb601e18322807860292066280efc111c03bf002b00efc112c03bf00ad00efc1c8403bf044900efc0f1403bf044d00efc234c03bf01c900efc0f3403bf022900efc072c03bf023d00efc1a1403bf05b500efc091403bf07c100efc102403bf04b700efc0a1c03bf02d100efc238c03bf02f900efc068c03bf003500efc20dc03bf004104484076e04d201db80138076e0e4201db82268076e089201db84698076e039201db81148076e0d0a01db83e08076e078a01db81e68076e081201db825b8076e11be01db83df8076e0a6201db82218076e087e01db821d8076e086e01db82198076e0e7601db82158076e057601db82378076e08e201db81478076e05ce01db81398076e054201db82188076e085a01db848a8076e086a01db82208076e087a043880d2c111c034b08df00d2c1cfc034b002700d2c1c84034b044900d2c0f14034b044d00d2c234c034b01c900d2c0f34034b022900d2c072c034b023d00d2c1a14034b05b500d2c0914034b07c100d2c1024034b04b700d2c1f3c034b044b00d2c012c034b079500d2c085c034b078300d2c0f9c034b075d00d2c078c034b05e300d2c1794034b026100d2c0fe4034b05cf00d2c098c034b025d00d2c092c034b025b00d2c0244034b00ad00d2c069403b702cd00edc236c03b7028300edc0acc03b702f500edc1a1c03b7036b00edc003403b7083d018b40696089601a5822380696015a01a582268069611a601a5846f80696004e01a5802580696042e01a58114806960f0601a580f1806960b9e01a5812d806960f9e01a583ca8069607ce01a581fc80696049601a5822480696039201a582f28069604ba01a582f18069604c601a583ae8069604c201a5812880696046e01a5839f806960e4201a581e280696079a01a580e580696047a01a58342806960b6a01a58122806960f8201a5825b8069604ae01a5832a80696026e01a5809a80696027201a580ab80696034601a58331806960cfe01a5847a80696023a01a5820b80696057a01a5815180696052201a581c68069606d6042080d1c1cfc0347028700d1c0b44034702b700d1c238c0347036b00d1c00ac0c89009181738024605c6009183ab802460caa009180ab8198a009707210025c1124009703c50025c1134009708d30025c0724009703cd0025c08a4009701cb0025c08f4009706850025c16d4009702450025c1f04009704090025c12dc0097044b0025c111c009702d30025c2434009708d90025c0ba4009702b90025c0bec009703ff0025c1a1c009700ad0025c0dac0097002b0025c1cd40097031d0025c098c10e50027846f8009e089a002782248009e11a6002780e48009e1242002783cf8009e0b22002780258009e004e0091812280246011a0091849d80246064e0091849a8024611d20091817f80246012202ee8046c0914011b09230046c1134011b03d10046c234c011b07cf0046c1124011b03b70046c0ed4011b03b30046c09ec011b08fb0046c0c3c011b08ab0046c21bc011b00890046c02340347022500d1c0f240347087f00d1c068c034b02ff00d2c0bbc034b01e500d2c1754034b05df00d2c08440bf50027812b8009e11a6002781358009e12420027811c8009e089a002782248009e0392002783cf8009e0b22002780258009e0f6e0027846f8009e0656002781cf8009e088e002781c38009e0896002781c78009e004e01a5849d80696064e01a5849a8069605fe01a5809580696034a01db80eb8076e05de01db83d28076e023a01db81ba8076e0aea01db803e8076e02ca01db83378076e014a067a80ebc0f1c0f9101a582268069611a601a5822480696039201a58490806960f3e01a582c880696009601a5801380696127601a581938069604ae01a5813580696047201a583db80696126a01a5817f80696025601a580d28075e11be01d781958075e073e01d782258075e071e01d7840b8075e087a01d783e78075e0f7e01d782988075e07de01d781f68075e07d601d781f48075e075601d781d48075e04b201d782ee8075e03c201d780fa8075e04a601d780f28075e03ce01d782728075e0e5601d781ed8075e064201d782498075e02da01d783928075e04ba04e68090c205c0243043d0090c11040243032b0090c0e7c024304470090c0e1c0243044b0090c0e3c024303ef0090c0ca40243044f0090c1134024304490090c234c024301c90090c13cc024302ef0090c1e940243011d0090c1e9c024303750090c132c0bdd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1e180ec8078610e202d280ecc234c03b3022900ecc113403b3044900ecc072403b307cf00ecc0fb403b303eb00ecc1e5403b3021700ecc1e0c03b303e700ecc078c03b305e500ecc0fe403b301d903184076e004e01db83908076e089a01db82248076e11a601db80e48076e045201db83428076e078a01db846f8076e079a01db825b8076e034a01db841f8076e0da601db81208076e0f8201db82048076e0f9e01db81f68076e07d601db815d8076e03b601e18438807860f2a01e1810b807860f0601e181f38078603c601e182f28078607f201e180ec818c2034b002700d2c1c84034b044900d2c0f14034b044d00d2c234c034b01c900d2c0f34034b022900d2c072c034b023d00d2c1a14034b) (ReplayFast.packedGroup 2 0x3db039f00f6c111c03db038700f6c112c03db002b00f6c0dac03db04f700f6c12d4122101e7821a8079e102a01e782188079e103e01e782178079e0e1e01e7821681f9203cb028700f2c0c6c03cb070f01854078611a601e18114807860e4201e183e080786089a01e1822480786039201e181e280786079a01e1820480786096e))))
def a1 : List (Nat × Nat) := [(19,0x1c40708300146080), (37,0xe203f01f00e106082a014607c), (70,0xe203841800a304e8240080031), (72,0x1f00f0054028c13c08003b01d00dc06c02800e006001e), (144,0x3880f806002a014608003e81c408003e01800b4032016), (209,0x4601f00a8051827013009003c00dc04001f), (210,0x3880f007082a0146080), (235,0xe805b82a4146091), (236,0x1c407e83c01c20c906082b814607c), (237,0x3880f0070828c10001e), (239,0x3880f807083041500a303c01c403e019), (240,0x1c407803841920c1057028c0f8028), (242,0x1c407c02b81580a304801e003e01d), (243,0x31a071015c0ac051824003e01d), (246,0xe046af0e203e013809804001f40f2076010007c03a019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb70107c02ec041f020f0204c08a4081302250204c0f9c081304670204c0b2c081302710204c0b34081302bd0204c10bc081305430204c10c4081302c90204c10240843061f0210c11e4084307690210c1bf4057d040982248102611a6040983d0810260312040981e581026089a040980e48102607de040981d58102611f604098102810260c32040981e78102610f6040981ed8102611620409810c81b6207f300ff020940f9e088e03e7822580f9e015203e781c480f9e070203e7801380f9e047603e7845980f9e015e03e780b480f9e016e03e7805a80f9e089a03e7822480f9e11a603e780e480f9e0f7e03e781db80f9e076a03e7801a80f9e11e603e7848080f9e0a3603e7832980f9e083203e7811780f9e04ae03e7822080f9e103603e7821e80f9e087203e7821a80f9e086203e7821780f9e085a03e783f280f9e004203e7840a80f9e040a0528812bc12f404af0797012bc040408d90225811d8089604520225811280b4a045308d30114c1124045302130114c1134045301c90114c0ea4045307950114c085c0453021b0114c1b1c045303e702f140896016e02258469808960f420225811a8089608920225810980896089a022580e4808960896022584808089604aa0225810880896042e0225810d8178a042300b70108c24040423023b0108c0d24042300ff03b74083e03da020f811d8083e11a6020f83d08083e046a020f82248083e0796020f82268083e074a020f80f78083e07fe020f81ea8083e0d8a020f83de8083e05a6020f803480ae203db044700f6c0e0403db044b00f6c0e2403db00a900f6c234c03db07a100f6c08d403db044900f6c084c03db002700f6c1efc03db073b00f6c10ac03db01ed0107c09a4041f01ef0107c1d44041f08b30107c0aec041f046f0107c0b84041f02730107c0b8c041f00af0107c23cc041f04310107c03e4041f00d50107c02d4041f01110107c05a4041f04350107c1a54041f051b0107c10e4041f07970107c1104087901ef8223807be070201ef8225807be071201ef8054807be004e01ef8226807be0e7601ef80f78083e0596020f81388083e101a020f81668083e057a020f802e8083e0a12020f804d8083e01aa020f80068083e0162020f80598083e0172020f82698083e0a72020f82cf8083e0c8a020f80318083e06ca020f81b68212a03df026900f7c111c03df038100f7c112c03df038900f7c02a403df002700f7c1efc03df073b00f7c1df403df006900f7c02bc03df08f300f7c09bc03df02b300f7c119403df02b100f7c02d403df011100f7c05a403df00d500f7c10bc03df00f900f7c146c03df043100f7c1a5403df043500f7c1e5c03df043900f7c1104087901ed8469807b6089201ed8109807b6089a01ed80e4807b6075201ed80f6807be0ea201ef8174807be0f2a01ef810b807be043601ef8363807be07ce05e280f6c07b403df08d300f7c1e8403df023500f7c01a403c501ed8224807b6079601ed8469807b6089a01ed815d807b605a601ed8443807b60f7a01ed81ef81ec200d304470034c0e0400d3044b0034c0e2400d300a90034c009c00d3077d0034c02bc00d300b50034c02cc00d101e384698078e0f4201e382248078e042601e382268078e039201e3815c8078e054201e383ca8078e042e01e3810d8078e032205e28034c112c00d304470034c1efc00d3036b0034c1ce400d306450034c1fbc00d304350034c10e400d3043d0034c110400d304bd0034c11b400d306970034c16ec00d300e103cb4009e089a002782248009e11a6002780e48009e0e760027846f8009e004e006981e6801a6078a00698390801a60b6a00698114801a6096e00698204801a60f8200698122801a6039600698342801a6047a006980348078e0dca01e384338078e0e5a01e384048078e034a01e380ed8078e04d201e384868078e07fe01e3839a8078e04c601e380f1807b604e201ed8406807b60b4602bc80f1c009c03c7044900f1c0f1403c7072100f1c113403c708d300f1c072403c7022900f1c1a1403c703cd00f1c102403c708df00f1c1f0403c7006900f1c076c03c7026900f1c243403c703ff00f1c1cd403c7026300f1c12dc03c705b500f1c091403c701cb00f1c08f403c706e500f1c219c03c7072d00f1c202403c701a500f1c1efc03c701e500f1c079c03c7043900f1c10f403c7044100f1c07b403c7026f00f1c1c3c054901db83908076e089a01db82248076e11a601db80e48076e045201db83428076e078a01db81e68076e096e01db84048076e0b6a01db83e78076e009601db83ca8076e042e01db83c18076e07ce01db80f18076e0bca01db810780fe2034b044b00d2c111c034b00ab00d2c0aec034b027300d2c0a84034b02d500d2c20ec10d500698013801a60e4200698224801a6078a00698226801a611a6006980e4801a6079a00698114801a603960069811e801a60d0a006982da801a6048a006983e0801a608120069825b801a611be00698225801a6088e0069839d801a607de006981f6801a607d6006981f4801a6034a00698120801a60da60069831c801a6107e006980ed801a6015a006980f0801a604d2006981c7801a6121a006981ff801a60e6a00698131801a603de00698233801a6059e00698168801a604e200698406801a6059a00698160801a6057e00698217801a6089e006981c3801a6073e00698015801a6004200698095801a608620069825f801a60b9a00698274801a6086a0069822a801a600d20211821c8084608c20211821e8084608be0211825e8110203df002700f7c112403df03c500f7c1c8403df044d00f7c234c03df01c900f7c08a403df068500f7c0f3403df040900f7c237c03df07c100f7c069403df024100f7c1b4c03df04b700f7c20fc03df01e100f7c09a403df090d00f7c0ffc03df073500f7c098c03df01db00f7c18e403df01cb00f7c08f403df07bf00f7c079403df01e700f7c10e403df043d00f7c110403df01ed00f7c09bc03df02a700f7c1c3c0549) (ReplayFast.packedGroup 3 0x7710114c1d440453046f0114c00d4045308a10114c08a40747079701d1c1c44074703a30204c0dcc081300430204c11ec081306530204c1604081303770204c006408b1022982e0808a601fe04128107c03e4041f00d50107c0e34041f036b0107c0034041f06450107c00f4041f010b0107c057c041f051b0107c1534041f06950107c03840f2d01918469806460f420191822480646042601918226806460392019183ca80646042e0191810d806460452019180c88178a03db08d300f6c1e8403db023500f6c009c03db044d00f6c112c03db044700f6c1efc03db053100f6c110c03db043f00f6c10ec03db073b00f6c02a403db038900f6c0e0403db01ed0107c08ec041f08b30107c02bc041f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x44300f6c10fc03db073b00f6c10ac03db03ab00f6c0ea403db03a700f6c0e9403db01ed0107c11cc041f08170107c0a5c041f02c30107c0c94041f027b0107c0c9c041f02ef0107c10d4041f043d0107c0e34041f00d50107c226c041f03830107c10c4041f04410107c10bc041f042d0107c0644041f032d0107c03e4041f020f0114c0aa40453) (ReplayFast.packedGroup 1 0xf6c234c03db07a100f6c08d403db044900f6c084c03db002700f6c13cc03db044b00f6c111c03db07bf00f6c14c403db))))
def a2 : List (Nat × Nat) := [(19,0xe20384146080), (52,0xe203001500a304e02601200800208074032016), (200,0x1c407e83e414609c), (210,0x1c405702b01500a304f027013009001800bc04001e), (237,0x7101f00f1070830414607c), (241,0x7101f20a304c01f003c018), (246,0x1c407c83c01800a80518270120080), (247,0xe203c01800a8051827013009004001f4082016), (264,0x5041f80e005181f007c03b010007c03a016), (274,0x38814107c838014609c03e00f804001f), (299,0x1c08d5e0e002f81680a801f), (499,0xe203f01800a304e024010007d020807c03a016), (508,0x8f01840b603e01d808003e016)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ef0034c0ee400d303b50034c0ecc00d303ab0034c0b9c00d3046f0034c0b8400d302730034c0b8c00d302d50034c0ba400d304310034c026c00d300d50034c0f4c00d307950034c085c00d309290034c10d400d3050b0034c1ecc00d303c90034c13b400d304390034c097400d300df0034c036400d3049f0034c10f400d3060d0034c110400d302150235400be004e002f8469800be089a002f8017801a61172006983ca801a603da006980c6801a60efa0069846180b2a005f044b0017c0e24005f04470017c02a4005f00970017c1cfc005f00270017c1f3c005f04490017c02bc005f002f0034c223400d307510034c061c00d302630034c07b400d300690144407b611a601ed8224807b60ea201ed810a807b6079201ed8226807b6039201ed81f7807b6077201ed81d9807b6075601ed81e9807b60f1601ed827680f6a00d304490034c0f2400d300b10034c02d400d304470034c112c00d300a90034c1cfc00d307cf0034c0d2400d3034f0034c0bec00d3090b0034c0b4c00d300d50034c220400d308830442400be088e002f8225800be0152002f81c4800be012e002f839f800be015e002f80a9800be0172002f8059800be004e002f8469800be089a002f808f800be0f2a002f80c6800be005e00698140801a6050e00698141801a604de0069813a801a601d207b28017c111c005f044b0017c02a4005f03890017c025c005f073f0017c02bc005f01530017c04f4005f00bf0017c02e4005f04f30017c1124005f073b0017c0fbc005f03ed0017c0fac005f03e90017c00bc00d301ed0034c01a4091702b70245c0acc091702b50245c1194091702a30245c026c091700d50245c113c0917042f0245c1d04091705970245c142c091704310245c0e5c091704e10245c10d4091704550245c1184091704390245c117c0917043d0245c12f40881006980f6801a6012e006980348102203db002700f6c0ac403db00690165400be02a6002f805c800be016a002f8223800be0e7e002f8013800be0892002f8050800be013a002f80f6800be005e048b815b8122e0566048b81518122e0136048b808e8164a005f08d30017c1e54005f02370017c112c005f03890017c111c005f07bf0017c00bc091704090245c1ccc091706f10245c0e8c0917088b0245c03cc0f2d04098223810260896040980548102605a20409816681026057a0409807481eca0747036b02dd407b602a601ed805c807b6068601ed8179807b6068e01ed804d807b6023a0592808fc0a24023f090b04724025e004e009782268025e0892009784698025e0392009782258025e088e009783df8025e07de009781d58025e0796009781098025e0f420097811a8025e03da009781e88025e0f3e009781078025e07b6009780c48025e0316009781f18025e0452009781d18025e012e011f840b8047e064a011f813d8047e064e011f81778047e0552011f816d8047e087a011f829d8047e01aa011f80068047e015a011f82208047e021e011f83f38047e0efe011f80858047e01c2011f8078819ca021f00eb0087c03fc021f03f90087c043c0815009782258025e11a6009783d08025e046a009782248025e0756009781f78025e089a009780e48025e03da009783cf8025e0796009781e88025e041e009781ed8025e0312009780c58025e0426009781f18025e0452009781d18025e071e009780138025e088e009783df8025e0152009781c08025e117a009780578025e01660097805b8025e02d20097804b8047e07ca011f808f810260fca0409814081026085a040981fc81026084204098217810260efe040982188102608820409821a81026087a043881f2c0e3c07cb07bf01f2c1cec07cb02b301f2c119407cb02b101f2c10bc07cb03f901f2c10c407cb043501f2c10e407cb043d01f2c110407cb077f01f2c1c5407cb025b01f2c04ac07cb012901f2c0a9407cb02ad01f2c05e40d99011f804b8047e088e011f82258047e0152011f84698047e0f42011f811a8047e0892011f81d58047e07de011f82268047e0392011f80f68047e0f3e011f81e58047e07a2011f81078047e07b6011f80c48047e0316011f81098047e07c6011f81148047e0746011f81c78047e0702011f80138047e117a011f80578047e02d2011f805c8047e016e011f80598047e074a011f81d38047e0bb2011f81f28047e049e011f81328047e0f9e011f83df8047e023e040981fc81026084204098414810260efe040983a78102608820409821e8102608720409821a81026103a040982048122e0696048b82278115a084300e103cd4102601aa0409804d8102607020409811c81026001a040983d4810260d6e0409829c810260c8a040983f38102601ce0409812c81026045a0409811981026088204098409810260a7e0409831b8180a023f0447008fc0e04023f0027008fc112c023f0449008fc08fc023f0343008fc0d14023f02f3008fc026c023f000d008fc1ea4023f04d3008fc1adc023f085f008fc1914023f0065008fc047c0813037f0204c0dbc0813067d0204c1be40915009782238025e0896009780548025e11a6009783d08025e046a009782248025e0756009781f78025e089a009780e48025e03da009783cf8025e0796009781e88025e041e009781ed8025e0312009780c58025e0426009781f18025e0452009781d18025e071e009781c08025e004e0097845e8025e015e009780b48025e0172009780598025e01620097811f8025e0542009781728025e051e009781708025e04e6009781718025e05aa009780068025e01aa0097804b810260d6a04098426810260b3e040983228102609a6040981b28102606fe040981b68102600c60409837c812a20747002701d1c112c0747044701d1c0cb4074702e901d1c22e4074707bb01d1c0d240747028901d1c0ae4074700a901d1c0e240747038101d1c02bc0747074f01d1c2384074700b301d1c02dc074703f903f4408a6042e0229810d8178a041f03b90107c0ecc041f03b10107c0fcc0785) (ReplayFast.packedGroup 4 0x1370447004dc112c013700a9004dc0e240137073f004dc02bc01370153004dc02dc013700b3004dc009c01370449004dc1efc0137073b004dc0e5c013707af004dc122c013702b7004dc0acc01370465004dc0a8c0137009b0249c10bc0927011d0249c1ecc092704310249c037c092704350249c10e40927043d0249c1104092707970249c0fe4092700a10249c02740b35048b82238122e0896048b80548122e089a048b82248122e11a6048b80e48122e0f7e048b81db8122e076a048b80158122e0d42048b83938122e0842048b83778122e07f2048b812b8122e045e048b80108122e1036048b82208122e087a048b821c8122e102a048b8102814a2072f02b101cbc0d0c072f02f301cbc0d1c072f000d01cbc026c072f011d042640df6088e037d822580df60152037d81c480df6012e037d839f80df6004e037d801780df6117a037d805780df602a6037d809e80df60172037d822480df607da037d81f580df607d2037d81aa80df60f76037d81a480df6069e037d814480df605f6037d848580df601aa037d83a080df60b2e037d828580df6072e037d841380df608c6037d82d780df606fa071a8034c111c00d3044b0034c02a400d303890034c025c00d3073f0034c009c00d3002f0034c22f400d300af0034c054c00d3044d0034c112400d308d30034c072400d307bf0034c111400d3073b0034c10ac00d3))
def a3 : List (Nat × Nat) := [(23,0x3880f006002a014609f04802000f8041), (52,0x3880f006002a014609004001f008201e), (75,0xe203e41e00c0054028c120080), (77,0x1c407c03c01800a80518260100041010007c034011), (135,0x10007d030816c0a003e01d808003e016), (143,0x1c409404601f80f807802a014609804801f0082020), (246,0x1c407e828c13e099), (263,0x1f20d505e02e014609d), (276,0x3fc1fa0f907b037817c0bb), (446,0x3880fc07803001500a304802000f8041), (459,0xe205041f00f007002a01460980300104040011), (465,0x8e02700c205b01d808003a019), (498,0x17c08f03c01c00d705e028c13a09804001f407c03b010007c030016), (516,0xe205e01f00f0054028c1380800308104038019), (528,0x4600c205501b808003e019), (581,0xe204782300e0051818408202000f8068032011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c901b4c1efc06d303ef01b4c0eac06d300d501b4c0da40967039f0259c147c0967051d0259c124c0967081d0259c0b54096704b70259c10d40967079f0259c10e4096703db0259c10f40967024d0259c1e5c0881049380a98124e088e049381cf8124e0b5e049382258124e04d2049380b48124e07120493828e8124e0152049383d98124e10ee0493806f820a206d304a901b4c09a406d3090b01b4c111c06d3044b01b4c1bfc06d3045301b4c05a406d3011101b4c02dc06d300b501b4c0e2406d300a901b4c113406d3044901b4c234c06d301c901b4c0fbc06d303ab01b4c0b9c06d3090301b4c114406d3039701b4c0f3c06d3074f01b4c1e7c06d303ad01b4c1e7406d303db01b4c098406d3024d01b4c0f7406d3051d01b4c20a406d3010101b4c1ebc06d306a301b4c08dc06d3033901b4c05e40c65009b804b8026e005e009b81348026e1216009b82238026e0896009b837f8026e08a6009b80138026e0172009b80a98026e02d2009b80f78026e00d2009b845e8026e0166009b839f8026e089a009b811f8026e1252009b84958026e0136036981cf80da6125e0369828f80da606d2049380538124e00720493817a8124e05460493817b8124e09e20493837c8124e0b5e049382108124208a701530229c02e408a702690229c111c08a7073f0229c009c08a7044b0229c112408a703eb0229c0fa408a703430229c0bcc08a707430229c0d1c08a7058f0229c16bc08a708f70229c1184101501ef8134807be121601ef8225807be071201ef8223807be015201ef839f807be004e01ef8224807be047e01ef8142807be04da01ef8140807be050e01ef8141807be04ea01ef81cf807be0a3e01ef82c3807be0b2e01ef83d9807be0a3a01ef837c807be01be04908034c009c00d307cf0034c112400d3006900f7c015403df005900f7c017c03df02cb00f7c2234056100698223801a608960069804b801a6005e00698134801a612160069837f801a602d2006980a9801a602220069805a801a607120069839f801a60f9e00698224801a607de00698034807be03de045384468114e0ea2045381318114e08a6049381a58124e069a049381668124e089e0493828f8124e0a36049384798124e08ae049383a7820a208a702690229c112c08a703890229c111c08a7073f0229c08fc08a700d50229c0e5c08a7039f0229c147c08a708f50229c152c08a7076b0229c1a6c08a7011d0229c147408a706f90229c16bc08a700df0229c0a4409210397813480e5e0896039781c480e5e05a20397822880e5e0a360397807c80e5e11e6039783a780e5e0d2a082880f7c025c03df002f00f7c09a403df044700f7c112c03df090b00f7c1bfc03df006900f7c054c03df00b300f7c07bc072f034d01cbc0acc072f02f501cbc0034105d01ef804b807be005e01ef8134807be088e01ef8225807be121601ef837f807be00d201ef80b4807be02a601ef81c4807be0e7e01ef8013807be089a01ef8224807be11a601ef80e4807be047e01ef81dc807be076e01ef806a807be03de039781e880e5e031a039780e380e5e04ce0397827880e5e072e045381518114e05f2045381488114e05ee045382b08114e01d2045382818114e073e045382d08114e0a3a0453837c81242072f044d01cbc07bc072f03d101cbc0354072f044701cbc112c072f009701cbc00bc072f026901cbc242c072f06ff01cbc05a4072f00b301cbc0e24072f00a901cbc1cfc072f002701cbc0edc072f03b301cbc24b4072f02b701cbc238c072f090301cbc1144072f053901cbc140c072f05bd01cbc1d3c072f022d01cbc20a4072f05d701cbc096c0a1901ef8223807be089601ef804b807be005e01ef8134807be121601ef837f807be02d201ef80a9807be016601ef805a807be071201ef839f807be089201ef80f780e5e0142039781be80e5e0ed60397849680e5e01d202a281bec112c06fb044701bec0adc06fb02d101bec238c06fb045101bec146c06fb074f03f4401a602a600698223801a60e7e00698013801a6068600698179801a60e86006981a3801a6072e0069808e801a60cc60069813181d42005f044b0017c0e24005f04470017c02a4005f00970017c1cfc005f00270017c234c005f044d0017c1124005f07bf0017c1114005f03b90017c0ecc005f002f0034c22f400d300af0034c02dc00d301530034c01a406fb037d0229c0f4c08a707950229c08dc08a704530249c1f94092702810249c0a1c092702830249c09d40927042d0249c1ebc092707b30249c10bc092700e90249c037c092704310249c09bc092704350249c0f24092704ed0249c12a4092704390249c11ac09270441021e4114e11a6045381be8114e0f2a0453811b8114e089a0453810b8114e07a6045380348114e088e045382258114e0152045381c48114e012e0453839f8114e004e045380178114e117a045380578114e02a60453805b8114e016a045382248114e0392045383e78114e07de045381dc8114e076a045381d98114e07560453804d8114e0792045382768114e093e045382548114e07b6045381288114e0f3e045384568114e0bd2045382598114e0f5e045382498114e0e9e045382288114e096e04538229812ee069604bb82278115a08a700d50229412de0f7e04b7815e812de103a04b7828a812de086a04b783cb812de087204b78220810f208a703c90229c171408a7050b0229c096c08a7025d0229c182c08a7060d0229c0f0408a701bf02ab4114607de045181a88114608a604508259c234c096707950259c08dc0967044b0259c0e24096704470259c02a4096700270259c1efc096703430259c11b4096702f30259c0d1c096704930259c105c0f6504a98224812a6079204a98226812a611a604a980e4812a6077204a981da812a6031204a9810a80702092704bd0249c11040927043d0249c10e4092704350249c10c40927042f0249c08dc0927073b0249c0ea4092706c70249c119c092702510249c222c092708290249c0dcc0c85) (ReplayFast.packedGroup 3 0x32b0034c234c00d3044d0034c1e5400d301ed0034c063400d302a90034c226c1005002f8223800be012e002f839f800be004e002f8225800be0892002f81f7800be07da002f81f5800be07d2002f81c4800be005e00698134801a612160069837f801a60172006980a9801a602d2006980f7801a600d2009b845e8026e08a6009b804d80da606d204b381a5812ce069a04b3817a812ce089e04b381cf812ce0a3e04b382c3812ce0b2e04b3822b812ce0a3a04b38413812ce0e9e04b38231812ce105204b380ac812ce01e2075281b4c12a406d3026901b4c242c06d3044701b4c112c06d306ff01b4c114c06d3016901b4c054c06d300b501b4c0e2406d3073f01b4c113406d3044901b4c234c06d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b81778026e023a009b813d8026e004e009b81928026e01aa009b804c8026e088e009b839f8026e0f9e009b82258026e0892009b839d8026e1006009b81548026e111a009b83a88026e0952009b82338026e04c6009b807c8026e0a96009b80aa8026e02de009b82a68026e0d2a07308034c09ec00d302ef0034c026400d300270034c0c9400d3) (ReplayFast.packedGroup 1 0x6980348026e065a009b83df8026e0a62009b82218026e087e009b82398026e086a009b82188026e085e009b840b8026e087a009b82208026e0656))))
def a4 : List (Nat × Nat) := [(23,0xe203c01800a80518240100041), (52,0x7101f00c0054028c13e09004001c4080020), (446,0xe205f023811807c02a014609c04c02000fa07803080f0040011), (459,0x7102f816008e03e01800a304e02000fa0780308140082020), (552,0x3a083e0146078), (553,0x38814107c03c01500a304001f40c0030), (585,0x1c40a082a014608003e81e40e206102b0104060029), (596,0xe2035c146099), (603,0x2380a805182700c205a02b00ec05001f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73b025dc10ac0977046f025dc0b8c097702bb025dc10c4097700d5025dc03e4097708f3025dc146c09770435025dc1a5409770797025dc10e409770441021e4089603220225811280ba201b7002f006dc01a401b70405006dc111c01b7044b006dc02a401b70389006dc0e0401b70027006dc22f401b700af006dc05a401b70111006dc02dc01b700b3006dc234c01b707a1006dc08d401b70449006dc084c01b703c7006dc113401b701c9006dc18a401b703ff006dc093c01b703e3006dc08a401b704b3006dc036c097703d1025dc12ec097f03e5025fc122c097f0237025fc029c097f0037025fc214c097f0645025fc0dfc097f0233025fc19e4097f0253031a412ee0f7e04bb839d812ee085604bb8237812ee05c604bb8150812ee086204bb806a812ee086a04bb821c812ee087a04bb8220812ee097604bf83bf812fe01c204bf8078819ca097702a1025dc0994097700eb025dc147409770673025dc130c097700e7025dc07ec05b900db82238036e089600db80548036e11a600db83d08036e046a00db80348036e004e00db845e8036e071200db81c08036e015e00db80598036e016e00db80178036e080a00db81ff8036e049e00db82268036e089200db80e48036e042600db81f18036e045200db82598036e078e00db83ed8036e048a00db806d812ee01aa04bb8171812ee07ce02cc8259c112c096704470259c0ba4096707bb0259c0ae4096703f90259c1d3c09670421041441016088e04058225810160152040581c48101607020405801381016117a040580578101611a6040583d081016046a0405822481016078e040581408101605c20405804b810160952040580f1810160322040581128101607ce02ca804bc1efc012f046d004bc12f4012f0441004bc10f4012f0439004bc10d4012f0431004bc10bc012f042d004bc0b84012f0299004bc02cc012f08d3004bc1e84012f0235004bc111c012f0381004bc0ffc012f02b1004bc093c012f0931004bc1fac012f0829004bc0dbc0c8900698224801a6005e006981e3801a6004e00698226801a611a6006980e4801a60fe2006980348025e03c6009784618025e0892009780178025e078e009782268025e11a6009780e48025e0fe2009780f18025e06b2009780138025e00d2009782238025e0896009781098025e0ea2009783ed8025e048a0097837f8025e01660097811d8025e0f420097811a8025e0702009780548025e04820097804b810160fca040581378101604e2040582168101606d60405835281016085e0405834e8101604560850804bc1124012f03c7004bc078c012f0447004bc112c012f06ff004bc02cc012f00b5004bc234c012f07a1004bc08d4012f0389004bc02a4012f00970202c036c080b00d50202c0acc080b02cd0202c2154080b085303524078e089a01e382248078e11a601e380e48078e07de01e381d58078e07a201e383cf8078e041e03da806dc111c01b7044b006dc1bfc01b70111006dc02cc01b708d3006dc1e8401b70235006dc090401b7073b006dc078c01b70695006dc03e401b7080d006dc119c01b700db0202c16f4080b042f0202c1f0c080b022b04284078e088e01e382258078e0dfe01e380b48078e022201e380598078e016a01e384698078e0f4201e3811a8078e089201e381098078e070201e381c48078e015201e381e38078e0f7e01e3839d8078e03c6040584068101608ca04058479810160a3604058217810160f2e040582188101608820405821a81016087a043880f1c0e2403c707bf00f1c078c080b04050259c1104096707970259c0384096700f10339410160e760405821e810160fd60405821c810160d4a0405821a8101608ce04058218810ba03c7026500f1c03ac03c7051d00f1c0e8c03c7067300f1c130c03c700e700f1c07ec05890097804b8078a06b308d301acc113406b3079501acc06340321009784698025e0f420097811a8025e088e009782258025e0152009782248025e078e009782268025e0f76009783a78025e06b20097825e8025e0882009783f58025e0d4a009782de8025e0c5e009781698025e08d2009780708025e07a2009781078206200d304490034c0f1c00d308d30034c084c00d307510034c1f6c00d302450034c113400d301c90034c1fc400d307a10034c08d400d304470034c112c00d300a90034c09ac00d307bf0034c0fbc00d303ab0034c0a0400d3046d0034c0ac400d304bd0034c016400d304410034c1fac00d306a50034c0b2c00d307a30034c0f4400d3020f01ed400be004e002f8226800be0892002f8469800be0392002f8225800be088e002f83df800be0a62002f8221800be087e002f81f7800be0756002f804b800be0e7e002f8017801a608e60069840b801a6065600698192801a604f600698193801a605de0069821a801a6087a0069804c801a601aa0069808e801a6086200698220801a6085e006981ab801a600d20405816d81016009a04058401810160552040582548101601360405819681016071e040581cf8101606d204058161810160f3e040581ed81016049a040580f78101602aa040580b7810160a3a040583c68101604ae0405806c8101203df044700f7c147c03dd0369801380da6064a0369802680da608960369822380da6015a0369840b80da6087a0369822080da6064e0369806a80da60656036983df80da6006a0369845280da603de036980a580da602de091880f7c0e7c03df044b00f7c111c03df00ad00f7c112403df066300f7c199403df00a100f7c037c03df010f03cb4026e0952009b82248026e0792009b82258026e088e009b80568026e089a009b84698026e0392009b83df8026e088a009b839d8026e07de009b81dc8026e0766009b81d58026e07a6009b83ca8026e09da009b811b8026e07b6009b84528026e04a2009b83cf8026e0f2e009b82338026e0742009b806f8026e0ee606648034c09ec00d300270034c0c9400d307cf0034c112400d30069004dc226c0137005b004dc22340551) (ReplayFast.packedGroup 3 0x26f006dc10840efd00d780178035e00d200d782028035e088e00d782258035e015200d781c48035e070200d780138035e117a00d780578035e022200d7805b8035e11a600d783d08035e046a00d782248035e078e00d783df8035e0e7600d7806d8035e095200d780f18035e032200d781128035e097600d781fc8035e07ce00d781668035e08ce00d7806a8035e085e00d782188035e086a00d7821c8035e087a00d782208035e097e00d7806e8035e0f2e00d7812b8035e01ae0674806ec03c401bb00dd0339412fe0e7604bf8233812fe085e04bf8120812fe058a04bf80b98214209770447025dc112c097700a9025dc0e2409770381025dc02bc09770169025dc0444097700b5025dc1efc0977))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6981e3801a6004e00698469801a60f420069811a801a600d200d7845e8035e015e00d780598035e016e00d782028035e01ae00db81398036e07f200db806d8132e095204cb80f18132e032204cb81128132e07ce0270806dc1f9401b7042d006dc10bc01b70431006dc10d401b70439006dc10f401b70441006dc09cc01b707bf006dc0ffc01b7) (ReplayFast.packedGroup 0 0x1a6088e006981c0801a60896006981c4801a6015200698224801a6005e))))
def a5 : List (Nat × Nat) := [(23,0x7101e00c0054028c120080), (52,0xe203e41e00c00518240100041), (75,0xe205041f20e0054828c13c0980300104040011), (77,0x1abcb501c407e828c13208003c81c40d006102800e004001f), (110,0xb002000fa06102a8140092020), (241,0x3880f906b02e014609d), (247,0xe046af0e205e01f008003e81e40d006102800e004001f), (274,0x38814107c838014609e04e01f007c020), (428,0x1c407e83e414609f), (436,0x3880f8078030014608003e81a0080038018007c03a011), (514,0x3880f906002a414609e04802000c0041), (601,0x1c408f04601f80a304f02600f806102b00f8040016), (605,0x3880fc078030014609e04e02000fa061020808003c011), (607,0x3e41520a304e026409001c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb84748036e048a00db837f8036e016e00db84698036e04d600db83df8036e068600db81a28036e053200db81408036e05c200db82368036e068e00db83a48036e056200db825e8036e035200db82208036e060a00db821e8036e087200db821a8036e086200db82178036e085a00db84988036e01b604018492810060f2a0401811b810060e46040182a08100600320401842281f2a01b70447006dc112c01b706ff006dc05a401b700bb006dc02dc01b70389006dc113401b70573006dc15b401b7054103dc4017e088e005f82258017e0892005f80178017e00d2005f84748017e048a005f837f8017e02d2005f80a98017e0702005f80138017e0f9e005f806d8017e00b2005f84468017e0ea2005f80f68017e1186005f8131807fa00b30059002fc017c0803005d01374016605020059802c80ac201b70449006dc00bc01b703c7006dc135c01b70447006dc112c01b70069006dc23a401b70245006dc1bfc01b70169006dc054c01b700b5006dc0e0401b707cf006dc0ed401b703b3006dc036c0803088d0200c1d44080301870200c07b4080302630200c07fc080304010274c13a409e3039f0278c152c09e304e10278c1bb409e302590278c0cc409e30173030e413a6088e04e98225813a6089204e98017813a600d204e98474813a6048a04e9837f813a602d204e98088813a6016a04e981cb80a1a09c304470270c0e0409c304490270c0f1c09c3044b0270c1efc09c303b50270c0ecc09c3039f0270c147c09c3054b0270c1dac09c305550270c096409c307310270c187409c304410270c05cc1025040182238100607020401822481006078e040183e7810060896040181f48100605a6040181aa810060f76040181a781006080204e183a781386097a04e1822081386087a04e1821c81386086a04e18270813a60b7604e98199813a6074204e98414813a601b204e983a6813a60eda04e980b981d6a066707bb0199c1d3c066704bd0199c11040667043d0199c10e4066704350199c0d54066705550199c198c066703330274c05cc0eb504e181aa8138606fe04e18119813860aaa04e182f98138602e6033280ffc009c03ff044b00ffc111c03ff03ef00ffc0fb403ff03eb00ffc0fa403ff034300ffc0d1403ff034700ffc0d2403ff074300ffc1a6c03ff044f00ffc16bc03ff06f900ffc202c03ff045502304036e088e00db82258036e089200db80178036e00d200db84748036e048a00db837f8036e02d200db80a98036e016600db81c08036e071200db806d807fe03fe04e180f88138609ce04e18270813a6099604e98143813a603e6026e8270c112409c303c70270c135c09c3044b0270c0e2409c300270270c113409c308d30270c072409c303ef0270c0ee409c303b70270c0eac09c303d10270c1e7c09c3018d0270c0f6c09c301c70270c099c09c304d30270c138409d300eb03a94139e088e04e782258139e089204e784748139e048a04e7837f8139e02a604e780598139e069a04e780f980aca09c303b90270c0ecc09c304490270c0f1c09c3044d0270c0f4409c303b10270c0f0c09c302610270c093409c304470270c0e0409c3044b0270c0e2409c300270270c08fc09c304f10270c134c09c306f90270c147c09c301f30270c16bc09c3028b0270c0ad4092101ff8225807fe071201ff8223807fe070201ff8034807fe089201ff8017807fe11d201ff8122807fe0dfe01ff806d807fe078e01ff826b807fe089a01ff8469807fe039201ff81f7807fe077201ff81d9807fe075601ff81e9807fe0f2a01ff810b807fe0f1601ff80c6807fe07b601ff81fa807fe078601ff8119807fe07be01ff8305807fe09c201ff80ff8139e050e04e781378139e04e204e7807481e2209c3034d0270c0acc09c302cd0270c03a40f1101ff812d807fe11a601ff83ca807fe046e01ff8223807fe089601ff8224807fe005e01ff8034807fe11d201ff8122807fe0dfe01ff809e807fe016201ff805a807fe070201ff81c4807fe015201ff81e3807fe089a01ff80e4807fe0e7601ff81db807fe076a01ff81d9807fe01aa01ff832a807fe080601ff812e807fe04b201ff830e807fe045601ff82cf807fe0d6a01ff8117807fe06ca01ff8294807fe0c2e01ff80ff8138609c204e784068139e0e0202ac8270c111c09c3044b0270c1bfc09c301530270c02cc09c300b50270c0e2409c300a90270c20bc09c302d10270c0e8c11cd04d782268135e089204d784698135e039204d781dc8135e076a04d7810a8135e031601c08269c0f4409a702390269c0ee409a703b30269c0ec409a703c30269c098409a703dd0269c19e409a7068b0269c14fc09a700f50269c0c2c09a70179019c4132e088e04cb81c08132e089604cb82248132e11d204cb81228132e0dfe04cb80f88132e02d204cb80a98132e022204cb80598132e016a04cb81c48132e015204cb839d8132e07de04cb81cb8132e073e04cb828f8132e03e604cb828e8132e101a04cb81598132e056a04cb807c8132e11e604cb806a8132e089e04cb83548132e105204cb812a8243a072f034d01cbc0354072d01f38225807ce071201f38223807ce015201f38224807ce078e01f381da807ce076601f381cf807ce105e01f38295807ce045601f3812c8187203e3015300f8c02cc03e3044900f8c0f1c03e3044700f8c0ed403e303b300f8c0d5403e302b900f8c20bc03e300e900f8c08ac03e3049700f8c09640c3900db805a8036e004e00db84698036e089a00db83df8036e068600db81408036e08da00db81588036e097a00db806b8036e0f2a00db811b8036e031a00db81658036e11160732806bc0fbc01af0027006bc0d1401af044f006bc0d1c01af07bf006bc11b401af0169006bc054c01af044d006bc112401af08d3006bc072401af044b006bc111c01af03ed006bc0fac01af03e9006bc0d2401af0743006bc158401af05af006bc1be401af0455006bc118401af080b006bc135c01af08f1006bc056c01af01f3006bc07c4101d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x401837f8100603e2040182738100602d2040180a981006016e04018059810060712040181e3810060f7e0401839d8100607de040182658100601aa040182008116e073e045b828f8116e03e6045b828e8116e0b5e045b81508116e056a045b82328116e089e045b82178116e0862045b821a8116e0872045b821e8116e0882045b825e8116e03de045b83cc81e5a0803044d0200c234c080304490200c07240803079f0200c009c080308bd0200c112c080303890200c111c080300a90200c1144080302b70200c0b9c0803074f0200c00ac080304210200c122c080303f90200c029c0803045b0200c134c103100db80138036e00be00db845e8036e088e00db82258036e089200db80178036e00d2) (ReplayFast.packedGroup 2 0x200c036c080300270200c017c080308bd0200c111c0803044b0200c11240803002f0200c01a4080308e90200c0914080306ff0200c054c080300b30200c0e04080301f10200c100408b70287022dc07cc04dd040180178100600d2040180138100600be0401845e8100601b604018223810060702040182258100608920401847481006048a))))
def a6 : List (Nat × Nat) := [(44,0x1c00a304c0240082021), (47,0xe203c01800a304f8240100041), (107,0x1c40a083f01f00a304f82000e206001e00e0060019), (109,0x1c4078030014609804802000c0041), (248,0xe205041f80f8054828c13008003e0184070020), (249,0x38817808c03e01800a905182000fa0790308104040019), (255,0x7102f817807e03e01e00a304001d80c0038), (409,0x2f00fc07c02e01520a304c82000f807603a01c40c2038), (459,0xe205f02c011c07c03c01800a304e02000fa0780308104040011), (512,0x1c407e03c01800a304c0240100041), (619,0x1c406b82e014609f), (624,0xe205f02f00fc07c03581520a304c82000fa07903b01c40c2041)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d30234c1e5408d302370234c1f3c08d3044b0234c1efc08d305150234c1e5c08d3088b0234c190c08d3063d0234c08cc08d3022b02f6411760f7e045d839d811760856045d81da811760766045d8237811760576045d821881176086a045d821c81176087a045d822081176083e045d83cb8117601b2045d80a0811760c0a045d812c811760236045d830e8117602e602dc820fc03cc083f00df033940e5e08a20397817380e5e05a2039783a781de2066704010199c036c066704a90199c111c0667044b0199c11240667002f0199c01a4066708e90199c0914066706ff0199c05a4066701530199c0e04066703890199c0f1c066707bf0199c0fbc066703ed0199c0fac066703e90199c0ed4066703b30199c0ccc072f07e501cbc0a14072f028701cbc0a0c072f028901cbc10b4072f044f01cbc1384072f039f01cbc147c072f042f01cbc04fc072f051d01cbc1554072f06f901cbc10c4072f027d01cbc1154072f043501cbc05cc072f046101cbc10e4072f061d01cbc10f4072f025901cbc1104072f073103a640cce08020333806d80cce09520333801380cce00be0333845e80cce088e0333822580cce08920333801780cce00d20333847480cce048a0333837f80cce02d2033380a980cce016a033381c080cce07120333822680cce11a6033380e480cce07de033381cb80cce0666041f81cf8107e0a3e041f828e8107e083e045d8171811760696045d82278117608ae045d83a781176101e045d8414811760f3e045d838880b32083f044b020fc00bc083f0069020fc017c083f0027020fc22f4083f00db020fc1004083f0333020fc111c083f0449020fc23a4083f0245020fc1bfc083f0169020fc0e24083f0397020fc0e7c083f051d020fc054c083f0381020fc147c083f04a9020fc04f4083f044d020fc234c083f01c9020fc0fbc083f03ed020fc0fac083f03e9020fc0354083f04e1020fc1be4083f05af020fc0e74083f044f020fc1154083f0461020fc107c08bb079f022ec203c08bb045f022ec049c08bb011502014107e0892041f82238107e005e041f80348107e0896041f84748107e048a041f837f8107e02a6041f80b48107e01b6041f82548107e00be041f80138107e117a041f82008107e072e041f81998107e09c2041f80508107e0702041f81cf8107e0aaa041f83168107e016e041f80548107e078e041f84698107e0f9e041f81f78107e0756041f82f48107e0976041f82a18107e07ce041f81648107e11d6041f81628107e083e045d80b981176075e05ec8199c1124066708e90199c0914066703970199c12a4066704470199c112c066706ff0199c054c066700b70199c0e04066700a90199c0f1c066700270199c1134066708d30199c0724066702e90199c1eec0667034f0199c1d3c066700d50199c1174066702d30199c0f440667079f0199c1e74066702610199c0ccc08d300a10234c050408d303f90407411760f76045d83a781176097a045d822081176087a045d821c81176086a045d821881176085e045d821681176053e045d805b81176016a045d8223811760702045d8225811760712045d8054811760f9e045d81d5811760752045d81d381176074a045d801a811760422045d8379811760b02045d811a811761106045881cbc12a4072f044701cbc112c072f06ff01cbc05a4072f011101cbc02ec072f00b701cbc02d4072f038901cbc02a4072f044d01cbc1124072f08d301cbc0724072f03ef01cbc0eac072f034d01cbc1144072f035501cbc0e5c08bb02e7022ec1d3c08bb03d1022ec1e7c08bb03ad022ec1e7408bb04bd022ec0f6c08bb0261022ec0f7408bb024d022ec147408bb0829022ec040408bb07af022ec1a8c08bb0237022ec15b408bb0821022ec18cc08bb017901854100601b60401825481006004e0401802f81006117a040182238100608960401822481006005e040180348100611d204018122810060dfe0401805b81006016a040181c4810060152040181e381006089a0401846981006039204018135810060f7e040181f7810060772040181d9810060756040181d481006074e040181d2810060532040181408100605c204018236810060e920401825e8100603520401822081006060a0401821e8100608720401821a8100608620401821781006085a040182008117607a6045d83ca8117609da045d811b8117607b6045d82c0811760f46045d8379811760e2e04588200c009c080303470200c1efc0803046d0200c0d0c080304470200c112c080306ff0200c05a4080301530200c02ec080303810200c0e24080300a90200c1134080304490200c234c080301c90200c09ac080303490200c07fc0803012b0200c15b4080300a10200c05040803056f0200c24cc080307a304074036e004e00db802f8036e117a00db82238036e089600db82248036e005e00db80348036e11d200db81228036e0dfe00db81c08036e11a600db806d810060802045d83ca811760382045d8143811760996026e80e0c08dc038300b700e0c02cc038300b500e0c111c0383038100e0c112c038300a900e0c1124038303c700e0c009c0383044d00e0c234c038301c900e0c1efc0383073b00e0c0ee4038303b500e0c116c038304cb00e0c0a840383046500e0c1ebc0383042f00e0c10c40383043500e0c10e40383043d00e0c11040383035700e0c134c0383079f00e0c139c0383065300e0c196c0383023500e0c03fc038301c1022ec117408d3021502344139e089a04e782248139e11a604e780e48139e076e04e781da8139e045e04e780118139e004204e781578139e054e04e78102814a209a7073b0269c119409a7042f0269c10c409a704350269c10e409a7043d0269c110409a702a10269c1efc09a704450269c0ea409a706c70269c203409a703d70269c0f6409a7051502354132e02a604cb80598132e089204cb81e38132e088e04cb81da8132e076604cb84178132e01d204cb81158132e092e04cb812c8187208b702b7022dc122c05cd) (ReplayFast.packedGroup 3 0x4bb8217812ee0f2e04bb8218812ee088204bb821a812ee087a04388234c0fbc08d302e30234c0d2c08d302cd0234c113c08d307790234c115c0e9d045d82268117611a6045d8224811760392045d81d58117607de045d82548117607a6045d81d981176078e045d81dc8117609da045d81ed811760f3e045d812881176076a045d83ca81176093e045d811b81176042e045d8223811760f7e045d839d8117601aa045d822e811a60f5e04698234812ee08ce04bb8217812ee086204bb821a812ee087204bb821e812ee088204bb83cb812ee074204bb806f812ee0cca04bb844f81eb208d303ab0234c0fbc08d304a90234c113408d303d30234c0ecc08d303b90234c13b408d303db0234c094408d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f80348017e11d2005f81228017e0dfe005f805a8017e0162005f805b8017e0222005f80a98017e00be00db845e8036e01b60333825480cce0802033381998117607a6045d83ca8117609da045d811b8117607b6045d8128811760f3e045d82f481176072e045d82348117608ba04bb83f2812ee04e604bb8138812ee085a04bb83d7812ee0a2a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f80178017e078e005f80138017e089a005f84698017e0392005f82258017e088e005f83df8017e07de005f81dc8017e0766005f81d58017e0152005f81c48017e0702) (ReplayFast.packedGroup 0 0x17e0892))))))
def a7 : List (Nat × Nat) := [(47,0x7101e00c00518240100041), (224,0x1c40a083e01520a304f026c1300800308104040011), (459,0xe205041f00a304f02700f006102d00f804001a), (527,0xb002000f206102a814004001d), (557,0x38811e08c03e01c00a304f02600f00610208080034011), (564,0xe205041e00a304f02700e006102d00f804001a), (613,0xe205041f00a9051826010007903080e0040019), (617,0x2380a304f02701360980308158076018), (627,0x71014609800f806002200f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42d0193c0e3c064f04af0193c1abc064f042f0193c096c064f012b0193c09fc064f04770193c05e40d9901358225804d6088e013581f7804d605c6013581a5804d60566013581a7804d6015a01358227804d608ae013583a7804d60236013580af804d602c601358210804d607f20828808dc0e3c0237051d008dc19e4023700f10414401a6049e00698225801a60f7e0069806a801a60cae006980b6801a600d2011b81c78046e0d5e011b82138046e0a3a011b833c8046e04a6011b80788046e0c66011b83bf8046e0882011b84108046e087a011b80bc8046e0872011b821a8207a00d301390034c04d400d3044b0034c111c00d302e90034c02b40965005f82268017e0892005f84698017e0392005f81118017e0426005f83d08017e0756005f81f78017e078a005f83e78017e0c2a005f81f98017e079a005f83bb8017e07b6005f81f18017e0bce005f812e8017e0bc6005f81338017e0316005f83908017e039a005f81228017e0c22005f812c8017e07e2005f81308017e004e005f81358017e0896005f81a18017e0e92005f81a48017e0356005f81c78017e095e005f809580c12005f00270017c1124005f04470017c1efc005f05310017c110c005f043f0017c00bc00bf03c7002fc017c00d304730034c205c00d303250034c09ec00d303270034c10d400d3043d0034c035400d304310034c110400d3042f0034c01a4023708e9008dc0cac02370245008dc0e1c02370333008dc0d7402370359008dc07b4023702db008dc026c0237011b01b4c1d6c06d30173018f40d76064a035d83e780d760892035d844d80d76009a035d844680b6a06b3032b01acc0cb406b3039f01acc12a406b3044701acc0e1c06b3081701acc10f406b3044101acc0d5c06b3032701acc009c06b3032501acc035406b3044d01acc112406b308d301acc072406b3044b01acc1efc06b303ef01acc0eac06b3035901aec0b6c06bb035d01b4c0b0c06d3079f01b4c0f6c06d3024d01b4c03ac06d3078d01b4c095c06d300d901b4c05040d5500eb81c7803ae01d60369807f80da60a3a036980b58102a06bb044701aec0cac06bb038701aec112406bb08e901aec091406bb032701aec009c06bb032501aec035406bb07bf01aec14c406bb044301aec10fc06bb047301aec10d406bb03c701aec03e406bb036901aec154c06bb075b01aec05cc063d0359819580d66065a035981cf80d660896035981c780d66088e035981c380d660f7e0359829880d6608860359821f80d6608e60359821a80d66004e0359819280d660892035981e380d660f9e0359827980d66089a035983a880d66030e0359844680d6604c60359816180d6601f2035982a980d66063e035980b980d660be6035983ad80d6604660359833180d660296035980b780d660ab204848199c0cac066707bf0199c14c4066704430199c10fc066704730199c10d4066704310199c10bc0667042d0199c205c0667043d0199c11040667027b0199c009c066703250199c0a5c066704490199c0f1c0667044d0199c234c066701c90199c112c066704470199c0edc066703b50199c0aa40667005b0199c03a40667033301acc1e5406b3023701acc0d6406bb02c301aec063406bb02db01aec02b406bb002b01aec178406bb07b501aec1d6c06bb022b01aec1c1406bb003301aec010406bb059f01aec150c06bb022f01aec008406bb032301aec0c3c06bb0205029440d6611a6035983ca80d66046e0359801380d66064a0359815480d6601d20359802d80d66088e035981c380d660892035981e380d660896035981c680d6606d60359844780d66007a035980a580d660f260359812c81af2066702a90199c0cac0667027b0199c11340667032d0199c06a4066703d10199c0d740667044d0199c234c066704490199c07240667079f0199c0f44066702390199c0cb40667039f0199c112c0667038f0199c009c066703250199c0aa4066700e90199c09ec0667005b0199c111c066703870199c205c0667043d0199c1104066700d50199c1efc066703ef0199c0ee4066703b70199c0ecc066703ab0199c135c0667018d0199c0f6c066701c70199c0934066703b10199c099c066703c30199c1acc066703dd0199c03d4066700eb0199c14fc066703210199c1e5c066701790199c0504066702ff0199c04ac094101a98196806a6065601a983df806a60a6201a98221806a6087e01a98239806a6086a01a98218806a6085e01a98216806a6102e01a9821e806a6088201a9814b806a6122a02c28034c017c00d308170034c10f400d304410034c0c9c00d300270034c0c9400d3027b0034c035400d304490034c00bc00d303c70034c234c00d3044d0034c112c00d304470034c1efc00d302130034c1e8400d302350034c01a40353077100d4c22740353075100d4c12a4035302db00d4c078c0353019100d4c0b0c0353032d00d4c0e34035300f900d4c00d40353010f00d4c22840353079700d4c1c440353052300d4c010c0353012b00d4c194c035302ff00d4c00840353076900d4c06a4061d00698469801a60f420069811a801a6089200698109801a6102e0069821e801a6088200698013801a6064a0069806a801a6089a006980e4801a6089600698223801a60f7e00698154801a600b60069803480cce05b6033381ff80cce015a033381f180cce04520333819680cce021e033383bf80cce01c20333807880cce084203338085819ca00d300270034c0c9400d302a90034c016c00d304470034c0e1400d308d30034c1e8400d302350034c112400d302130034c205c00d3043d0034c110400d300d50034c0f1c00d3044d0034c072400d3044b0034c1efc00d307f10034c0d6400d301e30034c0cb400d302c30034c03e400d300690199c036c0667010b0199c1534066706950199c03840f2d00db81b58036e0e7200db834b8036e01c207968034c0aa400d302c30034c0dac00d3005b0034c099400d303a30034c12d400d3003d0034c130c00d305190034c07ec063d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1490071c057c01c7047f0071c158401c705590071c03ec105100698158801a6068e006983df801a608da006983e9801a601c60828802fc00bc00bf0721002fc112400bf03c5002fc113400bf03cd002fc009c00bf08d3002fc072400bf07cf002fc112c00bf07bf002fc14c400bf0443002fc10fc00bf043b002fc10dc00bf03ef002fc0eac00bf0213002fc088c00bf07a1002fc185400bf0611002fc072c00bf01cd002fc08d400bf03c1002fc098400bf03f1002fc0fcc00bf0259002fc08f400bf0245002fc1ddc00bf03db002fc093c00bf0189002fc062c00bf03e3002fc17ac00bf05e3002fc179c00bf0267002fc071400bf025d002fc017c00d301350034c01a4064f07e50193c0a24064f) (ReplayFast.packedGroup 2 0x1c700270071c0ac401c707bf0071c11b401c704bd0071c110401c7043d0071c10e401c704350071c10c401c7042f0071c10b401c7044b0071c0d2401c7038f0071c111c01c703470071c0e1c01c707430071c0a6401c704f30071c113401c702cb0071c0dac01c704b50071c01a401c709130071c215401c708450071c191c01c7))))
def a8 : List (Nat × Nat) := [(23,0x3880f0060028c120080), (47,0x3880f9078028c120080), (52,0x3e01c00a304c01800b4059), (109,0xe046af08c01840b40370100074032016), (113,0x3880fc07c028c1380980400180040011), (117,0x1f808003e81d00c205b02800ec04001f), (141,0xdd817c07e02000fa07a03a01840ac03b), (154,0x3880fc078028c13c09804001e80e80700308158040016), (212,0x3880fc07c030014609c0400100032011), (430,0xe203801800a304c8100042011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52d00c4c16bc0313016302f74056e01d2015b81cf8056e088e015b839f8056e0896015b811f8056e0fee015b84008056e0522015b817b8056e05aa015b80858056e0292015b80af8056e01d6015b83398056e0a3e015b82d78056e0cca015b837c8056e01e2015b808a8124201330447004cc017c0133073f004cc025401330045004cc03540133002f004cc00a4013300fb004cc11340133044b004cc0be401330451004cc238c013302e7004cc1d3c013300ad004cc00ac0133010f004cc1fa401330033004cc1fe40133059f004cc0c2c01330021004cc1da4013301ab03fa40256008a0095806a80256005e0095802f8025600520095807d802560892009581e28025605d20095815c802560f760095814f8025602b6009583fd8025611d2009580d780256061a0095812280256063a009583ee80256004200958324802560b3e0095800880256002a00958000821f20053073b0014c00a4012b0057004ac016c101900298226800a60896002981f7800a6012a002981a5800a6069a00298159800a6069e00298166800a6089e002981cf800a601d2002981b5800a6071e0029807c800a608ae00298489800a60e9e00298320800a60c7e00298053800a60ea600298359800a600520188804ac1124012b03c5004ac112c012b0447004ac1cec012b03ef004ac0fb4012b03eb004ac0fa4012b00d5004ac0254013307fb004cc23a4013301af004cc09140133009900ccc0e3c0333019900cec0e7c033b019d0193c2034064f04670193c0b3c064f02bf0193c0b04064f00e90193c10bc064f044f0193c04ac064f00ab0193c01cc064f04310193c126c064f04350193c10e4064f043d0193c1104064f04bd0193c117c064f04d10193c108c0ca9019d8225806760332019d81cf80676088e019d81c380676071e019d806a80676004e019d807c80676033a0327815280c9e054e0327809580c9e002e0327803980c9e0bfa032780b381392033302b700ccc0b440333030b00ccc0c6c0333036b00ccc04ac0333001700ccc01cc033305fd00ccc01e40d110099815c802660f760099814f8026605a60099818680266063a0099800b802660fba0099831e802660c92009982078026600020099800d821f2012b044d004ac0664012b0245004ac0264012b00950193c1da405d5019980ad8066601aa0199839d8066603320327819380cce101a0333815e80cce001a07f68193c0e7c064f04470193c1cfc064f00270193c112c064f04490193c1efc064f073b0193c0fbc064f00f90193c0674064f02b50193c1194064f02a30193c113c064f042f0193c0474064f04310193c10d4064f04390193c10f4064f04410193c088c064f01650193c05ac064f016f0193c107c064f06950193c15d4064f07970193c0dec09690223825e8088e023a0223807c8088e073e022382258088e071e022382268088e088e022381f68088e07d6022381f48088e03160223828e8088e09ca0223822a8088e024e0223848d8088e08be022380a58088e029e022382308088e0ab2071a80cec03e4033b039f00cec112c033b038f00cec13cc033b044d00cec03a4033b036b00cec1534033b091300cec05ac033b05590240406660896019980ad80666071e01998223806660e7e019982268066605f20199822880666056e019981688066611c6019983a78066601f2019980c48066603160199808b80666007a019982ac8066606fa01998036819aa007b0449001ec111c007b003d00ccc01bc0d6d011781f68045e07d6011781f48045e02260117808b8066608c6082680c5c048c031701590307406260896018982238062602c2018980af80626074607e880adc0bec02b702b900adc0d5402b708e100adc047402b7009900adc03a40fc10045802f80116005e00458390801160892004581e280116004e004584698011604d6004583e780116089600458223801160686004581a3801160692004581c380116071e004580228056e00a2015b80ad806260e6e0189844a806260342018982e88062607ba01898454806260a920189811580626048a01898116806260e92018980d78062603560189817980626060a0189808e8062606ea01898095806260cce0189803e819aa02b7002700adc00bc02b7004500adc014402b702e100adc1efc02b7046d00adc12f402b7044100adc10f402b7043900adc017c02b7044900adc0f1402b702cb00adc056c031307fb00c4c23a4031301af00f34056e004e015b81658056e005e015b80228056e00a2015b82258056e0692015b81c78056e088e015b802f8056e068e015b81c38056e0502015b81a18056e0e42015b82248056e078a015b82268056e11a6015b80e48056e04d6015b81798056e023a015b804c8056e0e92015b847d8056e0356015b83a38056e060a015b81ba8056e002e015b83338056e00fa015b80a8815d200a304a90028c112400a303c50028c234c00a307cf0028c067400a301870028c1d9400a303af02ab401160f7e004580138011608da0045825e8011608820045821e8011608720045821a8011608620045814080116005e0045839d801160856004581588011602b6004580228014600a2018982378062601f602ca80adc009c02b7034900adc0a0402b7005f00adc00bc02b708d300adc09ac02b7044900adc038c02b700fb00adc0b8402b7015b00c4c23a40313024500c4c06bc0e91015b82238056e004e015b81588056e0056015b82258056e015a015b83df8056e08da015b825e8056e0882015b821e8056e0872015b821a8056e071e015b802f8056e068e015b81c38056e0502015b81a18056e0892015b80178056e078a015b81d38056e074a015b82ec8056e05e6015b83f78056e0eb6015b804c8056e0992015b83f08056e098e015b80348056e02b60189820980626072a0752807dc113401f708d3007dc112401f701c9007dc1e7c01f703c5007dc0f3401f703ef007dc0ecc01f703ab007dc135c01f70199007dc063401f703db007dc0ec401f70411007dc0f740c69) (ReplayFast.packedGroup 3 0x73f004cc056c0133009900c4c0a840313046500c4c0adc031302a300c4c139c0313042f00c4c04740313043100c4c10d40313043900c4c10f40313044100c4c07bc0313014700c4c055c0313064900c4c1d040313022d00c4c096c0313012b00c4c175c0549015b81228056e11f6082a804cc111c0133005f004cc1cfc01330095004cc0114013300d5004cc00bc01330029004cc03ec0133044b004cc1efc01330531004cc110c0133043f004cc10ec01330437004cc0fbc0133009900adc0e7c02b7015b00c4c1fbc0313000d00c4c10d40313047500c4c0a44031302f700c4c0b540313043900c4c10bc0313044f00c4c02b40313043d00c4c10b40313044100c4c2114031305e100c4c00640313))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12f8095804be0fba012f8010804be00e6012f8262804be0262012f82cf804be0c92012f80978062604560189800380626000201898008806260c3a0189824e8062604b20189809d8100a01330095004cc0114013300d5004cc00bc0133005f004cc00a4013300fb004cc1134013303cd004cc111c013307bf004cc1cec013303b7004cc0ecc0133) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12f81e2804be0ff6012f8225804be071e012f806a804be088e012f811f804be076a012f81d9804be06a2012f814e804be08a2012f8173804be0616012f818d804be015a) (ReplayFast.packedGroup 0 0x12f8224804be00be012f8474804be048a012f8017804be035e))))))
def a9 : List (Nat × Nat) := [(20,0x7101f80f8078030414609c04c02000c2011), (30,0x1c408e82a00d00300148080032008), (34,0x7101f80f00518240100060), (40,0x1c4060828c13e099), (74,0x7101f80f0051826012008003e01c4040011), (76,0x7101f80f0054028c13009004001c4040011), (125,0x1c4060828c13e09d), (139,0xe800a303881a80d2029), (151,0x3880f0054828c13c09004001f40f00710308080032011), (173,0x7101500a304f02400e2031), (197,0x5f010007d03881ac0b803b), (273,0x3ab1abc38817c07e028c13808003e81e40e206101800a404001d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bd0035c110400d7043d0035c10e400d704350035c10c400d7042f0035c119c00d7044b0035c111c00d702e70035c02b400d7038f0035c00ec00d7003f0035c057400d705150035c146c11f10053801a8014e071e0053806a8014e02560053800b8014e0a4600538451820a20093002f0024c00a4009300510024c01140093005f0024c1124009303c50024c1f3c009302e90024c0d54009307bb0024c0a7c009300490029c1fec00a708e90029c06bc00a7030d0029c091400a7031d0029c22fc00a700210029c1f7400a705d10029c08ac0b3d004983dd801260e9e0049822580126088e004980288012605d2004980568012601aa00498254801260892004981e280126089a00498469801260392004983e78012602b6004980248014e05a60053839b8014e112a005383cf8014e0342005382e88014e075a005381ee8014e0a92005381158014e0aae005382128014e045a0053811a8014e046e0053831e8014e114a0053801f8014e07f2080e8024c0bec0093011d0024c056c009307bb0024c1d3c009304bd0024c11040093043d0024c10e4009304350024c10c40093042f0024c10b4009304470024c0e1c0093044b0024c0ba4009300ad0024c0a7c009300d50024c009c009303ab0024c0ea4009303a70024c0e940093038d0024c00d4009308a50024c012400a700030029c002400a704590029c006400a7000f0029c126400a708a30029c0dcc10510049817480126088e004980248014e063a0053847d8014e0356005381868014e06ea0053800b8014e0cd600538035818f2009300610024c0084009306070024c01ac110100298022800a6005e002983df800a60a6200298221800a6087e0029821d800a6086e00298219800a60052004983f28012604de0049814480126085a00498040801260092005380298026608e20099807d809c2010307e50040c10b40103042f0040c10c4010304350040c10e40103043d0040c11040103044b0040c0e3c0103005f0040c0a1c010300e90040c0e7c010304470040c0e1c010303ef0040c0a140103044f0040c0a0c010304490040c00bc010303c50040c0ed4010303b30040c01dc010302710040c03ec010302730040c02b401030081004cc0904013307fb004cc23a4013301af004cc210401330277004cc091401330073004cc04ac01330807004cc025401330705004cc1c640133022b004cc0dec0133061d004cc19bc01330259004cc05440cc9009580a48025602be05ee8040c111c010302730040c00ac0103044b0040c02b4010307e50040c10b40103042f0040c10c4010304350040c10e40103043d0040c1104010302870040c03a4010303870040c09b4010307bf0040c0eac010303a90040c0e9c010303a50040c09d40103015b0040c0474010307f70040c1994010300050040c002c010301490040c0534010308110040c1084010303f90040c00dc010307af03cb401de0896007781c7801de01d2007781cf801de088e007781c3801de09e600778226801de08920077807c801de06d600778489801de0c8200778053801de0ea6007780af801de02de007782af8120a005300450014c017c0053002f0014c00a400ef00fb003bc01dc0103004d0040c016c054100778017801de00be00778022801de00520077807d801de089a00778469801de0892007780e4801de0f3e007781e2801de089600778223801de047e007781f7801de076a007781d9801de012a00778171801de06960077814d801de069a00778159801de069e00778056801de089e007781c3801de073e00778074801de08ae007783a7801de097a00778220801de087a0077821c801de086a00778218801de085e00778216801de0132007783fd801de11d2007780d7801de060e00778122801de062e00778010801de002a00778115801de108a0077830e801de0a5a0077812c801de029a0664800ac112c002b0073000ac0084002b038f000ac03a4002b0447000ac02b4002b0033000ac1c14002b064d000ac01dc002b0081000ac057c002b0011000ac0054021705a50085c19440217056b027a4026607de009981a580266089e0099822b802660e9e0099825e8026608820099821e8026608720099821a8026605660099802f80266069a0099807480266073e0099822380266070e009981718026600560099822580266015a009983e78026607d6009981f480266074e009981d2802660bb20099817a802660bb6009983f7802660f5200998020802660292009983c2802660a86009981fc802660a3e0099819880266067a00998407802661052009980e78026606de00998078802660dd600998297817e2012b002f004ac017c012b0045004ac00a4012b00fb004ac1124012b03c5004ac112c012b0447004ac1cec012b03ef004ac0fb4012b03eb004ac0fa4012b00d5004ac02540133038f004cc0264021707fb0085c23a4021701af0085c09140217010b0097c0a84025f02b50097c1194025f02b70097c0a94025f02a70097c02b4025f04e70097c113c025f042f0097c04ac025f00730097c1314025f04310097c126c025f04d10097c10d4025f045f0097c10e4025f04bd0097c11040879010b82248042e00be010b84748042e048a010b80178042e035e010b81e28042e0ff6010b80228042e01aa010b82258042e088e010b81da8042e0766010b81c28042e025e010b81cf8042e01d2010b80858062604560189830e8062604b20189833280626029a018980ab806260806018980958062605ae0189817e8062610920189805682162021700e90085c0e7c021704470085c0e14021700d50085c112c0217023f0085c00cc0217059f0085c18f4021703650085c04c4021700eb0085c1c14021700210085c00740217010b00c4c05240313031900c4c0a54031302fd00c4c19cc0313051f00c4c0054031300f10243404c60f7e01318298804c608860131821f804c608760131821b804c6086601318238804c6051e0131816b804c605b20131821681ff2006700330098c051c105d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d10035c098400d703dd0035c152400d7022b0035c03ac00d704250035c08b400d7080f0035c08dc00d7063d0035c00fc0f5d0053802f8014e08a2005383a78014e097a005382208014e087a0053821c8014e086a005382188014e085e005382168014e0896005382238014e005e005380148014e00a2005381738014e015a0053817c8014e053a005380ad8014e0e7e005380248014e008a0053806a8014e089a0053839d8014e0756005381d48014e074e005381d28014e08ce0053807c8014e006a005384508014e00a6006b8185801ae0ed2006b80d5801ae102a006b8030801ae0042006b8253801ae00d6008182cf802060a220081800180206001e04588035c1cec00d704510035c1d3c00d7) (ReplayFast.packedGroup 2 0x29c00bc00a700290029c014400a7015b0029c012400a700450029c035400a704a90029c017c00a7044d0029c112400a708d30029c072400a707cf0029c112c00a704470029c114400a702e70029c1d3c00a700ad0029c014c00d707370035c225400d7079f0035c068400d7))))
def a10 : List (Nat × Nat) := [(10,0x3880f805602000fa079039018406002f016808804001f00c8048022008), (20,0x7101f80f00518260120080), (25,0x1c408883e01000790308080032008), (36,0x3880fc078028c12008003e01c4040011), (41,0x7101f80f0054028c12008003c01c4040011), (59,0x1c407c02000fa079030808003a019), (74,0x3ab1abc2320a304001f40f207103300ec070019), (152,0x44015c0ac05182780a00300100078022008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81801a80206071e008181c380206015a00818226802060892008184698020603920081827980206076e008181da8020611f6008180d580206040a00818183802060a520081800b8020606ea00818117802060c960081823d802060092008181b9820a200d70101027c4014e0752005381d38014e0c460053819e8014e0896005381718014e059a0053801a8014e07de005381a58014e089e0053822b8014e0e9e005382268014e0892005384698014e0392005384078014e1052005384498014e03a2005383888014e03a6005380218014e01060053812e81dd2009305c10024c03fc09fd001d822580076006a001d807c80076073e001d822380076015a001d8075800761142001d8414800760e22001d80868107a001300290004c01140013005f0004c11240013002f0004c0f14001307cf0004c112c001304470004c1efc001300d50004c01240013038f0004c0024003b07fb000ec23a4003b01af000ec0914003b0019000ec0e1c003b039f000ec007400a707370029c225400a701a10029c174400a706db0029c0f7400a7024d0029c152400a7022b0029c08b400a7063d0029c051c00a7015d0029c147c00a705550029c147400a707970029c11041025001d802480076005e001d802f80076008a001d8014800760892001d81e2800760012001d83fd8007611d2001d80d780076048a001d800c80076073e001d822580076071e001d806a8007600a2001d8223800760e76001d81f78007607da001d81f58007607d2001d800e8014e015a00538029801ae08ce006b8167801ae057e006b8160801ae085e006b8227801ae0256006b8010801ae0862006b82e6801ae098a006b821a801ae09a2006b821c801ae08be006b821e801ae097a04408029c112c00a700450029c012400a7002f0029c017c00a700290029c112400a703c50029c002400a707fb0029c23a400a701af0029c091400a700190029c0e7c00a700d50029c03ac00a704470029c02b400a703870029c0e3c00a704a90029c009c00a707bf0029c14c400a704430029c10fc00a7043b0029c10dc00a704450029c0ed400a703b30029c03e400a700350029c079c00a705530029c228400a7010b0029c10e400a704770029c0a4c00a703010029c10f400a7042f0029c05cc00a704410029c10b400a7061d0029c0d5c00a702590029c1e3400a7076300f740076071e001d815d8007605ae001d816c8007601f2001d809580076002e001d80398007609ca001d80b3817f200330051000cc1f3c0033029d000cc1144003302e7000cc0c2c003301e5000cc0c6c003302d1000cc0084003307dd000cc17440033022b02cf4002608960009802480026071e000980228002601aa00098017800260052000980288002609520009802f80026089a000982248002611a6000980e4800260f9e000982238002607de000981f68002607d6000981f4800260e7e000980ad8002600a6000981cf8002600120019839b80066112a001983cf800660342001982e88006607ba001982a480066045600198116800660c7a0019809980066028e001980ae800660a3e001982d78006611ea0019828e800660df20019840780066089e0019822a8006608c20019822f80066024e0019808a8100a001300490004c014c0013039f0004c00bc001300290004c01440013015b0004c111c0013005f0004c1cfc001300450004c03540013044b0004c1efc0013073b0004c01ac001300ad0004c03ac0013001d0004c0064001304670004c0af40013042f0004c0474001300030004c0024010304310040c212c010304350040c00dc010304390040c22940103043d0040c1104010301ef0040c1e5c010301550040c03c4010300df0339400660896001981cf8006601aa0019807580066088e00198056800660e7e001981c780066089a001981e680066047e001981db8006607660019807c80066006a0019845280066021600198040800660ed2001980d580066025e0019812d80066024600198093800660bae00198116800660b7e0019832580066083e00198021800660296001982d78006611ea0019800c8053e09de0652800cc08fc00330361000cc103c00330021000cc0064029f02950243404be073e012f81c7804be09ca012f80b0804be02da012f83a0812da0217012b0085c005c021704e50085c05840c95001d802f80076008a001d8017800760052001d80288007601aa001d80248007602b6001d80298007600d6001d81cf80076088e001d839f800760896001d83df800760e76001d800e8042e08ce010b81678042e051a010b815e8042e085e010b808e8042e0862010b821a8042e0872010b821e8042e0882010b80f78042e028e010b80a78042e02de010b82cf8042e10be010b83038042e0cd6010b837c8042e0032010b81bb815c2003b044b000ec0114003b0049000ec014c003b039f000ec0354003b005f000ec00bc003b0029000ec0144003b015b000ec01ac003b00eb000ec111c003b00ad000ec1cfc003b038f000ec1134003b03cd000ec08fc003b00f9000ec00d4003b08a5000ec0264003b0081000ec1da4003b01ab000ec00740217003b0085c00fc021701470085c1ba40217064b0085c1604021708f50085c003c0d3d001d81c78007601aa001d811f800760b3e001d831e800760042001d800c80076003a010b81168042e0026010b818c8042e052a010b82438042e0d9a010b812d8148a0133012b004cc005c013304e5004cc05740c7900818223802060e7e008183df8020607de0081840f8020605d60081818480206086a0081808e80206089e0081821c80206087a008182208020603de008180b78088a00d7039f0035c111c00d7073f0035c112c00d704490035c1efc00d7073b0035c10ac00d703ef0035c11bc00d702e50035c22bc00d702d50035c0aec00d704310035c113c00d700f90035c10d400d704390035c10f400d704410035c088c00d701650035c05ac00d7016f0035c107c00d706950035c15d400d707970035c0dec0969) (ReplayFast.packedGroup 3 0x5380178014e0052005380288014e11f6005380d78014e010202f4800ec111c003b0027000ec017c003b0045000ec00bc003b0029000ec0144003b0009000ec0b8c003b034d000ec0d3c003b039f000ec0b34003b00f9000ec01ac003b03ef000ec0d2c003b044f000ec115c003b074f000ec007400a700cd0029c0cdc00a700c70029c092c00a7044b0029c02b400a704a90029c113400a703cd0029c0c5c00a700530086c008400910081822380206004e0081802f80206008a00818017802060052008180288020600120081817180206069a008181a780206073e008181668020601f2008180358020607de008181a580206089e0081822b802060e9e0081800e80206018e0081819e802060896))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5381838014e0f4e005381ba8014e0b56005382318014e104e0053808c8014e025a005383358014e00fa0666800ec0024003b03ef000ec0d2c003b044f000ec115c003b074f000ec12f4003b0441000ec10f4003b0439000ec00bc003b0029000ec0144003b02e3000ec1134003b02cd000ec014c003b01e7000ec00740103024503b44014e0012) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5381f78014e0696005382278014e08ae005382258014e071e005381a68014e073e005382238014e070e005381f68014e07d6005381f48014e035e005380d58014e05ea) (ReplayFast.packedGroup 0 0x14e048a))))))
def a11 : List (Nat × Nat) := [(4,0x1c407e03c014609004001c4040011), (12,0x3880f806082b81580a304c82400f007103080c0040011), (14,0x1c407e03c014609c0480200040011), (36,0x4f027010007d030816c07c03b010007c03a00e), (41,0x3880f807803041620af05182000fa07001f0058018008), (53,0x3e01c008003c81d00c205c02b80dc04001f), (76,0x8003e81d00e205c02800f006002d0100074022008), (133,0x2000fa074038817007802d0100074034011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1981e68006603960019801380066042a001981ed800660f16001982f580066115a00198360800660782001982f9800660456001982e78006604b60019836a80066047a001982e48006600be0019800c8011605c6004581a580116059a004582278011608ae004583a780116097a004582208011611160045821e801160872004580148011605ea004583fd80116035e01e68014c112c0053038d0014c0b8c0053025d0014c0914005308d30014c111c005300230014c0c5c005300210014c19340053007f02664008e048a002380d58008e040a002381838008e06ea073c800cc11240033002f000cc0f1400330447000cc1134003308d3000cc072400330009000cc085c0033021f000cc0ed400330795000cc0fbc003303ab000cc0ecc0033001d000cc127c003305e3000cc06fc003307cf000cc1c84003303cd000cc072c00330027000cc0854003303db000cc1e2c003305eb000cc22b4003306c1000cc0f04003305f3000cc08ac00330261000cc173c0033025b000cc094400330263000cc1b540033025d000cc08f4003305c9000cc091400330237000cc017c00330029000cc035400330655000cc04cc00330157000cc167c00330023000cc1fec003301af000cc05cc00330131000cc0064008b00210022c0e1c008b055501884008e04ba0023806a8008e0caa002380ab8008e02720023809b8008e11a6002382258008e088e0023839f8008e0122002380568008e004600458010801160f5e0045846380116096e004581028011606360045808e8198a0053044d0014c234c005302170014c087c005303cd0014c1124005301c90014c0eac005303ef0014c0ecc0053001d0014c0ed4005307950014c0f140053049f0014c178c005302150014c0f6c005308ad0014c173c0053025b0014c1e2c005306d50014c0974005307210014c1724005302450014c009c0053026b0014c112c005307bf0014c11b4005307490014c0b2c005304bd0014c06bc005301ab0014c08140053038d0014c222c005302f30014c0c140053033b0014c0dd4005300c9028740076043e001d81fa800760822001d81ef81b020013005f0004c00bc001307210004c1124001303c50004c009c001307cf0004c112c001304470004c0114001300290004c014400130009000ec0a1c003b0283000ec0a24003b0387000ec0e7c003b038f000ec014c003b001d0086c08f4021b07450086c22a4021b02710086c1cdc021b08950086c1744021b03dd0086c1524021b022b0086c08b4021b010d0091c0904024707fb0091c06bc024706db0091c2104024702770091c09f40247012b0091c01cc024705550091c05440bf9010d8116804360fca010d821680436085e010d821880436086a010d821c80436087a010d822080436097a010d814480436073e010d81c38043607de010d814280436089e010d81f68043607d6010d81f48043604ea010d808e8043600ae010d813b804360356010d80bc8043604f2010d813f8043600c2010d8357804360196010d82758043609a2045e800ec017c003b002f000ec00a4003b0051000ec0024003b0283000ec014c003b07e5000ec10b4003b042f000ec10c4003b0435000ec10e4003b043d000ec1104003b0357000ec112c003b0447000ec09cc003b00ad000ec0a24003b038f000ec0a1c003b039f000ec0e1c003b0045000ec1124003b03c5000ec009c003b07cf000ec1efc003b001d0086c1cdc021b08950086c0684021b03ad0086c0f74021b024d0086c155c021b04250086c08d4021b02370086c0204021b040d0086c0534021b01630086c147c021b051d03c64020601fe0256802bc04ac00af0375002bc19ac00af007d03334014e0892005381228014e11d2015a800ec111c003b0027000ec017c003b0045000ec00bc003b0029000ec0144003b0009000ec09cc003b0287000ec0a24003b039f000ec09c4003b00f9000ec01ac003b07e5000ec10b4003b042f000ec10c4003b0435000ec10e4003b043d000ec1104003b044b000ec02b4003b038f000ec0fbc003b0285000ec113c003b0283000ec1124003b03c5000ec1efc003b001d0029c09e400a7003f0029c09d400a707fb0029c09dc00a7012b0029c01cc00a705230029c16a40f2d003f807c800fe088e003f81c3800fe0896003f808e800fe00c2003f8111800fe02c2003f80b2800fe0dd2003f81bd819c2003b0271000ec1f94003b042d000ec10bc003b0431000ec10d4003b0439000ec10f4003b0441000ec111c003b0387000ec0fbc003b0285000ec113c003b0289000ec1124003b08fb000ec06bc003b01ab000ec09d4003b0277000ec0474003b0223000ec0dd4003b0165000ec05bc0ae9000980178002600520009802880026008a0009802f800260e420009822480026078a000983e780026089600098223800260f7e000982988002608860009821f8002608760009821b8002608660009839d800260012001d811e80076009a001d802b800761152001d81748007605ce001d82388007605c6001d823380076048a001d81c780076070e001d81cf800760e6e001d844a800760ba2001d81ee800760a92001d811580076045a001d800e800fe05b2003f801f8014e0ff6005380b98014e05ae0053816e8014e0256005380398014e0aaa005380a8817f2007f02d9001fc0b9c007f039f001fc0914007f02e3001fc1884007f08af001fc0b54007f0179001fc0184007f02df001fc181c007f00f5001fc04a4007f0165027240076048a001d80d7800760356001d816a8007605ae001d80958007606ea001d83a080076027606668004c00bc001300290004c01440013005f0004c1c84001304490004c0f14001307cf0004c112c001304470004c0024003b02e3000ec0d3c003b00ad000ec0074007f0737001fc2254007f01a1001fc1744007f03ad001fc0f74007f08a9001fc1524007f022b001fc155c007f0425001fc0914007f022d001fc08d4007f0237001fc014c007f0317001fc0084007f064d001fc00fc0ca5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d000cc085c003303b5000cc1e54003303c5000cc127c003305e3000cc0854003303db000cc22b4003306c1000cc09840033078b000cc098c00330721000cc072c0033023d000cc08dc0033005f000cc009c0033044b000cc111c003307bf000cc1114003300190022c1f94008b02810022c0a1c008b02830022c09cc008b02710022c10b4008b038d0022c10bc008b08990022c10c4008b04350022c10e4008b043d0022c1104008b07730022c11ac008b00d903a54006608920019801780066078a0019822380066089a001984698006603920019800480066042e0019810f80066076a001983ca8006607de001981d58006607660019800e80066093e001982f180066037e001983e7800660e42) (ReplayFast.packedGroup 2 0x4c1134001304490004c234c001301c90004c0fbc001303b50004c0ecc001303ab0004c00bc001303c50004c002400330795000cc085c0033021f000cc00740033049f000cc178c00330215000cc0f6c0033079f000cc1134003308d3000cc00240033002f000cc087c003303cd000cc1124003301c9000cc0eac003303ef000cc0ecc0033))))
def a12 : List (Nat × Nat) := [(4,0x1c4078028c120080), (14,0x3fc1fa0d506082ec16e0a4), (17,0x7f83c01de0e006082c415e0a304f02400e006c01e00a404001d), (20,0x1c407803bc1c00c1058828c13c09003801b005202000e8044018008), (31,0x75635787101f80a304e02000fa079038818406002f014808003e01d), (41,0xe203e01e00a304f02400e2031), (43,0xfa07103400f007003001680a4018008), (64,0x1c08d5e0e0030817c0a801f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf90009c003c002708170009c232c002702ff0009c0cac002701a90009c0c3c0027043d0009c01cc0027039f0009c0aa4002700ab0009c1104002705a90009c1d44002702630009c004c01b3014b006cc054401b3016f006cc15640cd9001381cf8004e0a3e0013833f8004e01be07968007c03e4001f044b0007c0e34001f044d0007c111c001f023f0007c02a4001f05090007c23cc001f00b50007c02f4001f01530007c05a4001f007f0007c146c001f05850007c005c001f00130007c003c01b3030b006cc0a4c01b302fd006cc147c01b30753006cc121c01b300a5034840356089600d581c680356089a00d5822380356065a00d5818e80356061a00d58054803560a1200d58039803560e2e00d5805d80356017a00d58348803560dea087c8048c0edc012303b30048c0ea4012303a50048c0f3c012308690048c06e4012305270048c05fc0ba900758226801d6089200758469801d60392007581db801d6076a00758101801d6036605fe8022c1124008b03c70022c00bc008b00270022c1134008b044b0022c111c008b03250022c0d1c008b07430022c038c008b00a90022c0e04008b05090022c1d44008b01530022c098c008b06ed0022c0cbc008b017303e64006600120019801780066089a001982258006608920019822380066047e001981f7800660756001981d480066074e001981d28006600320045839f80116008a00758048801d6058600758169801d605a200758167801d6051a00758160801d6104a0075815e801d60152007581c4801d60a12007581cf801d6089e00758030801d601720075805e801d602a6007580b4801d60b2e007582b1801d60b2a0075828f801d60b0e0075828e801d608b200758348801d6000600758052801d600ea00d5830380356023600d583cc81242012300090048c00bc012300190048c0114012304470048c1cfc0123044d0048c112c012304490048c08fc0123038d0048c024401ab022d006ac232c01ab0017006ac21a401ab00a9006ac142401ab030b006ac0c3401ab02eb006ac0c2401ab0293006ac02d401ab00b9006ac054c01ab0169006ac0e7c01ab00f9006ac23cc01ab051b006ac165c01ab051f006ac161c01ab0679006ac056409210091822580246071a0091800480246005e0091800c80246008a00918223802460e7e00918224802460f7e009182988024608860091821f802460756009181d480246074e009181d28024600be0091807c8024600fe0091837f8024608e60091814b8024605de009180d480246061e0091821a80246055200918030802460862009180c380246085e0091821680246012200d5800d80356003e00d5822c8035606e200d582b18035600de063e8048c1124012303c90048c111c012300610048c112c012300ab0048c0e34012307cf0048c0eac012303a90048c0e9c012303a50048c129c0123003b0048c08ac012300030048c17cc012304590048c08cc012305950048c020c108d003b8225800ee071a003b8226800ee0c9a003b835c800ee0076009180ae8156200ff00f9003fc02d400ff00c9003fc0dfc0d11005f82268017e0896005f82238017e065a005f817d8017e063a005f80548017e0a12005f80308017e0162005f805c8017e017a005f82b18017e0b2a005f843e8017e0006005f800f81932008b04470022c1cfc008b00270022c13cc008b044d0022c112c008b07bf0022c0c94008b046d0022c0d1c008b03490022c1d0c008b00e30022c0b2c008b02f30022c0c54008b00a90022c0e24008b05090022c23cc008b07510022c0184008b00b50022c02fc008b01530022c05a4008b02630022c146c008b00a30022c1a641051002f8226800be0892002f8469800be0392002f83e7800be07de002f81d5800be0796002f8109800be0442002f83f8800be0c2a002f81df800be07e6002f83bb80f6a00330009000cc113400330449000cc234c003301c9000cc13cc0033044b000cc111c0033023f000cc0edc003303b5000cc219400330545000cc21840033022f000cc0064005f073f0017c00bc008b0045002fc017c00ff02c3003fc0b4c00ff02cf003fc0a3400ff02bf003fc0af400ff02c9003fc02a400ff0389003fc142400ff039f003fc0dd400ff00c7003fc02c400ff00b9003fc02ec00ff0153003fc11f400ff05ab003fc193c00ff0649003fc15d400ff0583003fc0d7c00ff000302584017e088e005f839f8017e005e005f80228017e089a005f82248017e11a6005f80e48017e0896005f83df8017e00be007f81cf801fe01f2007f803f802460b7e0091804880356019200d5837f80356102e00d58191803560f4a00d5821e80356018e00d5828f80356088200d5820f80356081600d5807e81e5a0193044b0064c0e340193044d0064c02d4019301690064c192c019300a7033c40246089a0091822580246088e0091817f80246060600918054802460a12009180638024601620648803fc017c00ff00f9003fc112c00ff038d003fc113400ff0447003fc08fc00ff08cb003fc005c00ff0013003fc003c00ff00a9003fc142400ff08f3003fc0bac00ff0309003fc0a4c00ff0303003fc02d400ff00b1003fc044400ff0169003fc031c00ff051b003fc193c00ff0695003fc000c090d005f82268017e0896005f82238017e065a005f81a08017e061a005f80548017e0a12005f80638017e002e005f805881922008b044d0022c112c008b04470022c0cac008b030b0022c0b44008b033f0022c02a4008b05090022c005c008b00c70022c02c40c91002f8223800be0e7e002f8013800be09e6002f8226800be0896002f811f800be068a002f814c800be064a002f81a3800be0692002f83a1800be0596002f8179800be0676002f8182800be0152002f81c4800be0a12002f800b800be06ea002f82b4800be0e2e002f8290800be0a2e002f82d8800be0b56002f80018123a00330865000cc234c00330203000cc113400330449000cc072400330213000cc1e8400330221000cc06540bcd) (ReplayFast.packedGroup 3 0x45804880bfa0033044d000cc1124003308d3000cc0724003303b7000cc0ed40033020302ff4004e088e001380048004e005e0013806c8004e089a0013800c8004e008a0013803a8004e01220012806cc0e0401b3038701954004e005e001382268004e0896001382248004e088e0013811f8004e002600d981618036605a600d9816880366059e00d9814680366058200d9815f80366015200d981c4803660a1200d981cf8036600e600d982b480366017600d9805e8036602a600d980b4803660d2200d9837b803660af600d9828f803660ad600d9828e80366109600d98248803660b2a00d9806f80366013e076a8009c00bc0027044d0009c112c002704470009c1efc0027038d0009c03540027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfd8226803f6089600fd8223803f6047e00fd81a2803f6053200fd8192803f6069200fd8165803f605c200fd8182803f6015200fd81c4803f6070200fd8284803f6006a00fd81f3803f6002e00fd838b803f6016a04a2802ac226c00ab0055007ec230c05950045822680116048a0045800c8011610da00458187801160f22004580448011605de) (ReplayFast.packedGroup 0 0x3f6001200fd8022803f6004e00fd802a803f60026))))
def a13 : List (Nat × Nat) := [(7,0xe203f01f00c005702b014609c04001f40c204101c008003a011), (9,0x7101f80c0051827c13809004000c0040011), (12,0x1c407882c015e0a3), (23,0x1c407c83c414609f), (29,0x1c407e027012008003e8170070030014809804001d0088038018008), (34,0xe203c41800a304e0240062011), (42,0x3801800a304e0240042011), (47,0x1c407e030015c0a805182000f8038018008002200c), (58,0x1c407882bc1520a3), (63,0xe2050410007d030808003a00c), (72,0x3c41760ad054828c138090), (100,0x1c40a082000fa07402e008003a00c), (106,0x1c407e030015c0ac05182000f8038018008003a011), (108,0xf8060028c072037), (126,0x3880fc06002b014609c04802000c0011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49816b8012605d6004981858012603ce0049801080126073e0049821c801260092006f8035801be087a006f8220801be0f2e006f8388801be0b72006f8041801be014a05348032c12a400cb08d30032c112400cb03ef0032c0eac00cb02130032c21ec00cb077701ed4010e0896004381c68010e088e004383df8010e0a62004382218010e087e0043821d8010e07de004381f68010e07d6004381f48010e0756004381d48010e074e004381d28010e05b20043817e8010e102a0043823c8010e05da0043818c8010e052a004380568010e006a0043800b8010e0872004382188010e0706004381ba8010e089e004383258010e087a004382178010e0086006580378019600f20065822080196085a006582c0801960cce006582b3801960b060065825e80196025a0065822a8019608b20065822f801960ac60065803281182025f08bf018e4038e05c200e3818a8038e0e1e0304803ec113400fb0449003ec234c00fb01c9003ec0f3400fb0721003ec0f1400fb0227003ec073400fb01bb003ec06d400fb0245003ec12e400fb023d003ec1b9400fb025f003ec1cec00fb0051003ec00bc00fb00e3003ec004c00fb007d0097c0b04025f02bd0097c0afc025f080d0097c0b44025f00e90097c00340ffd007d8223801f60e7e007d8469801f604d6007d8225801f6047e007d806a801f6002e007d807e801f600e6007d8086801f6073e007d803b801f60546007d815a801f606ea007d8368801f600c2007d82d5801f60b62007d803e804be010e012f838f804be091a012f80558048e080e01238385819da021b044b0086c111c021b02f90086c238c021b06d10086c01f40e1100fd8153803f600ee031a806ac0c2c01ab007701524004e06aa0013817d8004e063a001381868004e0572001384708004e01d207fe8007c0024001f00270007c112c001f04470007c1efc001f05310007c110c001f043f0007c10ec001f04370007c10cc001f000f0009c1f940027027b0009c0a04002702890009c09c40027042d0009c02a4002703890009c0e04002708c30009c23cc0027042f0009c02bc002704310009c02d4002701110009c054c002701690009c10d40027051b0009c10e40027043d0009c1104002704bd0009c1e5c0027074f0009c169c002703e70009c11c40027002f0009c147c08a1000f80048003e004e000f82268003e0f7e000f82988003e0886000f821f8003e008a000f802a8003e0026000f80868003e00ea000f80488003e001e00d5823980356058600d580f380b6a001f044d0007c0024001f010d0007c0244001f00750007c0114001f00270007c0154001f00130007c112c001f04470007c02a4001f03890007c0e04001f05090007c02ec001f00bd0007c0304001f000f006ac0aec01ab02c1006ac0afc01ab0021006ac136401ab0073006ac1a4401ab06f7006ac107401ab003704254003e089a000f82238003e0896000f80548003e0702000f82848003e0012000f80868003e0122000f807e8003e00ea000f80228003e004e000f802a8003e0026000f84698003e01aa000f845b8003e001e012381f38048e046a07a08086c0024021b044d0086c04cc021b010d0091c232c0585010d8226804360012010d809980436045a010d843480436025e010d809180436008a010d80138043600aa010d8009804360896010d8223804360152010d81c0804360a12010d805e80436021a0137815d804de05820137815e804de057e01378010804de00e605348086c005c021b08b70086c0434026f0021017e404ce025e01338091804ce001201338022804ce004e0133802a804ce002601338225804ce088e013383df804ce0a6201338221804ce087e013381d5804ce0752013381d3804ce074a01338099804de08e60137814b804de058601378196804de061e0137816d804de05de0137821a804de071a0137807c804de015601378010804de00c20137801a804de070601378218804de007601378253804de0c9601378217804de000601378041804de085a013782ca811620267044d0099c112c026704470099c0eac026703a90099c0e9c026703a50099c02a4026703810099c14240267005f0099c02c4026700b90099c02f40267007f0099c0a34026702bb0099c0b04026708250099c0af4026700210099c01840267064d0099c158c026705950099c000c08b1012f8091804be0012012f8022804be004e012f802a804be0026012f8226804be0896012f8223804be047e012f81a2804be0532012f8192804be0692012f8165804be05c2012f8179804be01fa012f818a804be0152012f81c4804be0702012f8284804be07ce012f801a804be10d2012f8030804be016a012f805e804be045a012f82ca8128a024700090091c0114024700270091c0154024700130091c11340247044b0091c111c024707bf0091c2194024708610091c08bc024700fd0091c048c025f08170097c0b0c025f032d0097c232c025f02db0097c0bbc025f02ff0097c10f4025f038d0097c03e4025f00ad0097c00d4025f03750097c1104025f05510097c0124025f064b0097c095c025f00790097c16e4025f00a503364048e089a012380048048e10c20123807e8048e10ca012381178048e008a012380138048e00aa012380098048e0896012382238048e0e76012381f78048e07da012381f58048e07d2012381d58048e0752012381d38048e074a012380548048e0712012381c08048e0a120123805c8048e0176012380868048e05a6012382338048e059e012381468048e104a0123815e8048e057e012382178048e089e012381ba8048e0ad2012382b38048e0862012382c18048e08aa0123821a8048e08720123821e8048e08820123825e8048e08be012382308048e00ca012382b18048e0df60123800181162021b00b50086c111c021b044b0086c02a4021b07bf0086c22d4021b08ff0086c1454021b00350086c03fc021b02570086c1de4021b04410086c1d3c021b043d0086c1eec021b04390086c10d411f9) (ReplayFast.packedGroup 4 0x1780078005e0012001782268005e0892001784698005e0392001781e68005e0e42001781e28005e044e001780e68005e0376001780da8005e048a0017825c8005e047a001783728005e004e001782258005e088e0017811f8005e00fa0017820a8005e025e001780328005e0e7e0017800b8010e071e004381678010e051a0043815d8010e05820043815e8010e057e004381688010e015a004380108010e06ea004380308010e00e6004381cf8010e0a6a004382d88010e0b56004382d68010e010a004380438010e0e12004382b18010e0b06004380018123a002f0447000bc0024002f044d000bc1124002f08d3000bc0724002f03cd000bc1c84002f03c5000bc089c002f01cd000bc06ec002f0027000bc12e4002f023d000bc1054002f0065000bc1cfc002f01b5000bc0914002f06e5000bc097c002f026b000bc112c002f023f000bc0e34002f00e3000bc03e4002f0043000bc02ac002f0049000bc005c00df04d50037c01cc00df02e50037c0b5400df02e70037c0dd400df00610037c1b4400df039f0037c16c400df05ab0037c16b400df00870037c123402450049822580126088e00498469801260892004981e28012600120049837280126089a004980e4801260e42004981e68012609720049811e80126044e004980e680126048a004980da801260376004980138012601c60049807c8012600860049805580126082a00498032801260f7e))
def a14 : List (Nat × Nat) := [(7,0x7101f80c00518270120080), (9,0x3880fc07c02b81580a8051826010007c03080c0040011), (11,0x7101f80a304e0240100011), (50,0x7102000f905e02e0146099), (106,0x7101f00ac051826010007d03080b004001d), (113,0x1c407002b81580a304f018003a011), (126,0x7101f00ae051826010007d03080b804001d), (134,0x7101f00a805182600f003001780b402200c), (145,0x5b825c07e03801a80cc03e01800bc054026), (151,0x1c407e02b81580a304f027012007c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb30096c009c025b04490096c1f3c025b088d0096c0164025b03890096c0f44025b03b90096c0edc025b08d30096c0724025b018d0096c071c025b02670096c1e54025b07bf0096c1cec025b012d009dc020c02770137009dc004c02770139009dc0e7c0277051f009dc1d4c0277051d009dc03c402770797009dc11040277043d009dc10e402770435009dc10c40277081d009dc207c0277042f009dc0dd402770061009dc1aec08c90139817c804e606160139847181c22026f0305009bc20cc0561012d802f804b6089a012d8223804b60896012d8054804b6001e012d807d804b60012012d8017804b601b2012d8284804b602d2012d80a9804b60176012d805c804b60166012d8058804b6004e012d8224804b60f9e012d8446804b600b2012d81c4804b607a2012d81dc804b6076e012d8469804b60392012d80c6804b6038e012d8133804b60f2a012d811d804b60f7e012d839d804b6076a012d8432804b60a8a012d8117804b6025a01378099804de026e013981cf804e60a3e013983a9804e60a3a01398078804e60f2e01398220804e610360139821e804e6018e0139821c804e60c9e0139821a804e60862013983f7804e6085e0464809bc08bc026f030b009bc1f54026f08e3009bc031c0b95013381aa804ce057201338470820ba025b00190096c20d40561005f82248017e0f9e005f80078017e111a005f80048017e089a005f84698017e0392005f81da8017e00de005f80528017e0116005e8052c0f1c014b01b904164017e076a005f82268017e11a6005f82248017e0392005f80048017e00de005f84348017e045a005f80078017e02f2005f82238017e0896005f80548017e01f6005f80178017e01b2005f82848017e02d2005f805c8017e0166005f80138017e0f9e005f84468017e00b2005f81c48017e07a2005f81dc8017e076e005f80c68017e038e005f81338017e0f2a005f802f80296014a012d8055804b60186012d817c804b605e2012d807a81d4a0187044b0061c0e24018704470061c02a4018700d90061c1f1c018705390061c03a4018700cd019c402ae056e00ab8156802ae01ea07528052c0164014b02f30052c0ac4014b03470052c1d0c014b03350052c14e4014b07530052c030c0cf5008381538020e062a008381768020e06360083807481f1a00df02430037c080c0b11000f80048003e089a000f82248003e11a6000f80e48003e0766000f81d48003e001e006f81e9801be0f2a006f810b801be043a006f80378020e078a008383718020e003a008380248020e1162008383638020e0daa008384568020e041205ce8037c234c00df000f0037c1e5400df02370037c002400df021d0037c064400df00270037c112c00df04470037c1efc00df04450037c0ea400df00d90037c01bc010707e50041c09ec010702810041c09c40107042d0041c02a4010703890041c230c0107042f0041c02bc010704310041c02d4010700b70041c10d4010704390041c10f4010704410041c01f4010702730041c1b1c010705150041c1ebc010703d70041c0f6408d5007d8138801f611a6007d83ca801f6046e007d8226801f603da007d8024801f604de007d81de801f60de2007d812981b0200df08d30037c002400df000f0037c087400df044d0037c085c00df07950037c0f4c00df04490037c072400df07bf0037c14c400df04430037c10fc00df03a90037c01bc00fb06c7003ec1b2400fb08ad003ec179400fb05cf003ec080c00fb01fd003ec01f4010704730041c0b0c010701e7016d401f6088e007d8224801f6089a007d8469801f60392007d8007801f6042e007d8004801f6043a007d83ca801f60752007d8037801f60d92007d82f1801f6037e007d80de801f6004e007d82f4801f60f9e007d80c8801f607a6007d8363801f6115a007d83c0801f60782007d82ab801f60bca007d82e7801f60412007d8416801f603fa007d812d801f600aa007d8022801f601b2007d811b801f60896007d839d801f60152007d81c4801f60a12007d846b801f6016a007d8059801f60172007d805d801f60ade007d84768203200df00090037c011400df08d30037c003c00df021d0037c113400df02170037c112400df01c90037c112c00df04470037c005c00df00430037c012400df01bd0037c0f1c00df06cf0037c182400df025b0037c097400df006f003ec0bfc00fb030f003ec0bbc00f3038b0299401be0892006f8007801be11a6006f8004801be043a006f8024801be078e006f8021801be03da006f8022801be088e006f80c8801be01b2006f8226801be0896006f8054801be11de05088024c1134009304490024c234c009301c90024c1e2c009303d30024c0fbc009303b90024c0ecc009303ab0024c135c009303db0024c0fd4009303c30024c0f7c0d81004382268010e0892004384698010e0392004383c58010e043a0043810b8010e07de004381d58010e0752004381d28010e03fa004384348010e0b9e004383678010e0a4e004380f48010e09ae03da800bc234c002f021d000bc1134002f0217000bc1e54002f0449000bc0724002f0203000bc2194002f019302f24003e0012000f80138003e089a000f82248003e11a6000f80e48003e0896000f82238003e07de000f81f68003e07d6000f81f48003e001e001781e68005e078a001783908005e0dca001781138005e0972001780e68005e047a001781228005e036a001780dd8005e002e004383f28010e050a004381448010e04e20043813b8010e04f20043813a8010e085a004382278010e071e004380398010e0706004381ba8010e00c2004382178010e08620043821a8010e08720043821e8010e08820043825e8010e00860049820a8012600ca0049814380126073e004982d8801260b5a004982d58012608be0049822a81182008700270021c0a04008704490021c0f140087044d0021c234c008701c90021c1c84008700090021c0f34008704b90021c08f4008700510021c00bc0087026f0021c01dc050d) (ReplayFast.packedGroup 3 0x75009dc20b40277083f009dc135c027701a7009dc091c027707cd009dc0f6c0277022b009dc0ec4027703fd009dc0f0c02770261009dc0f740277053f009dc08b4027705d3009dc193402770517009dc1ad402770249009dc07740277022f009dc1674027703f7009dc1a0c02770235009dc04ec028f01f100a3c19e4028f010700a3c18bc028f02a500a3c0a2c028f02b500a3c0a9c028f02b700a3c15ac028f06b100a3c006c028f001f00a3c15fc0955013b8013804ee09e6013b8223804ee0692013b81a3804ee0afe08ba8096c017c025b044d0096c111c025b044b0096c02a4025b000f0096c03ec025b00090096c00bc025b00d90096c1424025b01690096c054c025b00bb0096c02e4025b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1690096c02cc025b00b10096c009c025b04490096c1f3c025b088d0096c0164025b03890096c0f44025b03b90096c0edc025b08d30096c0724025b018d0096c071c025b02670096c1e54025b079f0096c08e4025b025f0096c13cc025b023f0096c0fbc025b03eb0096c0ecc025b03ab0096c0ea4025b03a70096c0e94025b012d009dc0f1c0277) (ReplayFast.packedGroup 1 0x96c017c025b044d0096c111c025b044b0096c02a4025b000f0096c03ec025b00090096c00bc025b00d90096c1424025b))))
def a15 : List (Nat × Nat) := [(7,0x1c40518270120080), (11,0x3880fd07882bc14609f), (33,0xe203f41e20ad051827c138090), (36,0x38810007e82e014609f), (47,0xe202b414609f0480200082011), (55,0x3fc1e20be05d82bc15a0a6), (60,0x3701b007603701800bc05a029), (62,0x38811c08003f414609f04e0240082010), (65,0xe204a02300f807002b81500a304c010405c011), (82,0x3c416e0ad054828c130090), (85,0x5f01f00cc051826010007d03d0184078018), (97,0x71025011807c03301800a30480184082029010006402200c), (150,0xe2028c13e0900400104060011), (153,0x1c40bc04601f80f8054028c13008003e0184040011), (155,0x38812c09404601c00ac054028c13009003000f0060020), (156,0x4a01f00ac054028c13007801b80c005e011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3890041c234c010704490041c07240107000f0041c1e7c010703d10041c009c010707cf0041c13cc010703ef0041c0fb4010703eb0041c0fa4010703b90041c0ecc010703ab0041c0d14010703050041c113c010700830055c0d1c015700ab0057c0f24015f04a90057c0eb4015f079d0057c0f6c015f02610057c13b4015f03490057c15a4015f056b0057c202c015f04550057c1184015f05870057c15fc015f013f0057c0bcc015f02350057c1bb4015f05f30057c05cc065d00ab8013802ae089a00ab8223802ae089600ab8054802ae0e4200ab81c0802ae0a1200ab8059802ae017200ab805d802ae003e00ab8041802ae068e00ab83df802ae08da00ab825e802ae088200ab821e802ae087200ab821a802ae086200ab8217802ae085a00ab800d802ae05c200ab814c802ae117a00ab81c4802ae001200ab8224802ae056200ab809b802ae126200ab81e3802ae100a00ab803481f2a010700270041c006c010708bd0041c112c010703890041c1c840107044d0041c003c010703d10041c0024010708d30041c1124010703cb0041c0884010700650041c1014026d001f82268007e088e001f82258007e0152001f83908007e0702001f82848007e02d2001f80a98007e0162001f80138007e0036001f845e8007e0712001f84698007e0892001f80e48007e001e001f83cf8007e07a2001f80048007e0f7e001f839d8007e0856001f81f78007e0756001f84318007e10d2001f809d8007e045a001f802d8007e00be001f84608007e003e008382548020e0f3a008381ed8020e04c2008381268020e010600ab828e802ae015600af828f802be0f2e00af8220802be104200af821e802be019a00af821c802be0c9200af821a802be102a00af8010802be0862046e8055c0b9c0157031b0055c0ce4015700210055c03340c91008382268020e088e008382258020e0152008383908020e0702008382848020e02d2008380a98020e0712008380138020e0892008383df8020e08da008381708020e062a0083819a8020e068e008380108020e08520083826c8020e094a008383a98020e01da0828802fc113400bf0869002fc234c00bf0795002fc085c00bf021d002fc07f400bf018f02e74007e004e001f800d8007e0012001f84318007e089a001f82238007e0896001f80548007e0e42001f81c08007e0a12001f80598007e0172001f82248007e014a001f80078007e00b6001f80418007e117a001f80588007e10d2001f81168007e003e005f809d8017e02d2005f81c48017e1182005f802f802ae054200ab8055802be004204d8802fc112c00bf001b002fc002400bf0863002fc009c00bf08bd002fc113400bf0869002fc08b400bf000f002fc04ec00bf0447002fc02a400bf0721002fc0e0400bf0509002fc02c400bf08c1002fc112400bf00a5002fc007c00bf0169002fc0e2400bf00b3002fc02e400bf005b002fc017c015f039f0057c1474015f01530057c147c015f00830057c02f4015f04f30057c08fc015f00e90057c1574015f00c30057c156c015f055f0057c1654015f02910057c0bdc015f00010057c137c08f9005f83908017e05f2005f806180ada00b7044d002dc234c00b70449002dc072400b7079f002dc0f4400b703b7002dc0ecc00b703cb002dc084c00b707a1002dc088400b701e3002dc1fb400b703e3002dc179c00b70207002dc08340ba9001f81708007e05e6001f818a8007e0562001f80108007e001a064c800dc003c00370009000dc009c003708d3000dc1f3c003704f3000dc11340037044b000dc112400370447000dc1efc0037088d000dc03ec0037018d000dc00bc003700d9000dc1e540037001b000fc1f94003f027b000fc0a04003f0289000fc0a1c003f026f000fc10b4003f00a9000fc0e24003f0059000fc0e7c003f00e9000fc10bc003f00af000fc10c4003f00b3000fc054c003f0169000fc10d4003f055f000fc147c003f051d000fc10e4003f07d1000fc1e5c003f0441021e4006e089a001b80078006e07a2001b81dc8006e076e001b82248006e11a6001b80e48006e031a001b80e38006e04ce001b83ca8006e0012001b80178006e01f6001b83e78006e111a001b80138006e0896001b802f8006e064a001b81968006e0656001b81548006e071e001b81cf8006e00b6001b80748006e025a001b81908006e0276001b817f8006e0036001f81228007e0112001f800c80c3a0037000f000dc03ec0037005f000dc113400370009000dc234c0037018d000dc1e54003703d1000dc0ee4003703b7000dc1124003701c9000dc071c00370267000dc009c00370325000dc0cb40037044b000dc0e3c0037002f000dc0cac0037039f000dc1f3c0037088d000dc0aa40037005b000dc03a40037012d000dc0c840037013b000dc0bfc003707bf000dc14c400370443000dc10fc00370473000dc10d400370431000dc10bc0037042d000dc0a5c00370447000dc03640037079f000dc08e4003704f3000dc0fbc003703ab000dc0ea4003703a7000dc0e9400370147000dc0f1c00370075000dc135c00370805000dc0c3c003703db000dc00cc003707fd000dc0ec4003701eb000dc031c0037053f000dc0c8c0037022d000dc19340037022f000dc006c003f001f00a5c1a0c0297045900a5c08d40297036d00a5c0de40297047f03174051e001e0147807d8051e00be014782268051e0012014784698051e031a014783ca8051e07a2014781dc8051e076e014782248051e0392014780e38051e04ce014780138051e064a014781968051e0896014781c78051e005e014781958051e073e014783e78051e111a014781548051e00b6014780748051e025a014781908051e02760147817f8051e0f7e014782988051e08860147821f8051e08e60147821a8051e088e0147806c8051e05de014783d28051e0fde014781ba8051e0cfe014783ef8051e013e0668809dc05e410d1012d807a804b6019a06b2802fc002400bf005f0096c04b402770245009dc00640ecd) (ReplayFast.packedGroup 3 0xb18175802c60fa200b182c18121a015f08bd0057c112c015f04490057c111c015f04510057c0b9c015f02b70057c116c015f074f0057c00e4015f07e90057c08ac015f08e30057c0f1c015f07cd041f402ae003600ab8226802ae001e00ab81e8802ae001200ab8013802ae089200ab8469802ae039200ab83e7802ae089600ab81e5802ae042600ab83d0802ae044200ab8032802ae03c600ab830a802ae046a00ab81f1802ae0bc600ab8314802ae049e00ab81e0802ae04c200ab81f8802ae04ce00ab80e2802ae096600ab833c802ae04a606348041c007c0107044d0041c111c0107044b0041c02a4010707210041c0e04010705090041c05a4010701530041c02ec010700b90041c02cc0107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1805d80006017200018059800060712000182798000608920001811f8000601d200018417800060cfe000183e3800060abe0001800380006000200b181ce802c60522) (ReplayFast.packedGroup 0 0x1822680006088e0001822580006015200018390800060702000182848000602a6))))
def a16 : List (Nat × Nat) := [(0,0xe203e01580a805182000f207403081680ac0410180080032011), (13,0x1c4051827c120080), (15,0xe202b41460900400104060011), (45,0x3880f907882b414609d), (47,0x3880fd07882b414609d), (65,0xe2028c1200800300104060011), (85,0x1c40be04782300f9060028c12008003080f8078020), (87,0x38811e08c03e01e20e0051827813009003c0184082011), (150,0x3f010007d03d01d00c205802680f0040011), (157,0x1e20cd05d82b414609d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8050047c0054061d008380138020e0012008380078020e0036008380038020e01d2008383df8020e0a62008382218020e087e008382398020e086a008382238020e05de008383f78020e0fbe06fa802dc000400b70009002dc006c00b702db002dc233c00b707bf002dc14c400b70443002dc10fc00b70473002dc10d400b702a9002dc113400b7000f002dc0f4400b70027002dc001c00b7001f002dc00dc00b70449002dc21a400b700a5002dc08b400b707ef002dc00cc0c9900378226800de089200378469800de039200378225800de088e00378195800de05ce003781e2800de0dca00378113800de039a00378404800de015a00378185800de036a0037817c800de06360037809c800de00e600378010800de00c20037804281942003f044d000fc234c003f0449000fc0724003f079f000fc0f44003f0447000fc0f2c003f0213000fc1e84003f0221000fc078c003f07ed000fc0f8c003f0259000fc07e4003f01f7000fc179c003f020d000fc0734003f02db000fc0aa4003f02ef000fc0c7c003f08cf000fc0e140a79000782268001e07a2000782248001e11a6000780e48001e0896000782238001e064a000781708001e078a000781138001e039a000780568001e112e000780da8001e05620007841880c520003001b0000c11340003000f0000c0f44000300090000c009c0003044b0000c111c000303b70000c0ecc000300a90000c1c84000303890000c0e04000305090000c05a4000300010003c0914000f008f0003c024c000f08fb0003c0bf4000f03150003c04ec000f005b0003c017c000f05d50003c0c4c000f031b0003c0514000f025b0003c03d4000f039f027240006089a0001822380006089600018054800060e42000181c0800060a12000180b48000602a60001805e80006016e0001805980006004e0001800d80006117a000181c48000611a60001822480006039200018007800060f3e000181e8800060012000183e78000609e6000183df800060e760001821580006047e000181f7800060772000181d98000607560001800f80006010600018055800060002000781e48001e0952000783ce8001e07b6000781308001e07c2000781ee8001e049a000782768001e000e0037801b802760a3e009d828e802760f2e009d822080276087a009d821c80276086a009d821880276103e009d8237802760ad2009d8373802761042009d804e802be00ea00af840a802be00e600af8010802be09b200af8328802be0d7e00af83a9802be013e00af808181daa013b0389004ec02a4013b0381004ec1424013b0169004ec15ac013b043d004ec10e4013b0435004ec054c013b00b9004ec2074013b0375004ec161c013b06d7004ec15d4013b06ad004ec11f4013b0813004ec0964013b025b004ec0d9c013b01dd004ec186c013b0491004ec17dc013b022d004ec0e74013b0585004ec08ac013b06b5004ec041c0ed500378003800de089a00378007800de07a2003781d9800de089200378000800de0792003781dc800de0756003781f7800de11a6003780e4800de0f3e00378254800de07b600378276800de049a003783ce800de04c200378041800de088e00378225800de015200378390800de070200378284800de02a60037805b800de004e0037800d800de117a00378004800de05d20037801b80276045e009d80108027610ca031c801bc1eec006f074f001bc0ba4006f0353001bc00c4006f0829001bc1d54006f0699032e400c600720031807f8196a000f044d0003c003c000f03d10003c0ecc000f04490003c0004000f03c90003c0ee4000f03ab0003c0fbc000f08d30003c0724000f079f0003c12a4000f03db0003c13b4000f079d0003c0984000f04470003c112c000f00a90003c1c84000f03890003c009c000f001b0003c22f4000f03810003c1424000f00b30003c02dc000f01690003c020c000f00ab0003c0024000f04510003c0d54000f02e70003c1d3c000f051d0003c12f4000f080f0003c1104000f01010003c00c4000f043d0003c171c000f04390003c08bc000f00210003c219410290001822380006089600018054800060e42000181c480006004e0001800d80006117a00018226800060702000182848000601660001805b8000602d2000180418000601560001800f8000601760001805c80006001200018469800060892000181d5800060752000181d380006074a0001805780006000e00018000800de0f2a0037811b800de006e009d815080276054a009d8411802760516009d8273802760546009d82c0802760ca6009d81ba80276013a00b182c1802c60ac60458801bc03a4006f048b001bc1f1c05a9000780138001e00120007800d8001e089a000782238001e0896000780548001e0e42000781c08001e0a12000780598001e016e000780418001e07120007845e8001e02d2000780558001e015e0007800f8001e01820007805e8001e0176000780078001e07a2000782248001e11a6000780e48001e0772000781db8001e0756000781d48001e074e000781d28001e00ea000780e08001e0996000781538001e038e000781508001e054a000784118001e0516000780398001e0d22000781338001e0dee0007820e8001e006e04588000c009c000300090000c006c0003044d0000c111c0003044b0000c02a4000307210000c0e04000305090000c02cc000300b70000c020c000303890000c22f4000301690000c02ac000300af0000c007c000301530000c02e4000308d30000c1124000301c90000c003c0003079f0000c1f3c000304f30000c08fc000303ef0000c0eac000303a70000c0e94000305d90000c04cc0003039f0000c147c0003051d0000c0004000f02a10003c0a94000f028b0003c0ad4000f02a30003c15a4000f056b0003c1b9c000f03750003c161c000f06d70003c0ab4000f05750003c11f4000f04910003c0aac000f01dd0003c0964000f024d0003c03c4000f03930003c17d4000f03db0003c170c000f01cf0003c031c055d) (ReplayFast.packedGroup 4 0x360036000d8013800360012000d8007800360002000d800380036003e000d82268003607a2000d801b800360106000d822580036071e000d822480036088e000d83df800360a62000d822180036087e000d821d80036086e000d811f8003601d2000d8047800360066000d8039800360042000d80068004605220011823a8004605ee0011800a80046085e0011821680046108a00118296800460022009380208024e00f6009380a68024e0abe066c8006c00340ffd00338074800ce088e00338015800ce073e00338013800ce11a600338176800ce001a003383d4800ce0066009384628024e0292009380af8024e040200938397819fa011f04470047c00ac011f044d0047c1124011f08d30047c0724011f044b0047c0bf4011f02eb0047c0084011f05a30047c1ea4011f05370047c098c011f04c10047c0954011f025d02f34020e05420083816b8020e05aa0083816c8020e01d20083800681ffa00b70009002dc113400b7000f002dc0f4400b7001b002dc000400b70027002dc001c00b7001f002dc00dc00b70449002dc111c00b707bf002dc14c400b70443002dc10fc00b7023f002dc11cc00b70817002dc0a5c00b70329002dc0b6c00b7032d002dc0aa400b70435002dc10f400b7039f002dc03a400b70431002dc110400b7042f002dc10b400b705e1002dc19fc00b7009f002dc016c010702ff0041c020c011f03c70047c01d4011f))
def a17 : List (Nat × Nat) := [(0,0x3880a30480200082011), (3,0x1c4078838014609e04e8180080030), (6,0xe2040015c0ac054028c13009004001f407c0380180080032011), (15,0xe203e41e20a304f02741300900308100060011), (24,0x8f01840b603e01d808003e00e), (27,0xe203e01e20bc051827813009003c0100060011), (45,0x7101f80c0051826012008001c00c0040011), (65,0x7101f00ae05602a014609e04c02000f2061018008003c011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9814c80026088e00098225800260e420009837f8002602d20009805f8002601660009805a800260702000981c4800260152000984698002609e600098224800260756000981d480026074e000981d2800260796000983d08002603220009811a80026069200098352800260e3a00098479800260a3600098115800261052000982b28002606c6000980048003e060a000f838b8003e0a4204588004c0004001300270004c1134001304490004c234c001301c90004c111c001303b50004c1d7c001306dd0004c0c5400130061017940006089a000182248000611a6000180e4800060012000180078000607a200018000800460022001b81228006e003600398019809ea00370001000dc006c00730011001cc0914007308fb001cc09e400730027001cc0a040073044d001cc003c007303d1001cc00240073044b001cc112400730447001cc0edc007303b3001cc1c8400730389001cc0e04007308bd001cc022c00730767001cc106c007303c7001cc1b2c0073078f001cc017c007305d5001cc05a40073027f001cc0a1c00730289001cc096c007300f5001cc0e7c09c900118000800460fca0011821680046085e0011821880046086a0011821c80046087a00118220800460896001182238004600360011813980046015a001180138004605020011822680046001e001181e8800460012001182248004611a6001180e4800460f7e00118008800e604f6003981e2800e60dca00398113800e6112e00398019800e609720039813b800e604de00398404800e6036a0039811e800e600560039813a800e604f20039841c800e60e1200398036800e600e2003981fc81f9a002300010008c1f940023042d0008c10bc002304310008c10d4002304390008c10f4002304410008c112c002304470008c006c002302730008c02b4002300270008c0a040023044d0008c234c002304490008c07240023000f0008c1e7c002303d10008c1efc002303ef0008c0ee4002303b30008c0eac002307210008c0e24002303810008c22f4002306ff0008c02cc002300b70008c054c002301690008c02ac002302870008c000c0023026f0008c0f24002304a90008c1e74002303db0008c09840023024d0008c13b4002302890008c147c0023051d03cb4000e0896000381c48000e0e42000382238000e015a000380158000e01d2000382108000e07f2000382838000e028207968000c006c0003044d0000c234c000304490000c07240003000f0000c1e7c000303d10000c0024000300270000c1efc000303ef0000c0eac000300010001c000c002302450008c23ec002300330008c205c002303250008c0b6c0023030f0008c004c0023043d0008c2344002300890008c0f24002304a90008c1e74002304410008c0cb4002302ff0008c078c002303db0008c09840023013b0008c0cac0023024d0008c0c840023035d0008400ce078a00338113807320027086f01874000e00020003800d8000e089a000380078000e07a2000380048000e004e000382248000e11a6000380e48000e000e000380018004e047a001380268004e05b6001381e2812e20007044d0001c234c000704490001c07240007000f0001c1e7c000703d10001c0024000703ef0001c0ee4000703b30001c0eac000700030009c0874002700210009c004c006703c90019c12a4006704ed01ed40086089a0021846980086042e002183ca800860892002180e48008607de002181da800860766002181d580086078a0021800e8008607b60021824f80086042a05e28009c111c002700090009c11340027000f0009c0f440027001b0009c0004002700270009c001c0027001f0009c00dc002703870009c234c002700030009c1e54002702370009c017c0027044b0009c1124002707bf0009c14c4002704430009c10fc002704730009c0a5c002702db0009c0aa4002702ff0009c10d4002700ad0009c233c002700e90009c1c9c0027038b0009c10c4002700410009c01ec0027014d0009c10bc0027082f0009c157c002705830009c10b41089000380138000e0012000380078000e0036000380008000e000e000382268000e11a6000382248000e0392000383cf8000e07a2000383df8000e0a62000382218000e087e000381f78000e0756000380018004e0792001382548004e0f3a001380f18004e07b6001381308004e049a001380068004e08e60013840b8004e052e001381958004e05b6001381968004e086a0013821e8004e119e001382188004e0882001382178004e0102001382168004e0022001381908004e02760013817f8004e00260021803a80086061e0021800a800860ec20021818f800860456002180698008601ca002183fe8008602120674800ac05cc0f990013840b8004e087a001382208004e097a001381f78004e0652001382278004e0656001382238004e01b2001382268004e0892001384698004e0392001382258004e0f7e001381f68004e05de001383d28004e06ea0013828f8004e0b56001383cb8004e08aa0013801c824720023044b0008c111c002300f50008c03340023006b0008c03ac0f2d000d81138225a000700270001c00240007000f0001c006c000700010001c001c0007044d0001c0f44000704470001c007c000700370001c0e1c000700090001c11340007000f0001c0f440007001b0001c0004000700270001c001c0007001f0001c00dc000704490001c234c000701c90001c112c000704470001c016c000703c50001c1b94000702270001c0734000708090001c06d4000700130001c020c000700ad0001c006c000700270001c00240007000f0001c0004000700070001c007c0007044d0001c0f44000700370001c020c0007039f0001c112c0007038f0001c111c0007023f0001c0034000702a50001c0a2c000702b50001c139c000702a70001c0a8c000700730001c0dd4000704fd0001c0184000705350001c16c4000705ab0001c0464000700850001c021c000706690001c158c000705830001c000c091d) (ReplayFast.packedGroup 3 0x1180fd800460ada0011842d80bca001f00270007c0ac4001f036b0007c1efc001f046d0007c12f4001f04410007c10f4001f04390007c10d4001f04310007c10bc001f042d0007c0a64001f04470007c112c001f07210007c1bfc001f00c10007c02cc001f00b50007c0e04001f03890007c02a4001f00010007c234c001f04490007c0ecc001f00d70007c1e54001f02370007c1ccc001f07010007c08b4001f08890007c1d64001f002d0007c1a94001f071d0007c216c001f022b0007c01a4001f02f30007c1a34001f063b0007c1074001f0073018a40026004e00098165800260f7e0009823680026097a0009822080026087a0009821c80026086a0009821880026085e00098216800260562))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x982168002605620009814c80026088e00098225800260e420009837f8002602d20009805d800260166000981c080026071200098469800260f9e00098226800260892000981658002606d60009800780026079600098109800260f42000980c88002600120011811a800460692001181df80046079e0011834e800460c260011818280046065e) (ReplayFast.packedGroup 1 0x983df80026004e0009823680026097a0009822080026087a0009821c80026086a0009821880026085e))))
def a18 : List (Nat × Nat) := [(0,0xe2028c120080), (1,0x3811abc38811e08c02000f2061020808003e019), (4,0x71014609f04e02601000710300104060020), (6,0x3880ff078830413a099), (9,0xf106002dc15c0a304c0240080031), (10,0x1e20c905c02a4146099), (16,0x38810007e83681820a3), (25,0x7f83c41820be05e02dc160040)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x459000dc018c0037001b0042c0a9c010b04cf0042c01cc010b00670042c117c010b04d102034018e0702006381518018e023a006381ba8018e00c605988041c111c0107044b0041c1c84010706ff0041c05a4010700bb0041c02d4010703890041c1134010700f90041c15cc0107056d0320401ee0012007b8005801ee001e007b8223801ee0896007b8390801ee0dfe007b8059801ee016a007b81c0801ee089a007b8224801ee11a6007b80e4801ee00da007b83c5801ee00e2007b81e3801ee0996007b826b801ee08a2007b8168801ee0e9e007b81b5801ee0746007b834b8203a00e308d30038c1e5400e302370038c054c00e300b30038c02d400e304470038c0e0400e307210038c009c00e3044d0038c112400e301c90038c112c00e303ef0038c102400e3036b0038c0e8c00e306f10038c1a5c00e302530038c03cc00e308290038c1d3c00e304510038c03a400e307870038c125c00e3039b0038c098400e3044f03bd401b6088e006d8225801b60e42006d837f801b60702006d81c4801b60002006d8036801c603e200718265824da00db04470036c112c00db07210036c1bfc00db01530036c0e2400db00010036c102400db005f0036c01dc126d005f82238017e0896005f83908017e0dfe005f80a98017e0176005f805c8017e0f76005f81a78017e05f6005f81868017e124e03548007c111c001f044b0007c1c84001f06ff0007c05a4001f00b50007c0e24001f00a90007c0004001f08d30007c1cec001f03b70007c0ecc001f000f002fc0acc00bf080d002fc0adc00bf005f0036c1e5400db07f30036c08dc00db02ad0036c03dc00db00cb0036c192c00db022d0036c1b3400db05010036c096c00db01b70036c17140545005f839d8017e08ca005f82178017e0862005f821a8017e0872005f821e8017e0882005f81f78017e056a005f82278017e101a005f81598017e0002005f82268017e0ed2005f815c8017e036e005f811180a8a001f04470007c112c001f07210007c1bfc001f01530007c02cc001f00b50007c0e04001f00010007c234c001f07bf0007c003c00bf0795002fc1fcc00bf0237002fc016c00bf0409002fc132c05a1005b82258016e0712005b82238016e06d6005b81d18016e0de2005b834b8016e0e02005b80798016e0f2e08208007c111c001f044b0007c1c84001f06ff0007c05a4001f01530007c04f4001f00b90007c02d4001f03810007c0004001f044d0007c1da4001f01b70007c05f4001f04090007c1b34001f025b0007c0044001f090501aa4002e0012000b82268002e0016000f81e7800b2001701910005c0024001704470005c112c001707210005c1bfc001701690005c02ec001700b50005c0e240017044d0005c1cec0017000b0007c0acc001f080d0007c0a94001f02b90007c15cc001f056d0007c03e40c81000b84698002e0f42000b811a8002e0322000b82248002e0796000b80048002e088e000b82258002e0e42000b837f8002e02d2000b809e8002e0166000b805a8002e0712000b80008002e001e000b801c8002e0016005b83e48016e04b2005b80fd8016e0082005b80268016e059a005b81628016e01a204948020c0afc008303010020c039c0e39001b80d881f120017044b0005c0e24001704470005c1c84001706ff0005c02d4001701690005c0024001701910005c02cc0017000f0005c00e4001708d30005c1e84001702350005c01040017001b0005c002c00b7004d002dc04ac0599000b82238002e0896000b83908002e0dfe000b805a8002e0712000b80548002e0002000b81188002e047e000b81838002e057e000b81498002e05d6000b80948002e06d6000b807c8002e00fe000b83528002e0d1e000b80058016e000a04ac8020c112c008303890020c111c008307210020c1bfc008300b50020c05a4008300090020c0644008300b30020c003c008300390020c234c008307a10020c08d40083023b0020c04f4008300010020c1134008304490020c0724008303b70020c0ed4008301810020c14a40083025d0020c081400830041002dc013400b702cd002dc0b2400b7012b002dc03140ca9004d8225801360712004d839080136088e004d81f78013606d6004d807c8013611e6004d8008801360d2e004d82c2801360256004d841480136089e004d822b81d3a0083044b0020c0e24008307210020c111c008300a90020c0eac008303a90020c0e9c008303a50020c0afc008302930020c0bac008307e30020c0dac008300f90020c1a940083042d0020c1a3c0083000b0020c001408b1003981d1800e60a1a00398166800e6025602be8016c0644005b04470016c112c005b07210016c1bfc005b01690016c02d4005b03890016c0004005b044d0016c1124005b08d30016c0724005b073b0016c1d7c005b07690016c06dc005b017d0016c1b34005b025b0016c006c005b080d0016c0ae4005b00f90016c1394005b060f0016c0dfc005b00a703204006e11a6001b83d08006e046a001b80c88006e088e001b82258006e0e42001b837f8006e02d2001b805f8006e017a001b805c8006e0166001b805a8006e0702001b81c48006e0152001b82798006e0f7e001b839d8006e07de001b81f68006e07d6001b81f48006e001e001b82868006e0e2a001b80088006e059a001b82338006e059e001b81608006e057a001b82c68006e085e001b82278006e00c2001b822a8006e0862001b80518006e0e0e001b821a8006e0872001b821e8006e0882001b825e8006e0f2e001b822f8006e028604608008c11340023044b0008c03e4002306f10008c029c0c1d000f84698003e0f42000f811a8003e0322000f82258003e088e000f83dd8003e05a6000f83a78003e06d6000f838e8003e0746000f834b8003e01c208288004c111c0013044b0004c1c84001306ff0004c0e04001303890004c009c0013044d0004c1124001308d30004c0724001303430004c0ac4001300090007c0634001f07950007c035c001f03cb0007c1fc403c5) (ReplayFast.packedGroup 3 0x8d3000dc0724003703cb000dc1fc403c5000b80048002e089a000b839d8002e0016001b800d8018e07a6006381e78018e00da006381598018e101a006381528018e010602b8800dc002c00370009000dc111c0037044b000dc1c84003706ff000dc02f4003700bb000dc02d400370389000dc02a400370001000dc234c0037073b000dc0fbc003703ed000dc0fac003703e9000dc0eac003703a9000dc0e9c003703a5000dc003c0037007b000dc0acc0037080d000dc0a9400370823000dc11940037028b000dc0ad4003702b7000dc1c5c0037042f000dc113c00370431000dc10d400370439000dc10f400370441000dc12f40037074f000dc020c003707bb000dc1e5400370237000dc1b7c0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ff003dc05a400f70153003dc0e0400f70389003dc000400f707bf003dc24dc00f7051f003dc0e7c00f70753003dc147400f700f5003dc03c400f7079704104018e089a006380c68018e11a6006382248018e0392006383cf8018e07a2006381f78018e0756006382898018e0c56006381dd8018e07be0063826b80f6a0037044d000dc11240037) (ReplayFast.packedGroup 0 0x3dc111c00f7044b003dc1c8400f7))))
def a19 : List (Nat × Nat) := [(4,0x3880f0051827c1300800300104060020), (5,0x3880f0051827c1380980400104060020), (7,0x1c407c03c01780ad05182701300800308104060020), (8,0x7102f811c04e02000fa06c030810403a019), (13,0x1c407c828c13e09d), (22,0x1c407c83c01780ad05182701300800308104060020), (28,0x5f02380fc07802b014609c04001f40c205b01e00ec040019), (32,0x4601900ac051827013006102080b0032016), (38,0x1c40be04702300fc078028c13808003e81840b4041016808003a019), (45,0x381071023811806602700c20410100074034019), (47,0x7101f80f807802b01500a304001f0082030), (49,0x3880a3050027c13a08c), (54,0x3880fc07c03c01580a304e026010006102080c0040019), (56,0x7102820fd07c03c01780a805182701300800308104040019), (61,0x1c407e03e01e00cc056028c10007d03d0184082030), (65,0x38808003e81c40c204101800b404001d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b003dc06dc00f7007b0043c1fcc010f00890043c021c011f02b30047c0adc011f02a30047c0ab4011f00cb02e24021e0892008783e78021e11a60087803d8021e0112008783ca8021e046e008780008021e0766008782268021e001e008781e88021e076e008780ba8021e0a02008780d68021e036e008780368021e0012008782238021e0896008783908021e0dfe008780a98021e016e008780598021e0712008780548021e047e008780438023e0696008f814d8023e062e008f817a8023e069a008f81718023e0fb2008f80748023e105e008f80158023e0f5e008f83dc8023e000a008f81fc8137a010f04490043c1f3c010f08d30043c01ec010f00890043c1e54010f02370043c0004010f03b30043c1134010f000f0043c0f44010f03b70043c05d4010f05010043c06b4010f01b70043c01b4010f00090043c111c010f044b0043c1c84010f06ff0043c054c010f00b70043c0e04010f03890043c02a4010f023f0043c021c011f00e90047c23d4011f04970047c1ecc011f07570047c0a44011f02ed0047c00ac011f08590047c1c8c011f07af0047c1ee4011f03f90047c009409bd008981e58022604260089810d8022607e20614803dc000400f703b3003dc113400f7000f003dc0f4400f703b7003dc05d400f70501003dc06b400f701b7003dc1b3400f7025b003dc01b400f70009003dc111c00f7044b003dc1c8400f706ff003dc05a400f70153003dc0e0400f70389003dc01ec011300850044c14340113008f0044c0224012702b70049c0a8c0127051f02494023e088e008f82258023e0e42008f837f8023e02d2008f80a98023e0172008f81c08023e0892008f81f78023e07da008f81f58023e07d2008f81a58023e05ea008f81a68023e089e008f82cb8023e0b0e008f83818023e08ae008f82318209a011304470044c112c011307210044c1bfc011301690044c0e24011307150044c054c011303810044c11240113023f0044c021c011300e90044c147c011307030044c124c011308f50044c125c011305a10044c0a440113011502484021e088e008782258021e0e420087837f8021e01820087805e8021e016e008780598021e0702008781c48021e01520087814e8021e08a2008781738021e05f20087818d8021e0e9e008780308021e0b1a008783eb8021e022e008781bd81662010b04470042c112c010b07210042c1bfc010b01530042c04f4010b00b90042c0e04010b00010042c241406a9007b8000801ee0766007b8226801ee001e007b81e8801ee076e007b80ba801ee0a02007b80d6801ee036e007b8366801ee04b6007b8036801ee0012007b8223801ee0896007b8390801ee0dfe007b80b4801ee027a007b805f801ee017a007b805c801ee016e007b8059801ee0702007b81c4801ee0152007b8469801ee04d6007b8279801ee0892007b83df801ee047e007b81f7801ee07da007b81f5801ee07d2007b8132801ee0796007b8109801ee0f42007b80f1801ee046a007b8127801ee0966007b838a801ee0a1a007b83cb801ee1052007b8220801ee0e9e007b821e801ee0872007b821a801ee102a007b840e801ee00c2007b8051801ee073a007b8227801ee08ae007b82c6801ee0e0e007b822a801ee08be007b82be801ee08c2007b80898196200db044d0036c003c00db03d10036c002400db04470036c112c00db07210036c1bfc00db01690036c02ec00db00b70036c0e2400db00010036c009c00db04490036c234c00db01c90036c09ac00db03430036c1d2400db02e10036c0ac400db002d0036c08dc00db07950036c0d2400db075f0036c15b40609002d8226800b60892002d8469800b60392002d8223800b6076e002d81da800b60e46002d8377800b6045e002d819d800b6040a05288007c1134001f000f0016c0f4c005b03cf00364003e00f6000f80168003e0012000f82238003e0896000f83908003e0dfe000f805b8003e016a000f80548003e11a6000f81d48003e001e00858036802160f2a0085811b802160d8e0085812880216072e008580428021e0542008783d78134a010b04470042c0e04010b04cb0038401b600f6006d8016801b60012006d8390801b60002006d839d801b61212006d80368203200f70009003dc111c00f7044b003dc1c8400f706ff003dc02dc00f700b5003dc02a400f70001003dc08c400f70027003dc234c00f7026b003dc08fc00f70299003dc1d2400f702e1003dc0ac400f702cb003dc090c00f70035003dc16cc00f7002b003dc1a9400f70723003dc1bbc00f70577003dc0d6c00f703610271400b60012002d8223800b60896002d8390800b60dfe002d80b4800b6027a002d8059800b6016a002d81c4800b60152002d8013800b611a6002d83e7800b6089a002d8224800b60796002d8109800b60f42002d80c8800b6044a002d81ff800b607c6002d8127800b60016002d8016801ee077e007b80e1801ee079e007b8309801ee0db2007b812c801ee04ba007b8026801ee0072007b8159801ee010602a48026c0b34009b02bf0026c04ac0cb100398225800e607120039801c801360b6e004d802680b5a005b044b0016c009c005b03890016c111c005b07210016c1bfc005b00b50016c05a4005b00090016c02a4005b02250016c234c005b07a10016c0ffc005b024f0016c002c005b03a90016c0f64005b06c70016c0e94005b03d50016c1b14005b02350016c0644005b04490016c0f2c005b044d0016c0724005b03b90016c0edc005b03b30016c00b400f703c3003dc071c00f70261003dc099c00f708d5003dc19ec00f70135003dc03e400f7012b015f4002e0f7e000b82368002e05c2000b81658002e0e22000b828d820a2001304470004c112c001307210004c1bfc001303810004c00040013044d0004c1124001308d30004c0724001303b90004c0edc001300090005c002c00f703d1003dc065c00f7018d003dc1e5400f701c7003dc099c00f7001b003dc018c00f70177003dc05d400f7007b0042c07c400bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x58047800160842000583bf8001608820005821e8001608720005821a80016103e000582b4800160256000582b9800160ada000581ba800160c8a0005823e800160e4600058377800160cce000582c5800160e36000580028024e0736009381b28024e091206808047c111c011f044b0047c1c84011f06ff0047c05a4011f00bb0047c02e4011f03890047c08fc011f02e50047c0a3c011f02d70047c15a4011f012b0047c0dd4011f07150047c162c011f071b02484021e0a1a008781fc8021e025602d6803dc01b400f7044d003dc003c00f703d1003dc112c00f70389003dc111c00f700a9003dc000400f708d3003dc1f3c00f70449003dc0edc00f703b3003dc05d400f706cd003dc140400f7) (ReplayFast.packedGroup 2 0x12707bf0049c0b540127081d0049c1084012704350049c1dfc012704390049c110408790005812780016088e00058225800160e420005837f8001602d20005805d8001601720005805b800160166000581c0800160712000580008001604620005827980016089a000583df80016047e))))
def a20 : List (Nat × Nat) := [(2,0x1c406b82b014609e04001f40e206102d010406002e0148080032016), (4,0x1c4078028c13e0980400104060020), (5,0x17c08e038014609e04e02000fa06002b00f0076020), (7,0x1c4078028c1380980400104060020), (22,0x71023c0e0057828c0c0041010007c034019), (28,0x1c40be04702300fc07802b014609e04e02000fa061020808003a019), (38,0x5c01e00ac051827010007d03701a006001c), (54,0x1c4078028c1300800300104060020), (61,0x1c407802b41460980400104060020), (66,0x3880fc07c03c015a0a304001f0082030), (67,0xbe04781f80ac051827810007d03881840b603e01e00ec040016), (68,0xff07e83e41b00b7), (71,0x3880ac051827810007d03881840b405602080c005201e), (73,0x4601ae0a805182780c205a01b80a0040019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780828011e0c260047813081392001f00270007c111c001f044b0007c02a4001f07210007c1bfc001f00050007c234c001f04490007c084c001f07510007c0f24001f04a90007c078c001f02250007c1f3c001f00890007c0024001f01690007c02e4001f00b50007c0e04001f03890007c0004001f02310007c1134001f01c90007c1cec001f042b0007c0fbc001f03ed0007c0fac001f03e90007c11bc001f02bb0007c0b94001f02e30007c10c4001f00f90007c113c001f00830007c10d4001f05590007c062c001f02d70007c10e4001f04550007c0f3c001f07690007c215c001f043d0007c1d7c001f071b0007c1104001f02d90007c1184001f04bd0007c0184001f0707022f40026000a0009822380026089600098390800260dfe000980b48002602a60009805b80026016a000981c08002601520009800080026004e000984698002604d600098224800260f7e000981d480026068600098236800260012000f81a38003e001e004783a48011e05c2004780158011e05e6004782298011e0f66004781a48011e0f2a004784648011e046e004783638011e05960047820b8011e04a2004784148011e06e6004781c881ba2005701b104744003e03da000f83a88003e04c601fe8004c0014001304a90004c1124001303c90004c111c0013044b0004c1c84001306ff0004c02dc001300a90004c009c0013044d0004c234c001301c90004c09ac001303b70004c0ed4001302130004c1e84001301e30004c1d44001302350004c0b2c001307490004c0b84001300350004c194c001304190004c08bc0013033b0004c08140a510005822380016089600058390800160dfe0005800080016004e0005846980016089a000583df800160a620005822180016087e0005821d80016086e0005839d80016000a0009811e800260efa000980048003e009e000f802e8003e0542000f84068003e08ca000f80318003e031a000f82178003e045a000f80bb8003e02ea000f83ca8003e08ee000f81568003e09f602b88004c009c001300050004c0024001f077d0007c111c001f044b0007c1c84001f06ff0007c0e04001f03890007c234c001f044d0007c0d0c001f02b10007c0b2c001f00470007c0b84001f00d70007c06340f29000983be800260e76000980048003e009e000f802e8003e0542000f800d820320013077d0004c0ac4001302cb0004c011c0013001b017040016088e00058225800160e420005837f80016027a0005805e80016017600058054800160002000584698001608920005839d8001607de000581f68001607d6000581f4800160012000580368001600f6000580028003e001e002b83ca800ae046e002b8015802760566009d81528027608ca009d815a80276056e009d821780276089e009d821880276086a009d821c80276087a009d822080276097a009d802f802760546009d81e3802760f92009d84748027604b2009d80d880276054e009d838980276099e009d822f8027609a2009d8230802760cb2009d80928115200bf0447002fc112c00bf0721002fc1bfc00bf0153002fc02ec00bf00b9002fc0e0400bf0389002fc112400bf03ed002fc0fac00bf03e9002fc165c00bf0375002fc1c6c00bf045f002fc162c00bf04550230400ae016e002b8059800ae088e002b81c0800ae0896002b8054800ae013a002b80158017e0f5e005f802f8023a013b0153004ec02cc013b02e7004ec132c0139005f80a98017e016e005f80598017e088e005f81c08017e0896005f80548017e00be009f82658027e08a2009f81738027e0e9e009f82108027e0056009f81fc820a200bf0447002fc0e0400bf044b002fc02a400bf07bf002fc017c013f009d004fc1084013f03f9004fc1e5c013f0829004fc1104013f074f004fc10f4013f0451004fc10e4013f00e9004fc10d4013f07b3040e402760892009d82238027605ce009d83ab8027601d206bc802fc112400bf0447002fc028400bf002b002fc0b9c00bf0757002fc03a40c09000f80028003e00f6000f80368003e088e000f82258003e0e42000f837f8003e02d2000f80a98003e0702000f81c48003e0002000f811f8003e001e005f849b8017e0a3e005f81cf8017e0a3a005f802f802760566009d8152802760516009d815a802760df2009d82d7802760ad2009d8095802760e2a0490802fc01ec00bf044b002fc0e2400bf0447002fc1c8400bf06ff002fc001400bf0001002fc24dc00bf039f002fc01b400bf0153002fc0e0400bf051f002fc002400bf00b7002fc02cc00bf00a9002fc13cc00bf044d002fc112400bf00e9002fc132c00bf055f002fc1dac00bf047d002fc028400bf008f002fc124c00bf057301754003e000a000f803d8003e00da000f82238003e0896000f83908003e0dfe000f81c08003e03e2005e8002c01ec000b006d0002c1134000b000f0002c0f44000b00090002c111c000b044b0002c1c84000b06ff0002c05a4000b00b70002c02cc000b00a90002c009c000b08d30002c1f3c000b04490002c0f2c000b07a10002c078c000b00890002c08d4000b024f0002c12cc000b0005004ec0f940541000581278001611a6000583d080016046a00058224800160f9e000580448001607960005822380016089600058390800160dfe000580b480016027a0005805b800160166000581c480016015200058000800160f7e0005804780016010e00058002802760f92009d80fd8027604b2009d804e8027e0842009f83bf8027e0882009f821e8027e1026009f821c8027e01a2009f821a8027e092a081e804ec0b5c013b02dd004ec03440929008f82258023e088e008f81f78023e0696008f81718023e089e008f82108023e07f2008f822b8023e0e9e08288002c093c000b04470002c112c000b07210002c1bfc000b01690002c02ec000b00b70002c02cc000b03890002c02a4000b07bf0002c021c000b00930002c023c000b0005004ec1084013b06fd004ec1dfc013b081f004ec1104013b0435004ec10f40871) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3890027c1134009f023f0027c03e4009f05150027c020c009f05590027c1ba4009f05850027c062c009f02930027c1c6c009f037f0027c1244009f012702724011e001e004780138011e088e004782258011e0152004783908011e0dfe004780028011e11a6004782248011e0426004783a88011e0792004782548011e03c6004781128011e0f420047811a8011e0f9e004780448011e0012004780b48011e027a0047805b8011e0712004780008011e089a004780e48011e07de004781dc8011e076e004781d58011e079e004783b48011e10f6004780be8011e1162004781ed8011e0d9a0047810c8011e04b6004780e38011e0db20047811b8011e04ba004782068011e0cb20047832a8011e04b2) (ReplayFast.packedGroup 2 0x13e088e004f82258013e0e42004f837f8013e02d2004f805d8013e0172004f805a8013e0712004f811f8013e096e004f802780176059e005d814680176057e005d82b4801760256005d81ba801760e2a005d82c5801760e3604908027c111c009f044b0027c1c84009f06ff0027c05a4009f00b90027c02d4009f))))
def a21 : List (Nat × Nat) := [(2,0x7101e00a304c0200082030), (4,0xe203c01460800300104060020), (7,0x1c407c83c014608002080c004001e), (21,0x3e01e00b705782a4146091), (35,0x3880f907802b41460800388104060020), (39,0xe203f01580a8051827010007d03881840b405602080c004001f), (47,0x1d58dda1c405182000f207102080c005a029), (71,0x1c408f04601e00a304f01c00c205601f0080032016)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x580028002607920009825480026004a000980048003e1166000f811e8003e07a2000f80f18003e1192000f81d68003e0f3a000f84668003e0aae000f83168003e0bda000f81ee8003e037e000f826e8003e0c6a000f80c28003e0306000f80e28003e0f56000f83048003e0bc6000f80ea818c2001300010004c0014001300250004c1124001303c90004c111c0013044b0004c1c84001306ff0004c054c001301110004c02dc001300b50004c0e04001300a90004c1134001308d30004c0724001307bf0004c1cec001303a90004c0024001f000f001ac011c006b00350027c0f4c009f07950027c085c009f08c90027c08dc009f06c70027c1b24009f07af0027c0944009f04690027c0e5c009f004f002ec017c00bb0467002ec0afc00bb042f002ec10c400bb0435002ec10e400bb043d002ec110400bb04bd002ec1e5c00bb005d0030c0e8400c300df0030c05c40f59005f82258017e0002005f82238017e0152005f83908017e0dfe005f805a8017e0222005f80048017e008e005f801a8017e089a005f81e98017e000a005f84648017e11a6005f83ca8017e046e005f805b8017e0f5e005f81d48017e004a005f83638017e04a2005f82348017e001e005f81cb8017e009e005f81348017e0892005f81e48017e02a6005f809e8017e0182005f805e8017e0176005f81c08017e0712005f81358017e0f7e005f811f8017e07de005f81f68017e07d6005f81f48017e0a2a005f83bc8017e0f2e005f82208017e087a005f821c8017e086a005f840f8017e00ba005f83e48017e0056005f812c8017e102a005f83708017e00e6005f83898017e099e005f82278017e083a005f822f8017e09b6005f82688017e07320658802ec111c00bb044b002ec1c8400bb06ff002ec054c00bb00b5002ec0e0400bb03ef002ec12dc00bb08f5002ec113c00bd004f83df8013e0e76004f83f98013e009e005d823380176058e005d8217801760196005d821880176086a005d821c80176087a005d8220801760f2e005d806f8017601de06728027c0e24009f07bf0027c0edc009f03b30027c1454009f07970027c2084009f00f70027c032c009f064b0027c08b4009f05010027c1b34009f01b70027c096c009f05c5025b400d6008e00358007800d6001200358000800d6000a00358012800d6088e00358225800d60e420035837f800d602d20035805b800d6016a003581c4800d6015200358013800d60c5a0035802e800d6009e00358166800d6069e0035801a801860a360468802ec12a400bb0449002ec0f2400bb044d002ec234c00bb01c9002ec1f3c00bb044b002ec111c00bb03ef002ec0eac00bb03d1002ec1e7c00bb019f002ec0eb400bb079d002ec0f6c00bb0557002ec0f7400bb0235002ec06fc00bb0635002ec08dc00bb01c5002ec103400bb025502f14013e001e004f80048013e0002004f80028013e004a004f82238013e0896004f83908013e0dfe004f80b48013e02a6004f81c08013e0712004f811f8013e009e005d84848017605a6005d816780176051a005d815f8017605a2005d82b4801760ad6005d8095801760a3e005d81cf801760e2a005d8286801760b5e04908027c003c009f00090027c0004009f00050027c0094009f04470027c112c009f07210027c1bfc009f01530027c0e04009f044d0027c1124009f08d30027c0724009f03cf0027c1da4009f00850027c1d7c009f01b70027c05f4009f06cd0027c096c009f09070027c0af4009f02d10027c147c0925004780078011e0012004780008011e000a004780128011e088e004782258011e0e420047837f8011e02d2004780a98011e02220047805e8011e01760047805a8011e0702004781c48011e0152004784698011e0892004783df8011e0a62004782218011e087e0047821d8011e086e004782198011e0e76004782158011e07de004781f68011e07d6004781f48011e0756004781d48011e074e004781d28011e08de004782388011e05ca004781478011e05c6004781738011e0862004782168011e089e0047821a8011e08720047821e8011e08820047825e8011e008e004f83ca8013e1192004f811b8013e0d8e004f815d8013e04a2004f80278017605be005d83f98017605ae005d838b801760dbe005d802f8017608b2005d816a801760056005d816c8017600e6005d82678017600ce005d822f8017609a204068027c03dc009f00cb0027c107c009f069503cb4011e0e76004782158011e0002004780128011e08de004782188011e086a0047821c8011e087a004782208011e097a004781f78011e05ca004782278011e05ce004782548011e0896004782238011e0f7e004781748011e0a3e004781cf8011e0e620047828e8011e0b5e004783328011e0f3207968012c12a4004b04490012c0f24004b08d30012c1f3c004b019b0012c061c004b07650012c0ebc0aad000f80048003e000a000f82548003e0892000f81e48003e088e000f82258003e0e42000f837f8003e016e000f80548003e11a6000f81098003e0f42000f80f18003e0ea2000f811a8003e001e002581fc80096004a004781668011e006a04688012c112c004b04470012c1c84004b06ff0012c02dc004b00a90012c234c004b07a10012c08d4004b00090012c003c004b03f90012c009c004b00050012c1124004b02130012c1d44004b03c90012c12a4004b01e30012c0894004b07cf0012c0224004b013d0012c02d4004b00010012c1134004b01c90012c0edc004b00470012c0174004b07af0012c194c004b04190012c013c004b08c70012c1f24004b05250012c0964004b00250030c0afc00c304bf0030c034409290025822580096088e00258390800960dfe0025805b800960152002581fc8009602d20025805a8009607120025811f8009601f20025803f80096010600258374800960b0a002582bb8009605fa0025801281a7a00bb0447002ec112c00bb0721002ec1bfc00bb0169002ec02ec00bb0389002ec113400bb0035002ec15b4057d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a10004c08840013002f0004c1854001306110004c0efc001301f90004c07dc001300650004c151c001303ff0004c0fec001305e70004c08040013020d0004c082c001306250004c1804001305f10004c05ec0c4d000583908001600020005801380016089a000582248001611a6000580e4800160f9e0005822580016088e000581f68001607d6) (ReplayFast.packedGroup 0 0x4c084c0013))))
def a22 : List (Nat × Nat) := [(2,0x3880f00518200082030), (4,0xe203fc1f20f107003601800be05c02dc15c0a3048822810c084), (18,0x1c4051827c132091)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1186 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 59, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1186 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<123) : outRef i%2≠0 → outRef i/2<1186 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<123 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<123 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<123 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<123 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<123 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<123 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<123 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<123 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<123 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<123 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<123 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<123 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<123 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<123 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<123 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<123 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<123 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<123 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 34, newAt (1152+i.val)<123 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1186) : newAt i<123 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7661 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 59, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7661 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<123) : outRef i%2=0 → outRef i/2<7661 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H2_R2.H1 := by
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
