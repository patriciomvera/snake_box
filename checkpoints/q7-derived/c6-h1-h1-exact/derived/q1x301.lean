import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4c8bc204c4bc112c87ae1224488246449c126c4a2128479b121049771b866071b4817204c22b204481071b065b04b865d04a465a196412812bc1ad06c033e047832f0ca4328045011308482110a8829a0a8c29c0a6c0a6081420406e81b207201bb06d01b3027409c026c1090420107 else 0x4e40d146140ce45f917c7419cfe73cdce87349cb672a1c9171d0a592a54a9a3a3cf9d2890a2d38f8f5428c4e4040a800138f4f5332cc7f92088cda18d46752f4466c13344c132244c01314d8031fc4bc13204bd35c84c37395ccf71c43450d21c70334423d33342393325c6f2f2cbc4) else (if page < 3 then 0x366d26f36653f2326cc993268c9f4819d1371e12eb4cf0a3a291d2bb4cad3514ae492f24d926824c131724d49344d3d2661f107c947f07cb47f84de13604d7136c4da13744dc13591f5136525f4979c770c803250c903574abd1834609180090dd1007681d945f41d845e9179075d174 else (if page < 4 then 0x6109890622d888621d81f60518135af96bf59c54fd53ed5c653c54ef4ea91334ead13e4ebd43575add687579d177435cfb73c1c7c4dc109e759dd5d7459c7b51e903941090444d593f77598f6a3dbdd5b74fdd3a7451d0a73e1ced7359c9571e4e49394d2c539552c739592c87164d93 else 0x6c8db1f6d0956d6ce5b3846611965465b216c819094499118444d1614561165456915f647115b458191d459192163c5a2a63b98f268ad8f468b9a71402104a411d04b6028f313dd8f793dcd82a6711a0466e99b968a19be66f59ff6899676679961b678561955a585d62d184763918aa))) else (if page < 8 then (if page < 6 then 0x9241e10355b0f6c49bd26f59c1469dda7d6971a5d696dc1d68ddb9e6e81a116e25b8c70499d06d8d8fd63f98c463198c5632db8461d187a6d718776d658796d6dbc36d59b806e51b546d4db7a6de5b925a952a34a7529b4b452de4b616ce6cf96806cb167f6c9d61f6d9db6657555d4 else (if page < 7 then 0x14c851f1484466118c45a114844710f443410a840d0fec3ec0f6c3b50e7c38a0dc912d6c6d17151f14775169455513143c50414044fe13eb4f793ce4ec53774d953574d1d3334c812f849c120b46d90a641e4eb1396cd9c3290bd62e4cb562ae8a4924e08281f4c67b18684e10d782c7 else 0x22d088121f887021b0867216c85921508f323c084b23a08e223648cf23188ba228488421cc85d20f07751ce86f81ba46e21b646c81ddc7741b107651d747501d1873d1c6870a1bec6ec1ae46dc1ac06b31a5069916f059515b055116f45bb16cc5ae1694597161056e15845531504543)) else (if page < 9 then 0x3ba4ed13864e162c00e0d3818dfb377cdd636f4d603574af23550d4e3508d3734b8d223424ced3198c642b90c5e3164c503114c3d30d4c193024bfa2f989f727a89b825f498125ec96b25c0969257095f256494f25349fa27d894827b49e727709cf27109bb267c991260096f25788b6 else (if page < 10 then 0x8bc202046c11604180ad02a009e1515db376b1da8385ce0a374cd5e347ccea3194c5c30c8bf72f8cbdc51fd44a5120b515095422506139b4e5138b4e152944a4528a4a1127a4961255491d23f47a11e62ca91df47691d347291c23ffcffb3fb8fe43f64fd03f18f263c88f133c24ef4 else 0x2d113f62d0d3dc2d093ca4f193c2209467a19e132946c06184c6118a185d315462531316d45a94d545a84cc05a74c6d3164c4808724a8d8941c4928362102240807b71ef4c91323cf4e2e486112e38faa2e34b8c3af8ebc2e2c0c62e1cb852b9cad92b600ba184060b1824523144050f)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x6cc5b306edd76e6f85bca6f15bbe6ed94e26309a0b62f9a076aa9a9869bd7e860119866b7151665fd514544d979655194e65099415fdd5065fcd7f157e955f55214ed53a5799585d56454493194f30ec151154415100cdd4fd53f12f54bd44f6cbd34f58b9146393c846353c54f0cb4a else (if page < 13 then 0x7675d9c766dd9a7665d98765dd960be4f59562584047b1a7940984ad1f6153a5dc47f56e4552568e49096625b5253554bb189ca835d94ba4420908739d595d65a8f3c603980763a94b86c151f46efdc0570a993f6595964706d9637035962701189d6271bdc6db9bda60bdbc76d11b32 else 0x198013142850814084fb13e802a00a4028008801a006001700805f13d00e2135acc6f404c9392b58ad52830a0b4e9d2fd4c953264a988fb1dfd3ba4f413d54efd3be4d3130e496c02d14394324fbd3f001291ed50f943f44b10c44a89aa84059a6c3d0d49276c5da37689da1767dd9e)) else (if page < 15 then 0x48082d10681c2e5920176282828c13c8e5135b9c2c35f93113b113d339b505d4ee4abc19000de2c10a2f0c6908a35d4301569d63d672c2540c544b853d02d376951173354abb64cc2d40380d2513887df54a993d6925805543cc964f04a786a3d8a936315e513d00152b48ad12b40aca else (if page < 16 then 0x3df910965481465d817e24e8939d100139f4e782ed5db0e5f536ca550ffd5a2245420e69986db0c088f659094d40b347b21fd869a0c3926c6ec909b4ee1da75ffd4e623f478124ec69d67006445a754c2524501b00cc4721df9a010140a4270b490a58fd98a0a1501a0b6c03239b0161 else 0x568d5866455a476921a8d52d15885a6159565ad4b35bc1b7767e164b592997153054c367f9591593142f41f819629d536f05602e651ac0594d281803d7cb574091dad123c15a6c6115538dcb59409c22238911d438d4b9900e505e0884d8308d5029011cd7b2db4ba802cc4a032b101e))) else (if page < 20 then (if page < 18 then 0x52508342102e74b84e7b39dce780c1c313056427b09481681714166097c265053d64f6a100ed5671a8656297ec58e580d6e8c16d5b7d63c687da2454914e85bad597566597559496546c699d95ba91a103dc1ed5679a906a31a8e4d61838064d8a46dd56955a6da460a2991a644d5a0 else (if page < 19 then 0x40b98566731884661da14548d565303185356681715a641e53bfc28962f1a695381aa757805d5122c175052ca580a00e6329744742944a0e5d887ac174c4ca1274a7e0498b6b643419e036cde245a019b4da1089419105f0c340432a092e02a10a802d74b6a0a0818f062c2860a50148 else 0x29018625230a154bed2ff4bc195065c0e9365a09372479daa659ca76290594661280ca00f426b387c6b737b48fe38e82410b55a252d5576431d01560b70f301dec1244b4cc7a2940d86602505b61bc77d0654b9b09b8c69397019002d0b5a02c425103f807120101001278a7c28b8d8f)) else (if page < 21 then 0x40ec142653d2342a85086611137b2aa433b4544030395cc3400bc21d08701cc3294c8339f13cf4bf13004c092fa6ecd3a84f008fc1e00d6c47b925d35b4c714aa13104d350153d08e2347bc0084c8d2fe1a70be92fa937c48cce5a05752ef654c18111c10195b919482e9448c512d969 else (if page < 22 then 0x97429606a8708016d64306984770b6043f11283324b249df26c509106b149f4b303fe39a0e673ce04d44b281b1309c15e40b40582a9c169058c4cf46f82d9053995760c996639d82fd28f816440e861d2aa08b91e6462c28f4e9d09304b418bc1c0453d0360bccaa03a702812aacaa3 else 0x76d071d657029e12a51534ef4a6112a04ab297109539a82bc0664e6939b9943012c4ac39982a950284a712f96e9014590641f12b629e9960690cc6d282194c639804f62e4fa2522d63b610c6b61d2103321b84aa06ac0e8)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x26c44c60016810f1c203438643002f007601bc01f80cb00f2016c0568007001602c40028001001a02fc015804b00ca030c00e803d0012022c01880b50176023406d8926012e23b806680b3002a225043f0035014e17e02de05ae0b5815e028e0045009e000c02c805707380cc80e901d00144027802a80b7 else (if page < 2 then 0x4ad8959000d80f300ea029403f80d10042005c04c806b454c8a5813080a94248848909000e7018e01a507c0043006e819802f803940607d10f9c00113bb87720041807d01220354c6d0093012a03d405780d729e8027c04780d300da018c0298027004a01ec007802901de518000f80dd2820018403393be else 0x4d6910d21800c80cf65b4cae006c80890082ca68051b298652403240398651641cc83002880716398c5c18b2315e62b4c3a985f30ae6144c2180608033018a004d6e90081590cb1d9594008501360284011a93e522c02ad40a00874ef4011c02e8077013a012405e81034b309658082a592))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1e405c0128033022007b02b40a800d804f01d006a01040270138042019408900c8009002000101340a9002c0bc00a0086022800c01a00b300d402400dc064019c014027002100e003d00a4048013004b0244077011402501f40b901d80170268060012402b00bc02300c002d002802c else 0x2f40bd02f40bd02f405601f00bd011c0bd02f40bd01b00bd02f40bd02f404400740b5015005a014007802e001900d00ae01ac09b009809d00a8085007c0bd0000020006002e01540310238070004c07a02c40920148087024c075006c057016005b014401e00880b402300940174098) else (if page < 3 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd00f00bd02f40bd02f408102100bd else (if page < 4 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f407102f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd))) else (if page < 8 then (if page < 6 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else (if page < 7 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd)) else (if page < 9 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else (if page < 10 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else (if page < 13 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40ac02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd)) else (if page < 15 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else (if page < 16 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd))) else (if page < 20 then (if page < 18 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else (if page < 19 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd)) else (if page < 21 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else (if page < 22 then 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd else 0x2f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd02f40bd)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x37014809c00f9c05e029013de029013801f701780a404f84082021008e1020808403384042019008c101080640238408202100ee101080740230404201d008e1010807c0230404201f008c1010807c0330807c0320118403e01d008c7c223f807c0360178e8446d80ec03e01bb603b00e806fb00e806c0176c03e01d00df601f00e806e32111e404201900bd701b805c00f5c06e01900bee01900b801eb807c032017dc03e01900bfc032017003c101880840234402200d004d1008803c0133c05e01f007cf017803c00f3c05e011007cf00f804401f7807c02200fbc02200f003fc02200f003de011007802fe011007802f1016804401b0807402200d9a02d00880366807402200db403a011006da01100680166804401a00bb402200d005e20290088026100c804401324052019004c9014804401324032011004d2019008802648044012005a4022009002e4022009002c9008802400f48044012007c8044012007,0xb160ae90abb0a8e0a610a330a0509d709a9097b094d091f08f108c308950868083b082507f807e207b407860759072b06fe06e806bb068d065f0632060405d705ab057d054f052104f304c504970469043c040f03e303b6038a035d0330030202d402a7027a024c021f01f201c501970169013b010e00e000b300870059002c0000) else (0x9e049023801f1409a045002e2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c00418204101c80870408203f010e0810407e031c102080fc073fc07e02f00fff01f80ec03ffc07e03b017ff01f80ec06ffc08203f00fff02080fc05ffc08203f01dc101f80ec03f0407e03b017c101f80ec06f3a05d01e807c03c01d80c80553a05d01e807c03c01d80c80357607b01d806eec0f603b015cd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805f88104062011e2031014804788104062029820310148047880c405a011e204101880b7880c405a029c405a029008f101880bc023880bc052011e203101780b7101780b40232f096cbc2532f088ef017809c01fbc05e02b007cb4223f80ec05e02bd602f015802f580ec05a02bbc05a02b005f602f01680ae52111ce037017809f380dc052027,0xb100ae20ab30a840a550a2609f709e109cb09b5099f09890973095d0947093108cd089e086f0840081107e307b507870759072b06fd06cf06a10673064505e1057d054e051f04bb048c045d042e040003d203a403760348031a02ec02bf029102640236020901f301dd01c70199016b0155012800fa00cc009f0072005c002e0000)) else (if page < 3 then (0xfa07103680b7e81c40da04de206d03580b7e81c40da06be206902480a748194092029d206702480a7881a40ce029e20690338126c2141b084470817c0ba051c205f02e8167f817c09e01ffe06102f807ff81840be04ffe06102f815ff81840be05bc205f02d813fe817409a01dfa06102e8077e81840ba04dc205d02a8077e81840ba055fa05d02d8077081740b601dfa06102e816f081740b604dc20590248067081640aa019c205902a8127081640ae019c205902b8127881840a2011e2051024804708144092011e205102680470814409a011e205102780470814409e011a204f02480470814409e049a204f02680478814409e04dc205102781369e111a701b80bc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ecf027812c01f9e06f028813f6814409a045ba0510268116e81340960459e04d025802e92141d20490228026c812408a009d205902481168812408a009d20510248116c81440920459204702280274812408e045,0xbc40b960b680b3a0b0c0ade0ab00a820a540a260a1009fa09cc099e09700942091408e608b8088a085c082e080007d207a407760748071a06ec06be069006620634060605d805aa057c054e052004f204c404960468043a040c03de03c803640300029c026d023e021001e201b4018601700142011400e600b8008a005c002e0000) else (if page < 4 then (0x50827c13a099db05d827c137b60bb04e826f6c13e09d04ddd827c13a09bd705b827c12fae09f04c825edc13e09904bdf82bc13e08fcf057827c11f9a0ad04e82373415a08d042e6827411a085c90548264113920a9044821724132089042c081f40e20618103f81840830207f0388186040fe07d020c081fc0fa0618103f81f40e37f0bedfc2e37f0b0dfc2837f09ddfc25f7f096dfc223fc0ee06f02fff03d817c07f7d0b8df42c37d0a0df42230207f03e81eff81ec0b603bfe07b03580eff81f40f603bfe07d03d816ff81f40f606bbc85c7f81dc0ae037fe07703380dee2161b8853ee214db88506e213bb884bee212db884a6e2119b88447f81bc09e02ffe06f03380bff81bc0ce04ffe06f03580bff81bc0d604ffe07103780bff81c40de04fb68437e81b409a02d,0x957092808f908ca089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c054d05370521050b04f504df04c904b3049d046f0441042b041503ff03e903ba038c035e0330030202d402be02900262024c02360220020a01f401de01c801b2019c01860158012a00fc00ce00a000720044002e0000) else (0x7483441920c5e9064831c18bce0d7067831f3c1920c7043f3833c1920c7d7067832418faa0cd0628117541920c5022e6832418a085e5066832418baa0cd0648316000c105f02f01700b00504001820be05e02e016004080030417c0bc05c02800810006082f01700b00500102020c10588107041620a1020c041820bd020e082f4142041c105e82c4083820bd05882870417e0a1020e082fc162041c105f82c4143820bf05e81070417e0bd050df82ec16e09fbf05d82dc15f820bf057827f0417e0b704fe082fc16e0afc105f82ec13f820bf05d82bf0417e0bb05bfd02f01760b20550268075f60bb04d80eeec15609b01dde82ec15603bf605f02e016e0b2053025af81700b7059029812c036f705b825c06fee0b705380dedc14e09701bfb82fc16e097f106082c4153e20c105882b7c41620ad054e082c415a0a9f106082c415fe20b105782a7041620af054e082c415e0adc105f82c415f620ad0528237ac1760af055dd82bc15608beb05d82b4157760ad055822edc15e0a7043f08304142099e1060828413b820a104e8267841820a104fe0828413e09d,0xcd70ca80c790c4a0c1b0bec0bbd0b8e0b5f0b300b010ad20a7b0a2409cd09760946091708e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062605f705a105720543051404be04680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x22c0171200985002c041f20e1060c041f20f1060fc83d41d20d98083e41ea0d98083e41ea0e9f907b835c16ff20f707382de020f107682c6020f107782c7c41de0ed058c041e20ef076f883bc19e0aff1077839c19fe20ef075833fc41da0cd056f883b41ca0cdf107683ac19b0107c83c41d3f20e906482a7e41e20e9064ef835c19e09fdf06d833c13fba0d50668277841ba0cd04eee836c19a09de106e836c13bc20dd06d8337e41b20c904cfc83841b2099f90708364193f20d906a8267e41b20d5064fc83641ae099f906c835c193f20e106c835fc41c20d1064f883841a20cdf1070834419fe20d10678327841a20cf064f8834419e0cde1068833c19bc20df068833fb81bc0d0067832818c08eee06f034019e0ca063013bb81bc0d0067832811c04eee06f034019e0c6047013bbc19e08f027f7837c19e04fef067831c09f9e0cb063823f7c19e0cb063ee833418a08ded06e833418ba20cd06282377419a0cb062e7833419608beb0678334197b60cf066832f641920c5044e8832418a089,0xc160c010bec0bd70ba70b770b480b180ae80ab90a8a0a5a0a2a09fb09cb099c096d093e090f08e008b108810852082307f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903ea0394033e02e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 7 then (0x518270038013fc04c01f0030013a304c0060027fc0a304801f8021f80a304801f0021460900398043c01460900380043801460900300043381460900270043301460900260043201460900240042e814609001d0042b81460900170042b01460900160042a014609001400428c13c09000f00428c13809000e00428c13009000c00428c12001300867831418204f02281078a0c4e28113ec0f7f2079f703bfa81d7cc0e7e2071ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3ae057d502ae881473409b92049c7023df80fef407b62031af017d680b6a40534e027a5012d1808e840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d,0x82707f807bc078d0751071506e606aa066e063205f605ba057e0542050604ca048e0452041603e7039e03880372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x6402700e604800e7e02b813807c0170072b81380730170073f015809c03e00b00395809c03980b0039900ac04e012005801cfc05402700f802800e5402700e602800e6402a01380480140073f814609c03f0073f014609c03e0073f013807c01180728c13807300e78028c13807000e70028c13806000e67028c13804e00e66028c13804c00e64028c13804800e5d028c13803a00e57028c13802e00e56028c13802c00e54028c13802800e51827813801e00e7e03cc13007c00c7e032013007c0240063f015c09803e00b8031f80ac04c01f0058018c8056026009002c00c7e02a013007c0140062b015009801600a0031fc0a304c01f8031f80a304c01f0031f809803e008c031e00a304c01c0031c00a304c01800319c0a304c0138031980a304c0130031900a304c0120031740a304c00e80316c0a304c00d80315c0a304c00b8031580a304c00b003158098016008c031500a304c00a0031f809e04c01f003c018a304f026003c0189c04c01cc038018a304e0260038018fc07981f0027f80c803e0120027f80ae03e00b8027f80a803e00a0027fc0a303f004ff014607c009f8028c0e0013e005181800279c0a3027004f20146048009dd028c074013ae05180b8027580a3016004ea0146028009fe02780f801e009d1827803c013,0xef30eb70e6e0e320de90dad0d640d1b0cdf0c960c5a0c1e0be20bb30b770b3b0aff0ac30a870a4b0a0f09d30997095b091f08d6088d084407fb07b20769072d06f106b50679063d060105c50589054d051104d50499045d042103d8039c0360032402f502b9027d0241021201e301b401850156012700f800c9009a006b002f0000))) else (if page < 9 then (0x6402d814604801b5d02d814603a01b7f02b814607e0177e02b814607c0177e02b80f802e011d7028c0e602ef0057028c0e002ee0057028c0c002ecc057028c09802ec8057028c09002eba057028c07402efe056028c0fc02cfc056028c0f802cfc05601f0058023ac05181cc059e00ac05181c0059c00ac05181800599c0ac0518138059980ac0518130059900ac0518120059740ac05180e80595c0ac05180b8059fc0a805181f8051f80a805181f0051f80a803e00a0047500a303980a3c01500a303800a3801500a303000a3381500a302700a3301500a302600a3201500a302400a2e81500a301d00a2d81500a301b00a2b81500a301700a2b01500a301600a3f01e609e03e007bf013c07c039807bf019009e03e012003df80ae04f01f005c01ef3057027805c01eae04f01cc05c01efc05602780f802c00f7982b013c02c00f5602780e602c00f7e02a013c07c014007bcc15009e014007aa013c073014007ab815009e01700a003d580a804f00b005001efe05182780fc01efc05182780f801efc04f01f004601ea304f01cc03de00a304f01c003dc00a304f018003d9c0a304f013803d980a304f013003d900a304f012003d740a304f00e803d6c0a304f00d803d5c0a304f00b803d580a304f00b003d500a304f00a003df80c804e01f009001c,0xf270eeb0eaf0e730e370dfb0dcc0d900d540d180cdc0ca00c640c280bec0bbd0b810b450b090acd0a910a550a1909dd09a10965093608fa08be08820846080a07ce07920756071a06de06a20659061005d40598054f051304d7048e0452041603cd03840348030c02d002a10265022901ed01b10175013900fd00c1008500490000) else (if page < 10 then (0x15806c017e00d005ce00f003dc01e007f004801e2803400b50068016a009002c6013ed4757e2c703dd86d9fc07982b80f802efc05701f00e602efc06402b80f80480177e03cc15807c0167e032015807c02400b3f015c0ac03e00b8059f80f305401f0051f80a803e01cc051f80c805401f0090028fc05702a00f802e0147e02b015007c01600a3201580a802400b0051fc0fc05181f80f9fc0a303f01cff014607c039fe03cc0f8023fe078028c0fc070fc078028c0f8070f005181cc0e1fc0e005181f80c1f80e005181f00c1c00a30398183c01c00a30380183f819c0a303f013bf019c0a303e013b381460730277803381460700277003381460600277f033014607e0267e033014607c0267803301460700267003301460600267f032014607e0247e032014607c0247e03200f8048011e4028c0e6048f0064028c0e0048e0064028c0c0048ce064028c09c048cc064028c098048fe05d028c0fc03afc05d028c0f803af005d028c0e003ae005d028c0c003ace05d028c09c03acc05d028c09803ac805d028c09003afe05b028c0fc036fc05b028c0f8036f005b028c0e0036e005b028c0c0036cc05b028c098036,0xd850d650d470d270d080cea0cc90caa0c8b0c780c600c480c300bf40bb80b6f0b330aea0aa10a650a2909e00997094e090508c9089a086b083c080007c407950759071d06ee06b20676063a060b05cf05930557051b04df04a30467042b03ef03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x6b011f3035e7011f3033e5011f3032eb032e7032dd02d806fb815c02f640ae017ee05902bd902b811ee815402bd40ba055ba055022d902a8057a81640ab640aa045ba05902af3009db009f302dd7009f302bd5009f302adb02ad702ad100c8054026012008a004fa03d00efd01e80b7e810407b0407a01d8203d016fd01e80ee080f4077c80a40330407201982039014f2037014c101c80dfa8096500afa025ea039e404b980979019f6037019e50168096d0128017280a404b680a404b5808e7011ca023aa015002d500e8056a806402bd00c80576013b804ea013,0x6db06c706b3069f068b06770663064f063b061a05f905d805b70596057505540533051204f104d004af049b04870473045f044b04370423040f03fb03a4038303620341032002ff02de02bd029d027c025b023b021a020601f301e001cc01b901a60193017301520132011100f100de00cb00b80097007600550036002400120000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x3741aa0c5d906a8317741b20d5f206d03581a8092f306df9835f6c1afe60d5d706af203501980c806282130417a09dc105e82b6f417609dbd05d82b70417a0bbf906082e7e41720b7f405e02e01640a404a7a8257d414bea0bde505282179415a0a5ad0528216a414a085ad0548296cc147560a3a7051d2828f5413a0959d04a8217541320959d04c8256ac11a08bc704b821f1c11208795044821634112085a3049d1822e8c10f46085ea06502afd03a8197980cfd81cfb81cfa81cf781ac057ec0de06bde06d035f7033809f7819c04fdc0de067d2067013ef034819f6819404bb40ca045ea06d032e90328117a81a40cbb40d2065e6023,0x7c207a0077e075c0720070b06f606e106cc06b7066e064c062a060805e605c405a2058005370522050d04f804d604b404920470044e04390424040f03fa03d803b6039403720350032e030c02ea02c802b3029e0289027402530232021e020a01f601e201c101a0017f015e013d011c00fb00da00b9009800770056003500140000) else (if page < 13 then (0x65c31ae362fde342fcdfa2e9df82e8dd02d4da82c0da62bfdb82b813c05e02080dc06002f010007c01d7e04001fc0fa06e02f00ec06f7009f04e826412c088dc0608274134099f30640123e41e60e806c02defc08003f81f40dc05e01f00ee80080038810407c03c01c00800237c08e01fc0fa06101d808003a01ae606b032018e086f907903841b40d90494e80f403e01e00ec05401afe07803bc1d40e606767027812008f045021a000f107603a01a00affe07d03b018408203b00f8077d41d00b0054829b8a0cd064e782bc1440920478212ec14409f04d82181091e02f00f804001f00d005ac008003081780b805001079037c1a80cf04f824a5c06e01f00c005e02a0135f80fe07a03b01b80bc03ebf02000fe07a03b017807d7004001c40d806802800c3841a80d10678314147d00e2e0a3df06b82e016e0a301b6b028c13c09804bef02f814009f04d025b841be0d4051827e8812408a0430213841bc0dc06c0340183c50268127e41ea0d5f907a8397dc1e7e40ea0730390145e60a3eb051f983af9c147e60e7e5051f983977c1b609bdd06d826fec1ba0dbdd06d832f7c1ba0dbf706b825fdc1be0d7d906b831fd41aa0c5,0xdaf0d970d7f0d670d4f0d370d1f0d070cef0c650c010bb80b7c0b5a0b1e0aba0a4909d8099c095308fc08b3086a082007be0782075f071606cd0676061f05d6057f052804d1047a0431040c03c30387033e030202c6027d025a02380216020101c501b0019b01860171015c01470132011000ee00cc00aa00880066004400220000) else (0x4a01c80b405602a00700300150090013901680ac05401100480140060025bc0e405a02b01500256903901680ac05400951c0e405a02b01500251b03901680ac05400945c0e405a02b01500257701100480140060025bc04401200500180096d011004801400600252c04401200500180091b011004801400600243c04401200500180090d011004801400600251404401200500180094103a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403aba45a7051027804401eba45a9051008ae8169c144022ba45a904f007ae8169c13c01ee046ed07001836d1abc1ac0d402b01536d1ac41ac056db06c306b015b581a1c19c04eb5057f04e0072d415fc130018e5c70307303900cc064e8071507503980d4066e58717073019b961c0c1c8064e2c6ed0720193811b641b405adb06af06a0153581a1c19804cb00092045021810801200500180095f8aaa0920097563a083c00e1d58e5a0ea03572f07501aaaa022810800a00268832e8320091da8e820f203975707901cb8a0ce02071409c040e2830009dc405d710075c405b71006ddac1f807ceac72fd60689d5c687d1065fd0c65dcbc637,0xdbb0d3e0ccf0c850c3b0bf10ba70b5d0b130ac90a7f0a3509eb09a10957090d08b608840852082007ee07bc0770073e070c06da06a80676062a05f805c605940562053004e4049804660434040203d0039e036c02f902c702950263023e01ff01cd019b017601530130010d00f700e100cb00b50090007800600048003000180000))) else (if page < 15 then (0x76b07983c417006102c81278012008003081780a004f02480c0040019008803b601900c105402741320900420023ab1c0c1e7780b005682a814808ca082a013006802c00e006002901000640117401e609e00f50415807d03081340820300168032fc0fe04001fc0fa07203701900bc05401f00dc044012e060f303f81bc0c802ff006782000fe07d038813c07603001780b7811abc1e77004001c40dc04f02680c005bc08d5e0f302a710067ec0ee074039c19e0c905b82a40cd7004001c40dc06802680c2f808003e81d00d805c01e75638181a80cc064fc07203781a80cc06402700b804536037819c07c03801b80c802dc80b4056011006402a012005001a5c06e01f00c005e023bf02000fe07d037017807601fae04001fc0e206702f014007c030017803afc08003f81cc0dc03eb882000fa07a03880ec05e02d9702b80dc03701800bc05201f0076482a414409204502270413a09a04c8233d01d80e506483101535c06e01f00f007603001780b404800e0065702000fa071037014007c03b01800bc05a00ea804001c40dc04901800a404c011cd064829013208c042d702400dc05001f00ec06002f016808003a0110076ec357f8830417c0bc05c02800810007f03881b80d605e02800f806002bf007203501a40cc06402400a0045e40f1072033c19a0bc05d82b41520a288024009e04901800a40400110077203501980520250110048014006b601c00da06a03201300599e0ba0570278138072038818009e04c02280ec06002f016808003e01d00a004a3c09e03f813c07c02f010007c0359a0ad051024811a086f207883bc1c80cf0517c83c41dc0ec06802c36017009f04e826412db80cd05e0274134085b803c01000710370140092041014f5638183cc0c96007002000fe06102c013c092020f907983c41b00b8fc07003741b40d404e5c01e008003e81c40d005002080b76817409e04d822b901a80cc06402d01580a80220097203501980c8022009002800c004b781c80d4066032008ada07203501980c8022b481c80d4066032008a8e07203501980c8022,0x17db178216de166e164916001575154314d2142013d4134a132512c1128f1279120911b2115b111c10ad10490fda0f900f2c0ea20e580df40d830d3a0cfe0cb50c2b0b940b240adb0a370a1f09c9094c08dd086007ef07800729062a05b90570052704de0495044c03db03a9033802fc02b3024202060197012800de0094004a0000) else (if page < 16 then (0x38a0b701be082f81700b004f82740819e0c105b82c015e0a3e28440120061016808002200e0060023c81be0d405c028013609904a024b601700a004c82581290007c83841bc0cd06283041320608003e41e40e106a034019a0c104f82480c16c09001b00438a0f207883841b80d806a03401400920304001f20f207083781a00cd05002480c11e04f015c09e03e010007c03200ef2070837c1a80cf0497f030010007f03b01b80bc04101f00f0070030f206a033c17c0a2050027c13a0920425000fe06102080f00700300178082d815e09002000d8021f20e8070833c1920c60445801c007d03881840b00500100076b812006e02800f806002f016808002200e005f10167f20f5054829814009904400a00318004101f00f007003001780a804c0200077903901ac0d406403141780a004f827412809200e7a837014009d04667828813e0920478212a012006802800e006002901200800320110074a01c00c805402400d006001c00c005202400cce817407a01f00ec05401ae2833019009c04c00700312e01f00dc06002f01500a401dc50328137811abc1b40d606a71008203fe806ed03501980c9c08d63c80cc064031412be20e406a034419e0c50425a604e0072d3026003174014409e011007ad4027013001c00c7883b416e0af054f102fc13607f02000fe07a033810402ddc0be05782a814c08ecc04e024011a08a0425a707e03cc0f97c07e02000fa074030816c07803baa800a00300123006102480e0032014008dd00798260031e20ec074034019e0af056cb815c072037019007c03701800bc05a0220090038009abc1e607f02f815003fac41e71c030815407601f00eee02f014009d04d02333c17c0b005782a814de00ac04001c40dc06c02800f006002d0120032f80fc04001f40d806102d80f00772e05701b808203e01780a802200eaa808400500180097004001fc0e206c02781340613c05e02c013c07c01f00c8058022008,0x164e162b15d5158c150e149e145513e41359132a129f122111b0116710d010530fe20f990f430ed20e3b0e250db50d2b0c870c4b0c020b6b0ad30a7c0a2509c1099e095f093c08fd08e508a90853082e080907ca078b074f06d10688063f060d059c056a051304e1048b03d9038d0375032b02e2029902020191012000e1007d0000) else (0x7403601a00c906302236017009904b02501110007083781b00d00504001e20ec07403401610007883b81d00d00584001f20f4074036017190098048022410c084d805c02801320940446f02f814009f04b023ae01600a90530290111d00b805802a414c0a4a804c024011208604278034419c0cc0640243f01e00ed0750390199f80ed07503901980acec05e02c015a0a40467602f015a0aa0520233b01780b005682a81495809c0480234114084cc056024011a08a0427e03c01da0ea07202b36018209d04c8223b01820ad0548233c41d80e8073833c19a0b00385f81fc08003f81f40d605e02780fbc015008003e81c40dc06801c00c005a02900471010007f03d01b80bc0410106b106a81fc0c205f8802400a002d010004401c0088f02780bc03b010007c02c00ee283541820bc05181e2aa007c02200f0026db06a816a3006102b80dc0400190045f810007f03d01840ae03e01bf03079008efc08003f81d80c205b01f00efa01c0e5811c01e00c005a02a01000740340118802400e2061018008002200e0047403601a00c9063031388093020df81fc08003f81e80ce03e01b80bf00150080034010407c03c01c00c00520260125f81fc08003f81d80da06b01f00ee5c0ae01f00ec06002f0130044017fc0b704001fc0d604101f00ec06e030017da00f007003481980c8048bf02000fe07d03380f8076037017df02500a804001f40f406501e00e00600290134a00e406a03200dc06002d01480480140080025f010007d03981700792c01e00ec06002d01200440177c04001f40e806b01e00ec05b3a09601e807c03c01d80c005a024005df81fc08003f81f40ec06e01f00ef901a80c8037014809c02400a00271028208003e8194078030016cb00fa06b01e00ec06002d01271026c05902b810404d2805400e0060029013004400b6004001fc0c2058024808003e011e806ed0a082dc10007f03200f807603701800bc0557c07e02000fe07d03a01b007803b,0x168f164615fd15b31569151f14d5148c144313fa13b11368131f12d6128d124411fb11b21169112010d7108e105210160fb30f420eab0e470e080da40d400cf60cb70c920c3b0bd70bb20b4e0b360ab80a4709fe09db096a08d3086207f107670710069f0607056f052504c1045d03df036e02ff029b023701ed0189011800710000)))) else (if page < 20 then (if page < 18 then (0x88014006001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00eb802000e206e03601a00a17004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a00309700f806002f015009801d2e03700f806002f015003a20050018008002200e0044700b803c010007403400c88014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c80580280088e00f004001d00d00500191c02e00f004001d00a003220050018008002200c0047883341820ad0550233e41ec0e506c03241711602b00780300170037883241700ad0548222000f907b03d01920b8b705002741320960447a03701b00d506202537017809d04d0250119ec0de06c035c18c0968003841bc0dc06c034230058010006402c008e006002841380980486e02f014009d04a0233f81de0ea073033815dfc0f007783a81cc0aeae04f024011e08a04362029012808c0440217c01620ae05602a0121d00b80548298148088e805c02c01520a40447a03b01d00e50620293b01a00cd0650310119d80dc068033418808cec06e034019a0ca0627d03b81d80eb06502ab001620ae05602a012146033015809c048023d180cc056027011c00d4a035013809804b0057403401920c60620222000f907b03d01b00b8f907b03d01d00d805c4001f20f607403601717c04001f40f406c02e7003641ac0d406402625006801800a404c008fc06e83681a80cc04e7e03801ba0da06a03337817c09f04d025811d7c0b005782a814c08ef107703b01d00d00584b00d803001680a80190007083781b80d80504001c20dc06c0340141d00d80680324188088,0x1358130112aa125311fc11a5114e10f710a010490ff20f9b0f440eed0e960e3f0de80d910d3a0ce30c9a0c510c070bbe0b740b2b0ae20a990a500a0609bc0973092a08e10898084f080607bd0774072b06e206990650060705be0575052b04e10497044e040403bb0371032702de0294024b020201b90170012700dd009300490000) else (if page < 19 then (0xbf01fc0fa07602f010407700070834018a0a304f8266000f907a03601920a9fa070836c19e0cd04d7403041700ad054829a000f107703a01a00adc806282a01200890437402e01600a9052021efd169c16c0a801b00a36017a0b7050027c133ce0c905b82a41480888c016008201d00c8023781820b704f826411d1a02d007803801b0055d80f0077033015806d2c01d80bc05a02900678833415a0a904eff03dc1cc0d605b7202b01500a50427f03f01f60ea05d5d027813809b0454001fc0b804101c00dc06002000e8068029800a802080f80780300148098048019008ca02300b705401a006e0300148080032008c0028010407c03c01c00c00400110060022000fe07a037017808203e01e00e0060020ac040010407603801800bc05a0240100033f010007d03a01c40dc06102680f00618008003081780b805002080f80600208002080f80780380168074034014008dd02000f404101e00ec06e0300150082800800388104078037016808003f0007903841a80cf0668304132092b002000c205e02781240400198c01a409204501c0080032014a001fc0c204101e00dc06001196010405a02a01200740236004001840b805702800825c04101b80bc054011003cb00e206c01d80bc05a0248003b41c20d806683141414803401600a004902200221c04e017007801e00a0035b80e006f035019809c02ea401a00b005002481180894802c01400920460220022fc08003f81e80ec06e02f5f810007f03d01a40ce03ebe02000fa07a03a01b00797c04001f40f407402e00f25c06e01f00c005e02600743009802c00e0034014004b002000c205e02c01400416004001840bc05c02c0142c008003081780b805801058010006102e01600a00209401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d01200329806c02e014009a04a0064400a00200088038018008,0x16a4164d15f615ac1563151a14d01487143e13f213a91360131612cd1283123911ef11b31177113b10ff10c310390faf0f240e9a0e100d860d090c8c0c0f0b920b210ab00a4c09e80984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x6af06a028c0fe05f02a007fe41b40d90518267a083f014607ce205f823c08003f815c04001fe046af02d01580a9c08d5e0d702d0153f81900a304801f80c2051fc07802ec1600ad051fe03c01d40e405e02c015a0aa0527802b01460900380104063d00dda0a3fc066028c0c205d00ed182781200610108077ab9bb2bf028f811abc2c00d404001f40c205e02a014009204501070235783500fe05f02a007fb01820bc05682a4147e80c10518274133c5057028c05c005b00092045021810801b009003c0120048e00f004001d00d0064019c506a82b814602eba00ae04c00b8044018d600ce057013805d3c07f03e813c07602f016808003e01dbf02000fe07602f013c06e02f9d02e80fe06b01f00f0076032005c4012004f0248104052020008803a000f1076034019e0b0057d7e049008e000f207083781a80d0064828013a09296013407802f01680a8053c40a004f01f00bc054020008803801100071034013c09203e01780a802200ebe05c02dc14609601b7c83c81c80c506082e014009f04e826412c09200c4a00d006701800a40220078003841b80d8067828009f2805401a006e02f01680a68007d038810407c0290105f010007d03d019407802de2830416e0b2057829812d7c04001f40d806102a80f2000e106f03401920c104ce4831418209d04c82580312801b80c005e02d01480225006803280e00600290134700b803c00f807403200cf906482a414c0a404400a2800c004001040760370184a006e03001680a404c0089600f006002d015004400b2802480e006002901300923803c0100074034011002c40092030010004401c00c97811804c016007002000f6f04a015003801800a80128207a02f01700b604a00d50408c02600b0038010007b001fc0fa06102780740236003f81c40c20580278082fc07f03e81c409e03b00fdf010007d03a018409a02d,0x157b152214e614b41450141113d2137c133312c3126d124811ff11b6119e118610df1086103d10010fc40f440eed0eb00e640e250da80d440cd30c620c0b0be60b680b110a950a1809cf092b08d4087d082607cf0778072106ca0673061d05c6056f051804c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 21 then (0xbe02000fe07d0360170077e00c004001d00d005002200e0060023f81e00c105f02bc15a0a3d5c0e106881380994609e0480184082021bf02000fe07302f00fb6016e09f04e82678014607f03881bc0c8060a304f0270120041010f102fc11e04001fc0b603e010007c01ffc0fc078028c102041fc05181f001400600274038a828c0e206f017dd107c828c11004801451827003800a00300123803c01d808003a014008802e3803c0100074034014008802ff81900a304801f8032009fe04001fc0fa07603881b807c03b01800b4055580a304800c405e029d5c170067032015c08003881a0061ab838a065dd805a02b015358835c0b4054d620d403f81840be054d620d402d01580a9bb01b40d606a71407001838a03900c960413801cb0209800c5d305600b32f8320091ab819804cbf00ac0165f805400a357033809db081a8054db60da02d65c05d00eb1a02d806d8d015c02ed0c0c8024490240114086042004802000a00300137603681ac05a02b6b106b03500ac054afe09c04c00700317441580a801600a2fd02b015002c01471607203800c8060d600ce0660138099d58e2e0a303f81bc05f6002200a302800c005e02d0100048022008c805182400e2061028ff03c017c0b0057828f811abc23006102d00dc04001900458005182400217c04001fc0fa06102a80f0077f20b805802a41460980487f03c01820be05b82bc1520a3e205f825c0fe04001fc0ce03e01800bc04dc409404600b00410148064023abc146073e060a3,0x115c1105108a10340ff50fac0f620f260ed00e870e090dc00d770d2b0cdf0c960c320bce0b780ae10a980a250a0009ce099c0950091108df08ba08950870084b0826080107dc07b70792076d0748072306fe06d906b4068f061205d305940555051604d704980459040d0380033702ee027b024901e5018f012c00a1003d00180000) else (if page < 22 then (0x44014609e028013c0600200088032200a304f014009e030010004401e00df106603241580a3026012002200d004ff02f81700a304f81f806c018ae051813c02200f0027882b414609d04658009702b814606e02080f806002f009004401c00d004c700fa04d01e008003a014008c401e20cc05182700a0048018008002200ea304801c40a204f0085182400ca010ae051827809e011007d7028c0e206f027d182780ca01ea304f013009001efe051827809804802080fe8c138098026804401a009e820fe05181fba0028c0e206f027dc014609004001f40e206e02800c0021d58e2e17005182000fa0710370140092030e8017007f028c10007d038814009e0490185f02e016e0a304f826406d6007f032014609c03e818409e048008f1507f028c0e206f027c401f20af051826012005002780c00400190088026a014604c02400a2c0044014605002780c00400120088022fc08003f81f40dc05e02080eec0028c09e012008803c0094609c04c0240082021d5e118051816807002000c80500111005182700a004f01800800380110047802b81460410188047f014607c0260122820b8054828c1000710370140060020008803a2004f018008002200c0047b02f81700b7051fa02f01700a304e0263880a3b802040fa07103701a00a00308f01840b603e01d808003e00ee046af07001840be05400fc4015c0ac05182780a00300100078022008be02000fa0710358170077c08d5e118030816806e02000e806402dc00a304c0240082021f9054828c13809902400723006102a80dc04001f00cc780c205b01f00ec04001f00b70235783800be05a02a007eb81500a304801040631006402a0146030010006402200e00657f04e0260082021008c601f80c8051827013007c01c008002df80a805182600f8011004ff03f01c00a30408107811abc2f80fc04001fc0fa07403081580771e03f818407c02000f806801d4609c0480184082021ac054028c120041018c401f80e006602b814609e04801f006002000670028c13c0900208087f01c00a304801f0082021,0x17bb174a16cc164f15ec15a3156714b3144f13c4137b134c130312c71298125c120611b0117e113f10c110340fa70f510ed30e870de20da60d260cc20c690c200bad0b2f0ae60aaa0a1209bb097f0936092008bc085807ff0774071d069d065405fe05a7054304ea04a1042303d70359030302ba022d01c901800137009f00560000) else (0x3f817c0b805181f808203f01d80635019e0c105d028c11c07f02080fc031fc0fc06082f81760a3be05801fc0ec070030414608003e81b00a004d01f808002200d8803f81d80c105181c40de0500268104060020008f7030415e0a304701075783f81460710378193f81e00e006703301500a304001f40a004e0268104060020fe07e03e41e00e006603241820a805181f40a004c02080c0040011fe07e03e41e00e106602a014609002080c0040011a003f81f80f006082a014607002080f0060020fe07e03c01820a3038010407f7007f028c10007d038814009e04d0185f010007d03a013408a03c006ca02000f906c02e00ea03801800a40117007f03c01980a805182000fa05002781300617007f03c019c0cc05182000fa05002700c2000f907803301900b8054028e200ee060828c0a004f018008002200c0024401b00ce06603041500a30280130060020008ff03f01f20f0066028c12007c02080c2fc03b01820a3026804401bd00e2a0a303f81c40dff80a304001f00e204f02680c0052020008f400b8028c1000710370134060029008fe0300146090eac7172c004b814607f02780f806002f014804801c004f9078838419e0cd0518283ab1c5cd5e17e07f028c10007f03e815009e03ee046af03f817c0a804fb002000fe07d030814009e04d0104001f80f107703a01a00cc051fc83c41dc0e10680324161980c8054028c051980c8051827803df20f105802a4147e20cf05802bc14609fdd811e05181780a803e010007c03a0120070012000fc07c83841a00cf066032414609df1051826011004101cfe03301900a303e6d833414009f04e8250119f20da06a028c13e09d04cde01fc0fc06f034019a0a304e82601200800248104042018be03f81f80ba051826010007d03a01340317c07e02000fe07d03a0134077f80f105182300f802c00e4401e20cd05182781200500278104060020008f883341580a3024004401a009b000a300d804801a006,0x168216121595154c148013db13921346128811b0110c107410110f930f2f0eb10e190d8e0d2a0c9f0c070b8a0b310ae50a5b09db09ac08f808a2080807bc074b06e706910655061905dd059404fa047c043303f703a1034b028c0201019d014700af004c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1458 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7604 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank) i else 0x4000000000000000410000080000000040000000000000028800000001000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7605 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7605 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7605 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7605 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7605 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7605 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7605 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7605 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7605 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7605 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7605 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7605 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7605 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7605 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7605 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7605 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7605 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7605 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7605 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7605 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7605 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7605 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 50, refAt (1408+i.val)<7605 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1458) : refAt i<7605 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7605, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1458) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7605, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1458
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27f008bc045c04c303630130c299404c302a50130c0b5404c302830130c0dc404c3086b0130c252404c302610140c0d3412f50117808b826ba04ff053f013fc2cc404ff0313013fc06b404ff0371013fc2a8c04ff0a89013fc252404ff034d04ed406b6156201ad81ab806b606aa01ad8138806b605f201ad815f8194202530ab10094c0d54025303570094c03ec0253012900d6c2d2c035b01d105954045e15d60117830a8045e141e011783398045e0cea0117833b8045e0cf60117833f8045e0d06011783438045e0e6e0117835a8045e02fa0117830f8045e06ea0117834e8045e1562011781aa8045e0c3a0117830c8045e033e011780dd8045e15b2011783af8045e022e01ad80b8806b6112e01ad835c806b6035a06a6812ec0de404bb0b31012ec0c9404bb00cb012ec2d7c06d101c1812e82a9a026f01c1009bc019c026f006b009bc01c4026f0313009bc2cc4026f0ab1009bc0d5c026f0355009bc09c4026f027f009bc04dc050302f90140c0afc050306510140c18240503012b03b8409fe1562027f81ab809fe06aa027f8138809fe1662027f80e0809fe01ba027f8033809fe00d6027f8038809fe00ee027f8189809fe1676027f829f809fe14d6027f813f80a0615460281854180a0609760281826080a060952028181f180a06161e028180be80a060f82028184ed80a0603f20281853880a06069a0281833480a0611e20281819b80a06037e075c813fc2ac404ff0357013fc0d5404ff0271013fc178404ff02f9013fc0afc04ff0609013fc194404ff0771013fc1fdc04ff027f0140c0ef4050303e50140c1054050308550140c0a0412f9027f8558809fe06ae027f81aa809fe04e2027f815f809fe0ca2027f830a809fe0f82027f8523809fe02fa027f8398809fe159e027f80e8809fe037e027e83fbc2ac40fef035703fbc0f0c0fef041d03fbc0fb40fef097d03fbc0a0410a9027f815f809fe1562027f81ab809fe06aa027f8138809fe0c3e027f82e5809fe0b92027f82d8809fe04fe07f782eb81fde0bb607f781a681fde0eba07f7848f81fde161207f7819b81fde10ce07f781a981fde110a07f7811d81fde0c5e07f783fb80e9210cf034d0433c2ac410cf03570433c219c10f70b0b043dc0a0410f7097d0205409fe057e027f844e809fe10ea027f81a7809fe04fe087b847e821ee0672087a8433c176c10cf034d0433c21c416150771855881dc606ae077181dc81dc60822077181f081dc612fa07718140821520e630b4b05a1419461562065181ab819460c3e065182d8819460c72065183f3821ea0c130ab10304c0d5c0c1303b70304c0f7c0c13040f0304c21540c13028104be40706167601c1853580706166201c180e081826054a0609812e81826026e0730812ec0a9404bb05e1012ec0d4404bb0ab1012ec0d5c04bb0619012ec185404bb05ab012ec17b404bb05ef012ec210c04bb05fd012ec180404bb05e3012ec093c04bb0259012ec17a404bb025b012ec17ac04bb025d0304c22740c130a0b0304c284c0c13034f0304c25740c1306090328c25b40ca306290328c2c7c0ca304a70328c122c0ca3049d0328c194407b90731818d81cc60a7e0731830e81cc60c2a0731843281cc614d6073182f081cc606a20731855881cc606ae073182e381cc60b8a0731819481cc6133a0731816a81cc605fa073180f281cc60506073184bb81cc610d60731812981cc604c20731810d81cc616be073184bd81cc61132073181a681cc6069e0731830481cc60e62077185a681dc60976077181de81dc608c20771829981dc60046077183b8803820e630ab10398c1f040e63053f0398c0c540e63017d0398c219c0e6301930398c06e40e6308f10398c18ec0e63091f0398c163c0e6305a30398c166c0e61086780be8219e0a7e086785588219e06aa086785ad8219e11b6086784788219e037e0b488304c12ac0c1304af0304c116c0c13046f0304c12340c1300870304c061c0c1300cd052d40a9606a202a5855880a9606ae02a5830a80a960b5602a5817c80a960c1202a582f680a96108602a582fe80a960bfe02a5812d80a96110a02a5844180a96054a08668304c0be40c13031b0304c17840c130ab10304c0d5c0c1303550304c187c0c1305c70304c17140c1305b10304c09c40c1302bf0304c26740c1302d50304c0a040c13086b0304c22640c13025f0304c21ec0c1308830304c18140c13060902fc40706167601c185988070616a201c18553807060382013785a9804de026e0b55809a812ea16a704ab05a9c04f409510aa782f082a9e06a20aa7855882a9e06ae0aa7830a82a9e0b560aa782f682a9e16820aa7812e8210a03830a6b00e0c178403830ab100e0c0d5c0383035500e0c0c540383027100e0c2d4c038307c100e0c2d8c0383017d00e0c0704154f00e30553c064c154f01b90553c2d2c154f08f10553c18ec154f058f0553c2d5c154f06870553c1a0c154f067f0553c19ec154f0a390553c26bc154f03250553c2d7c154f0a310553c032c154f00c70553c1334154f04c10553c1d64154f015505534070616c601c180be807060a7e01c1830e807060c2a01c184328070614d601c185ad8070611e201c180cf80706034a01c180df8070616aa01c1822980706089201c180aa807060c8a01c184a480706112e01c1829280706038200e085aac29ac16ab0b6305aac05f416ab061d05aac185416ab086505aac2d6c16ab08f105aac06fc16ab01a505aac067c16ab0ab105aac0d5416ab035705aac03f416ab061905aac2d8416ab09af05aac195c16ab0b5505aec2d74167d0b63855882d8e06aa0b6381ab82d8e01f60b63829f82d8e14d60b63830f82d8e09860b63826382d8e169e0b63825d82d8e0d3a0b6380b682d8e02aa0b63832282d8e126a0b63835482d8e02ba0b6384f58294a16c3017d05b0c2d6c16c308f105b0c067c16c301a505b0c06fc16c309af05b0c0c9416c30b5d05b0c236c16c308e705b0c003416c3030305b0c2d7c16c30b6105b1c2d8c092d) (ReplayFast.packedGroup 3 0x11785348045e139206ba8057c2cc4015f05e10057c2ac4015f061d0057c1854015f05c70057c1714015f08650057c045c015f03210057c02cc015f03730057c0db4015f00af009bc18a4026f0363009bc0dac026f02d50435402ce064200b3855e802ce016601378056804de1426013784f6804de08960137812782772022f0a6b008bc2cc4022f05e1008bc2ac4022f0357008bc187c022f0615008bc171c022f05c5008bc2cec022f053f008bc0704022f0329008bc04dc022f0a0f008bc0dd4022f0373008bc2bac022f0379008bc0db4022f0673008bc1a74022f0675008bc19dc022f067b008bc19fc022f0683008bc1a1c022f0737008bc2d5c022f06b5008bc0974022f0129008bc0dbc022f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x117807b8045e01f20117809d8045e02ee011780088045e0a620117839b8045e148e011783438045e166e011783418045e0e320117839e8045e0cfe011780cb8045e033a0117833d8045e1212011782938045e0a420117828a8045e1476011782f48045e13de011781298045e0432011785af8045e08f20117824a8045e019a0117803d8045e00fa) (ReplayFast.packedGroup 1 0x45e14d6011785588045e06ae011781aa8045e0c3a0117830c8045e0c2a011782e48045e0b8a011784fd8045e098a011782678045e1576011782288045e13d6))))
def a0 : List (Nat × Nat) := [(87,0x7f03f01f20f0066028c120041), (89,0xfe07803b01820a30480104062011), (139,0x3f81f80f006082a014607c0260104060011), (148,0x75638b9abc1fc0a304001fc0fa071027813407c030), (214,0x3e41c20cf06483041460a0), (302,0x3f81f80a3048010407e010), (808,0x4001c20d806a033c1460a0)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf81f18037e0bd600df842a8037e0b7a00df815c81f4201b30b31006cc031401b300df006cc019c01b3006b006cc01c401b30077006cc0c4c01b300af006cc0cac01b30117006cc2ac401b3064d006cc0d5c01b305ad006cc25cc01b30a6b006cc0d5401b30a01006cc1ee401b30689006cc1a1401b30681006cc19f401b3061d006cc185401b305c9006cc171401b302f9006cc032401b300f7006cc03d401b30177006cc004401b300d9009bc0744026f0197009bc06ac026f0909009bc1454026f013700e0c0984038301c10140c09fc050306770140c1b6c0503067b0140c17a4050309ef0140c19fc050302530140c1a0c05030b5f0140c1a1c050306d70140c2ca4158d027f817c809fe1562027f81ab809fe06aa027f8139809fe13c6027f8338809fe0cea027f8366809fe0d7e027f831781fca04c30ab10130c0d5c04c303550130c09cc04c30b310130c187c04c305b10130c24fc04c306390130c1f9c04c30b0d056140706077201c181f0807060582085480cac2ac4032b035700cac0d54032b027300cac0cac032b061f00cac16c4032b0a7900cac28dc032b07e703f5404de1562013781ab804de06aa01378139804de06560137830f804de0b62013780c2804de16ae0137851b804de14f2013783f381faa01b30137006cc06140e3100c981da8032607ba00c9816082152018b0b310062c02bc018b032b0062c045c018b0ab10062c0d5c018b03550062c09cc018b064d0062c29ac018b05e10062c2804018b061f0062c1854018b00d90062c04f4018b00c50064c28e4019304530064c1134019304490064c2b2c0193067b0064c1a74019300f70064c03d40193067f0064c1a0c019306870064c1cdc01930b570064c1ad401930ad70064c0694019309e10064c05740193015f04fb40316027a00c5853580316038200c581928031616be00c5813080316094e00c5826080316092e00c580bb80316002200c5806480316018e00c5806280656083a0195823d8065609120195857c8065614f6019584dc80656028e019582348065606120195846280656032a070e8130c0c9404c305310130c2ac404c303570130c0d5404c30a010130c1ee404c306890130c1a1404c300cd0130c032c04c3046b0130c28c404c3048b0130c1b5c04c30a7b0130c1a0c04c300f70130c05dc04c300110130c19ec04c30a3b0130c1a1c04c30b570426404f60276013d809e81272038309af00e0c067c038300eb00e0c2ac40383035500e0c0c540383061500e0c067403830a4700e0c070404c30add0130c133404c304a70130c05dc04c300110130c1c6404c308930130c18ec04c30a670130c165404c301790130c2b540eb101c185588070606aa01c184d780706033e01c180ce80706039a01c18071807060c3e01c1830e807060c3201c1830a8070603820261838c809860e9a026184788098611e602618515809860d3a026180bc8098602e202618343809860d4e0261839b809860d7206b480e0c0d1c0383018700e0c2d5c0383068700e0c1a0c03830a2b00e0c19fc0383001100e0c28b4038308eb00e0c0c0c16b1019d82c5806760b0e063a806cc2cc401b300af006cc0cac01b30117006cc2ac401b30357006cc0d5401b30273006cc193401b30a6b006cc278c01b30671006cc187c01b305b1006cc0cec01b302f9006cc0364033b0add00cec0e5c033b045300cec129c033b09eb00cec14c4033b013b00cec05dc033b001100cec1cdc033b068700cec1a0c033b067f00cec19ec033b067700cec19d4033b067300cec0674038309af00e0c0c9403830b5f00e0c125c038300c900e0c031c038306cd00e0c11ec038307f100e0c29ec03830a7900e0c11a403830adb04264067601c6019d80cf8067615920136806cc2cc401b300af006cc0cac01b30117006cc2ac401b3064d006cc29ac01b30357006cc0d5401b30a01006cc1ee401b30689006cc1a1401b3019d006cc0c9401b300d900e0c0334038300cb00e0c2d7c0383046b00e0c11040383048b00e0c28c4038306d700e0c29ec038300f700e0c05dc0383001100e0c1a0c0383067b00e0c28ec0383068700e0c2d5c1099019d817c806760676019d85588067606ae019d81aa8067604e6019d8326806761402019d83dc806760d12019d84f1806760c3e019d82d8806760382019d8196806760276019d8099806760fe2019d8350806760886019d824d80676033a0261833f80986135e0261849f809860fce02618199809860cf60261807280986076a026183f5809860cee026180068098612d202618103809860cea06c080e0c0be40383053f00e0c2ac40383035700e0c0d540383027300e0c0cac03830a0100e0c1ee40383068900e0c1a140383068100e0c19f4038309e300e0c187c0383061500e0c16c4038301c10130c1b6404c30a390130c113404c30acb0130c19d404c3067b0130c1a7404c300f70130c03d404c3067f0130c1a0c04c306870130c1cdc04c30b570130c1ad404c30ad70130c067c04c301d10130c198404c30b2b0130c14cc04c304470130c24fc0d7d01c18558807060c9a01c181aa807060c3e01c1830e807060c3201c1830a80706135e01c180cf80706039a01c1809b80706030a01c1838c8070611e201c18479807060e9a01c18515807060b1601c180bc8070602e201c1834e807060d0e01c18353807060e6e01c1835c81ad2026f02f9009bc0cec026f0ab1009bc0d5c026f0355009bc09cc026f064d009bc187c026f061d009bc1864026f05b1009bc16b4026f013700e0c18e4038307e700e0c1fc40383019d00e0c1fac038302b500e0c196c0383025500e0c097c0383065d00e0c0a1403830a1300e0c22f40541019d85588067606ae019d81aa8067604e6019d830f806760b62019d83f3806760c72019d830e806760c32019d82d7806760b5a019d8328806760c56019d812a8067604be019d8145806761426019d845e806761176029e809bc2ac4026f0357009bc0d54026f049b009bc28dc026f00f7009bc2d5c0e31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6870064c1a0c0193067f0064c19ec019306770064c19d4019306730064c2ac4019303570064c0d540193064d0064c127c019300f90064c0e4c019305b10064c16bc019305ad0064c16ac01930ac90064c236c019308eb0064c0654019304fd0064c080c019306ad0064c00b4082900c5855880316015e00c583268031606ae00c582d68031612e600c581aa8031604e600c5859880316140200c583dc803160d1200c58342803160d0200c5833e80316018a00c9803b8032600e200c980358032600ce00c9806f80326019200d9813f80366026e00d9809d8036601b206d8809bc0f0c026f03ed009bc0b0410a900df81898037e156200df81ab8037e0c3e00df830a8037e0b6200df85518037e1506) (ReplayFast.packedGroup 2 0xd9807180366089600d98558803660c9a00d9824f80366002200d981ab8036606aa00d98139803660c3e00d982d88036605f200d9806480366025e00d9808380366020a00d9825980366127e00d983ba80ef2019302f90064c0cec0193061f0064c130c0193069d0064c1aa4019309eb0064c1cdc0193))))
def a1 : List (Nat × Nat) := [(98,0x3f81f80f907802a01460900388104060011), (100,0x11007c83c01c20cd060828c0e00500180080022008), (108,0x14107c83c01c20cd06082a014607001c00c0040011), (111,0x7c83801a80c8060828c120088030010404201c), (158,0x1c00c805181c40a2011), (206,0x5c0100071032814008a030), (319,0x5d007c838419a0c1051818003c018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f830a805be1562016f81aa805be06ae016f807b805be148e016f830e805be0c32016f82e3805be11e6016f8478805be0682016f80b7805ee12ee017b835d805ee02f6046680c3c1854030f0a4700c3c171c030f05c500c3c0d1c030f018700d5c29c403570b5700d5c2cdc0357068700d5c27ec0357068300d5c14fc0357067f00d5c28b40357021b00d5c045c03570b5900d5c21b403570a2f00d5c0c0c035702fd00d5c24e4035700e304754068e027a01a385358068e156201a381aa8068e094a01a385158068e093a01a383438068e034601ab80ce806ae16ae010480d1c2804034707b900d1c1a24034706a100d1c19fc0347067b00d1c19dc0347067500d1c19cc034704a500d1c14fc034704a700d1c0e34034705c700d1c17140347019f00d1c064c0347019900d1c24e403470a2f00d1c045c0347046d00d1c1f840347052300d1c04dc034702fd00d1c21b40347025300d1c088403470b5f00d1c11640347048b00d1c05fc126101378558804de06aa013782d8804de0b5e013782d6804de0b5601378475804de11b601378015804de005e0137827a81ab2022f02430504404160b8e010584798041611e2010581a08041602fe010584bb81162020700c50081c2ac4020700af0081c193402070b310081c0364020701030082c04ec020b0133024d4040e0c3a0103830c8040e1662010380578040e018a0103806c8040e0cae0103817c8040e0676010385588040e06ae010381aa8040e04e6010383268040e14d6010380828040e01f20103808b8040e099e0103856e8040e09720103856a8040e15b6010380c98040e0346010380ca8040e167e010381e18040e0fe60103819c8040e0c5e0103857e8040e11d6010380818047a022f0ab1008bc0d5c022f0355008bc03e4022f0b31008bc0364022f02f9008bc0cec022f0273008bc1934022f0117009bc0614026f013700d5c0654035701ab00e0c064c0383019b00e0c068c03830b3f00e0c070404c307f30130c0ce404c3062f0130c2bf404c308eb0130c040c023d01c182f080706141601c185218070606f601c1810d80706158a01c1856480706075e01c1806682bca0357018500d5c2ac40357035700d5c0d54035700f900d5c0cec035705e100d5c2804035707b900d5c1a240357068500d5c1a040357067d00d5c171c035705c500d5c23cc035708f100d5c0d040357010f00d5c04040357017f00d5c25dc0357086b00d5c1b6c0357021b00d5c09fc03570af700d5c0594035708eb00d5c0494023d019585588065606ae019581aa8065601f2019582f0806560b8e019582e2806560b5a019582d5806560616019580078065610e60195850580656116a0195810d8065606820195857b8065611e6019580c9823aa026f0185009bc1854026f0ab1009bc0d54026f0357009bc03dc026f0a47009bc03e4026f0b31009bc0364026f033b009bc1934026f061d009bc1864026f05af009bc16b4026f09fb009bc0e54026f09eb009bc1cdc026f0687009bc1a0c026f067f009bc19ec026f0677009bc19d4026f0673009bc2b14026f013700cac09fc032b031100cac033c032b016500cac1954032b0b5900cac11e4032b074f00cac1aec032b073300cac26f4032b010f04dd404de0d0e01378341804de0cfe0137833d804de0cee0137833a804de0ce6013782f0804de0b8e013782e2804de0b5a013782d5804de061601378007804de10e601378505804de15920137845a804de0436013780c9804de06820a56808bc2ac4022f0355008bc0d5c022f00f5008bc03dc022f0b31008bc0364022f033b008bc09cc022f0a01008bc1ee4022f0315008bc187c022f0615008bc12dc022f0a37008bc1b0c022f038f008bc12d4022f053f008bc1cdc022f0b57008bc1a0c022f069d008bc1ad4022f067f008bc2b5c022f067b008bc067c022f01d1008bc19dc022f0117009bc09fc026f00cf009bc277c026f0ac7009bc1dbc026f0a31009bc28bc026f023d05af4045e0bc2011785008045e0f72011781858045e0a66011785058045e0cc20117810d8045e019a09ce8082c2cc4020b00af0082c0314020b00d90082c0be4020b033b0082c2ac4020b03570082c0d54020b02730082c1934020b0a6b0082c1784020b0a010082c1ee4020b06890082c187c020b05b10082c1294020b06a10082c129c020b049b0082c14fc020b067f0082c0614020b067b0082c19dc020b0105008bc0c2c022f0209008bc0b04022f07f3008bc09fc022f092f008bc033c022f0033008bc2ae4022f00e1008bc148c022f052d008bc28bc022f0635008bc17e4022f02c5008bc1844022f0883008bc19a4022f028d008bc2a84022f0853008bc1164022f017f008bc007c0f1501058500804160f7201058344804160d420105833f80416094e01058252804161662010582f0804160b8e010582e2804160b5a010582d58041610e60105850580416116a0105812980416043601058110804160682010585af80416145a0105822c8041611e601058245804160362074a806cc0be401b3033b006cc2ac401b30357006cc0d5401b30273006cc178401b3061f006cc16c401b3093f006cc18e401b307e7006cc282c01b3025f03f540316015e00c58598803160c3e00c5806280366098600d9834e803660d5200d984f5803660e6e00d98343803660d0600d9833f803660cf600d9833b8036601b20105803b8041600e2010580338041604fe04ba806cc187c01b304c3006cc1a7401b306a9006cc27ac01b30737006cc1a1c01b30683006cc19fc01b3067b006cc19dc01b30675006cc19cc01b3044b006cc14c401b30ab1006cc193401b3049f006cc004401b30357006cc0d5401b300f9006cc0e4c01b3032b006cc045c01b3053f006cc16c401b305af006cc16b401b305ab006cc2d3c01b300e3006cc03ac01b300d90082c12ec020b01390082c236c020b08eb0082c13f4020b06ad0082c00b4020b002f0082c13ec020b04150082c11cc020b09950082c091c020b05150082c29ec08c1) (ReplayFast.packedGroup 3 0x35700d5c03dc0357061f00d5c1854035705c700d5c23cc035708f100d5c0d040357017f00d5c25dc0357046300d5c28ec0357069d00d5c19ec03570ad700d5c19fc035706b500d5c1a0c035707370343405ee1662017b8558805ee06aa017b81ab805ee01ee017b80c3805ee01f2017b8535805ee0b8e017b82e2805ee13f6017b81ca805ee097e017b84f5805ee0e6e017b8343805ee0d06017b833f805ee0cf6017b833b805ee0cea017b8339805ee02de017b80cf805ee0326017b80bd806ae08f201ab8066806ae026e01ab817e806ae000a01ab8436806ae14d201ab8110806ae005601ab83ec8119a02f7021b00bdc045c02f70a1300bdc121c02f7023f00bdc24e402f70537024a405be13f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5ad00e0c16ac038306cb00e0c0e440383073700e0c1a1c0383068300e0c19fc0383067b00e0c19dc0383067500e0c19cc038301c10121c11c4048700cd0121c04dc048702fd0121c00140487086d0121c1ab4048702210121c00ac048707d9022f40706043601c1808b80706142601c1824180706064a01c182968038203570ab100d5c0d540357) (ReplayFast.packedGroup 1 0xe0c2ac40383035700e0c0d54038300f900e0c2804038305c700e0c1714038305b100e0c16bc0383))))
def a2 : List (Nat × Nat) := [(98,0x1fc0fc07c83c01500a30480104060011), (108,0xf9070833c19a0c1054828c120041), (129,0x7f03f01f20f0070828c12007102080c0040011), (130,0x17006403041700a905182000fa0710370140090030), (139,0x3f81e00c105b82bc1520a3), (155,0xb00110051814006002f0100048022008), (183,0x17007e03041700a905182000f80710370140092030), (189,0xfe07e03c01c00b8054828c12007f03e01c40a004902080c0040011), (195,0xfe07e03c01c00c105c02a414607f03881bc0c805002080c0040011), (202,0x7c83201820a90518240100071037014009e0490180080032011), (209,0x3f81f80f007003201820b8054828c0e204802080c0040011), (213,0xb803041700a905182000fa0710370140092030), (224,0x14008803f81e00e006082e01520a304802000fe06e030014009204101e00c0040011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6870062c1a0c018b067f0062c19ec018b06770062c19d4018b06730062c2ac4018b03570062c0d54018b00af0062c09cc018b064d0062c127c018b00f50062c28d4018b06150062c03dc018b0a470062c1314018b053f0062c2cc4018b0b4d0062c131c018b03930062c031401930a6b0064c1784019305c70064c1714019300c9009dc12ec02770139009dc04ec027b013d00bdc11cc02f7017b00c3c21b4030f02fd00c3c04dc030f00e300c3c0714030f093900c3c1214030f018700c4c08f40313024500c4c124c0313041500c4c058c158d018782638061e098a018785af8061e156a018782498061e069e081080bdc187c02f704c300bdc1a7402f706a900bdc27ac02f704e900bdc131402f7053f00bdc2d3402f704c700bdc29ac02f705e100bdc094c02f7022100bdc2d7c02f7046100bdc124c02f701b100bdc021c02f7094300bdc121402f70ab500bdc0d3c02f702ef00bdc204402f706c500bdc073c02f7013f00bdc057c122d013d829f804f6098e013d810d804f6022e013d8509804f6090a013d8123804f6047e013d849c804f6082a013d8249804f6039a013d80b181d420277061f009dc130c0277069d009dc1aa4027704c7009dc187402770619009dc0d1c0277013b009ec11cc027b018f009ec062c0d75013b8263804ee0b8e013b82e2804ee0436013b808b804ee16b2013b8436804ee090a013b8181804ee05fa013b849c804ee01c608ea8064c03740193061f0064c130c0193069d0064c1aa4019309eb0064c1cdc019306870064c1a0c0193067f0064c19ec019306770064c19d4019306730064c185401930ab10064c0d54019303570064c02bc0193064d0064c127c019300f70064c291c019300f90064c2cc401930b4d0064c131c019304c50064c0e4c019300c50064c29ac019305e10064c1874019306190064c171c019305c50064c0cec019302f90064c0364019304b30064c04bc01930ac50064c040c0193013b0064c11cc0193013d0064c282c0193086d0064c1fcc019302fd0064c0ce4019300c900bdc071402f7009700bdc23f402f7084f00bdc246c02f70597035d404f601ba013d8598804f6018a013d8057804f601b2013d809d804f608e6013d8263804f60c3e013d8261804f60d3a013d8354804f60c2a013d8558804f606aa013d81ab804f60c9a013d824f804f601ee013d8523804f60966013d8081804f60726013d807c804f613d6013d839b804f60d0e013d8341804f60cfe013d833d804f60cee013d833a804f60ce6013d8562804f6025e013d85a6804f60b62013d82d7804f60b5a013d82d5804f604a6013d8110804f616be013d8230804f60926013d83ec804f6010e013d8356804f60f0e013d8002804f6012e00c8809dc187402770619009dc195c027705af009dc16b40277021b009dc2d6402770a13009dc07bc0ca90103830e8040e0c32010380c68040e031206ba806ec031401bb0ab1006ec0d5c01bb0355006ec02bc01bb0273006ec193401bb0a6b006ec2cc401bb05e1006ec187c01bb0615006ec16c401bb0103006ec0c4c01bb0077006ec01c401bb006b006ec019c01bb00dd009dc04f40277013b00bdc05ec030f0aa300c3c2a0c030f03e300c3c17ac030f05bd00c3c26dc030f01f303e8405ee1562017b81aa805ee06ae017b807a805ee01ee017b8598805ee1402017b83dc805ee0c3e017b830a805ee01b2017b813f805ee0cee017b833d805ee0cfe017b8341805ee0d0e017b8361805ee0e6e017b8501805ee16ae017b84f5805ee0d6a017b834e805ee13f6017b856e805ee15ae017b80e882caa027b0ab1009ec0d5c027b0355009ec09cc027b064d009ec0cac027b049d009ec0ed4027b03dd009ec2b8c027b02cb009ec2c3c027b01f903344040e018a0103818d8040e1562010380578040e0c9a010385358040e1662010382f08040e06ae010381aa8040e13c60103830a8040e0b8e010382e28040e0206013d809e805ee0346017b807b805ee148e017b80bd8061e099e0187856e8061e072e018782608061e0a7e018784f58061e0e6e018783438061e0d060187833f8061e0cf60187833b8061e0cea018783398061e030e01c180d580706033e01c180c980706034a01c180e08090e08f60243809b8090e05fa0243852e8090e021a024384368090e0786024383ed8090e04be024383608090e0faa09da80e0c086c0383011700e0c284c0383048900e0c0c940383052d00704061e15ba018782e38061e0b8a018781a38061e14ce0187823d8061e04360187808b8061e16b2018785098061e10da018782448061e0606018781928061e05fa018782968061e1062018780718198202f70ab100bdc0d5402f7035700bdc2cc402f705e100bdc02bc02f7064d00bdc031402f7010300bdc068c02f700f500bdc03dc02f7013d00bdc09cc02f70a6b00bdc278c02f7067100bdc171c02f705c500bdc061c02f7017b00e0c14fc038301ab00e0c067c038301d100e0c064c0383019900e0c0694038301c10121c24e4048702430140c0a0405070a0b0141c21b4050702fd0141c20c4050702830145c19ec05170a2f0145c28b4051706770145c00c4051706cd0145c091415a50283855880a0e06aa028381ab80a0e01ea0283853580a0e14020283833f80a0e04c20283834180a0e16be0283812080a0e13e20283834380a0e1552028380b1827820503053f0140c2804050309e30140c094c050302210140c2d7c050302610140c19ec05030a2f0140c28b4050306770140c28ec05030ab50140c0334050307e10140c19d40503017f0140c0d3c050305230140c14cc050309310140c23f4050306bf0140c058c05030ad30205409860f7202618344809860d0a0261833f809860dae0261834180986158e026183438098602ba026180af827da04870a010121c1ee4048706890121c1a14048706810121c278c048706710121c086c048701170121c284c048706df0121c28bc048702470121c08fc048706770121c1b34048706d70121c058c0ea1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc581bb8031604e600c5853580316166200c5830e803160b9200c582e2803160b6200c580cf80316039a00c5856c8031611ea00c5859580316065a00c5850a8031602fe00c581b78031606e200c581b2803160fce00c5817c803160bd200c583f58031604be09ee8059c2cc40167061d0059c1854016705c90059c1714016700c50059c0c84016700b30064c2af401930a130064c215c0193024f04f740316015e00c58598803160c3e00c5806e80316098600c5834e803160d5200c584f5803160e6e00c58343803160d0600c5833f803160cf600c5833b80316018a00c9803b8032600e200c980338032604fe04ba8062c0374018b061f0062c130c018b069d0062c1aa4018b09eb0062c1cdc018b) (ReplayFast.packedGroup 2 0x316016600c58575803160c2a00c58507803160ce600c5833a803160cee00c5833d803160cfe00c58341803160d0e00c5839b803160d6a00c581b98031616ae00c585588031606aa00c581ab80316015e00c583268031606d600c5807a803160c3e00c581ba803160d3a00c5812e8031606f2))))
def a3 : List (Nat × Nat) := [(89,0x7f03f01f20f00518240082011), (98,0x2820fe07e03e41e00a304801a0082030), (129,0xe8071505181fc0de04f), (304,0x1c08c6a17e05d02000fe07d03701840a8041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f90022c2ac4008b069b0022c1a64008b05e10022c0d44008b03570022c210c008b05fd0022c17fc008b09b30022c0824008b025705054010e05f2004382f08010e1562004381ab8010e06aa0043830f8010e0c32004382e58010e0b8e004382d88010e04e2004380d68010e05560043815f8010e162e004384bd8010e05aa004383f38010e0406004381048010e0c560043844c8010e1122004383278010e0be6004381288010e0c66004384ae8010e0ffe02308020c2cc4008302f90020c2ac4008300750020c1a6c008305e10020c0104008703130021c06b4008700c905a04010616620041817c801060676004185588010600ea0041834c8010602660041834d801060bc2004181ab8010606aa0041830f801060c2a004182d8801060082004380228010e0656004383268010e04e6004381538010e01920043849f8010e0fe2004381038010e01520043807b8010e148e004385678010e015e004380e28010e032600438021802ce15ba00b38229802ce15aa00b380bb82aba008706150021c2ac4008703550021c0d5c008700f70021c291c00870acf0021c04cc008701d50021c23cc008700430059c05dc016703250059c100c01670b5f0059c260c088100af857f802be15fa00af8396802be11d600af800780ea2008701d50021c04cc00870ab10021c0d540087061d0021c1854008705c90021c1714008708f30021c23c40087010f0021c042c008701770021c05fc008704030021c0ea40087043b0021c0594008707810021c17a4008709ef0021c0c24008700430057c0944015f09b9021f402a6026600a98565802a6145600a98253802a6076a00a98343802a603aa00a98206802a607ba00a98006802a60a6a00a98019802a60a8600a98283802a611d600a98027802a6010a00a980dc802a611ca00a98560802a6066600a980d7802a6029e00a985a382472008b00410022c2cc4008b02f90022c2ac4008b00750022c1a64008b01330022c1a6c008b05e10022c0d5c008b03550022c187c008b05b10022c2d04008b02710022c06b4008b02ab0022c0afc008b0b170022c1f9c008b02030022c0824008b062b0022c2244008b03370022c182c008b05f30022c0114015304530054c12bc015303c30054c0fb40153041d0054c0034015305430054c0084015300330054c23ac0153005b04cf401160c66004582f080116168200458099801161562004581ab801160c3a0045830c801160b5e004582d68011603aa004580c280116008a00a9845e802a6117600a98151802a604fa00a9844c802a6069e00a984ae802a60ffe00a984dc802a6047a00a9802e802a603a200a98192802a6102200a9847e802a602ca040a802ec2d2c168900458319801160266004582f08011615620045830c801160b96004582e3801161356004584ae801161132004581a08011611e6004580c98011615fe0045857e8011611d60045856f80116159a03b68020c2cc4008302f90020c0cec00830ab10020c01d4008306990020c04cc0083069b0020c0d5c008303550020c187c008305b10020c27ec008303950020c133c008304510020c27ac008307370020c1a1c008306830020c19fc0083067b0020c19dc008306750020c19cc008300450020c0ca4008300f50020c03e4008301770020c004400830b130020c2b1400830ac90020c09cc008302a70020c03240083093f0020c016c0083004f0020c017c008307f10020c081c008303c10020c106c008303eb0020c14d4008307cb0020c0594008305070020c2a4c008305270020c2c6400830041002ec017401530a5f05344011613f6004584f5801160e6e00458343801160d060045833f801160cf60045833b801160cea004583398011608a2004581ca8011605f2004585588011606ae004581aa801160c3e0045830e801160c2a004582d880116094a0045855d801160c9a0045813880116035a0045815580116057e0045858b8011601f60045807e8011610ca004583f380116040600458104801160c56004581f5801161122004585628011616720045820d80116078200458548801160a0e0045819a8011611ce0045829a8011614a60045802780116008a08e0803ac2cc400eb061d003ac185400eb05c9003ac171400eb00b3003ac0dcc00eb00750054c0c84015300a90057c0d94015f05e904f7401d6016600758575801d606e600758507801d60ce60075833a801d60cee0075833d801d60cfe00758341801d60d0e007585ab801d61562007581aa801d606ae00758057801d60c9a007581b5801d601ea007581bb801d60a7e0075812e801d606f200758535801d6166200758500801d60c3a0075830a801d60b92007582e2801d600ea00dd81b180376018a00dd81b78037601b200dd81b880376142a00dd856c80376033e00dd80e88037604c200dd82f18037616be00dd811e8037604a600dd8120803760fde00dd84f78037606c200dd854180376128203648062c2bac018b06150062c283c018b06730062c19d4018b06770062c19ec018b067f0062c1a0c018b06870062c1cdc018b06b50062c2d5c018b061f0062c0dd4018b069d0062c0de4018b0aed0062c2cac018b01d1056c401d6156200758057801d60c9a00758059801d606d60075812e801d606ee007581b9801d606ae007581aa801d604e600758535801d61662007582f0801d60c3e0075830a801d60b62007580bb801d6018a007584d7801d606260075806e801d606de00758064801d606e200758551801d6150600758544801d600ea013b8037804ee136e013b82f5804ee0b7a013b80f981f42019302f900644037615d600dd830a80376141e00dd8339803760cea00dd833b803760cf600dd833f803760d0600dd8343803760e6e00dd835a8037606e600dd85ab80376156200dd81aa8037606ae00dd807a803760c3e00dd81ba803760d3a00dd81bc8037615da00dd85958037603a207188064c0cec01930ab10064c0d5c019303550064c09cc0193061f0064c16c4019306390064c1f9c0fd5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa9834d802a60d3200a981aa802a6015200b3805980376099a00dd81cb80376078600dd81f680376083a00dd824b8037608d200dd823d803760a0e07268059c178401670a0b0059c086c01670ae90059c2b9c016705c50059c171c016705ad0059c16ac016708730059c22d4016703410059c0884016701330059c278c016701d50059c23cc016701930059c2bfc016700b3006ec065401bb03ad006ec007c144500b380ea802ce091600b3822c802ce081a00b38236802ce01aa073e8054c2ac40153069b0054c1a64015303550054c132c015303950054c0f040153041b0054c0fac015304790054c119c015304950054c141c0e4d004385588010e06ae0043830a8010e0b5600438021817b2008b) (ReplayFast.packedGroup 2 0x4185588010600ea0041834d801061662004182f08010606ae0041830f801060b620041819d8010605f2004180208010e008a0043831c8010e008600a98195802a60c9a00a98064802a6127e00a983f8802a6040e00a98505802a604a200a985af802a6062600a98598802a60bc200a98505802a6044200a9810d802a61562))))
def a4 : List (Nat × Nat) := [(32,0x1fc0fc07c83c01c20a304801c4060011), (46,0xb803f81e00cc054028c10007d038814009e030), (58,0x3f81f80f9078028c120041), (87,0x8802a014609e04c02400a004f02480c0040011), (98,0x3f814609004001f40e205402780f8060010), (100,0x3e41c20cf06683041460a0)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6382e48018e0b8a006380318043e0a6a010f82098043e109a010f83e48043e08be010f82938043e0a56010f842f8043e068a010f81478043e1002010f83c78043e03ee04908022c2ac4008b064d0022c04cc008b00450087c077c021f010f009ec2b74027b0397009ec114c027b04a7009ec27ac027b0011009ec2b54027b0737009ec064c027b0687009ec2b24027b0683009ec19cc027b067f009ec19d4027b067b033b4043e03be010f85588043e0c9a010f80998043e06aa010f80b08043e021e013d80c9804f6034a013d84c3804f6130a013d8322804f60666013d80a5804f6027a0159842a80566029e0159849e805661486015981bd80566021a0ac880a7c2ac4029f035500a7c156c029f0a0100a7c28ac029f03b500a7c1a1c029f014104fb404f607ba013d81ea804f600220abe8087c0614021f01df0087c2ac4021f064d0087c0cac021f01330087c0d54021f05c90087c1714021f019d0087c23cc021f08f10087c0d14021f017f0087c05e4021f010f009ec044c027b05eb009ec04ec027b043b009ec07ac10bd013b830f804ee0c3a013b80bb804ee0276013d8250804f60d3a06a68087c077c021f01850087c04cc021f08f10087c05e4021f08f30087c2ac4021f03550087c0674021f0a010087c1ee4021f06890087c1a14021f06810087c19f4021f061f0087c1874021f05430087c261c021f01570087c05ac021f01bd0087c2064021f069d0087c1a9c021f013b0087c1b64021f03850087c2b2c021f06750087c043c027b06730564404ee0c32013b830a804ee02ee013b80b8804ee1456013b835c804ee0d0e013b835a81cda023b03b5008ec05dc0751011381ee8044e02ee03d48022c04cc008b0a010022c1124008b06cb0022c1274008b03910022c2924008b04c10022c1cdc008b01770022c0044008b0acf0022c0754008b06870022c23cc008b06830022c064c008b067f0022c2b24008b067b0022c19cc008b0677033a4010e1562004381ab8010e06aa004381398010e0c9a004380998010e13f6004381ca8010e099e004382288010e097e004382528010e13d60043856d8010e03b60043807c8010e02ee004380088010e0e6e004384798010e0d0e004380c98010e0d060043833f8010e0cf60043833b8010e0cea004383398010e1592004385628010e0626004380368010e00d2004380398010e11fe004381f58010e0836004381e08010e0602004382de8010e16220b0e800ac0104002b0ab1000ac01d4002b0699000ac2cc4002b05e1000ac0d44002b0357000ac1854002b05ad000ac16ac002b0043000ac0c4c002b0045000ac0054022709730089c17b4022707b70089c210c022705fd0089c21c4022705eb0089c01740227006d0089c01cc0741005d8558801760952005d831481272002b0351000ac2ac4002b0699000ac010c002b0313000ac1874002b0615000ac2194002b0133000ac1a6c002b05e1000ac0d5c002b0355000ac09c4002b0015002ec077c00bb006d002ec01a400bb0073002ec0174022700a90089c12bc022703ed0089c1074022703c30089c05f4022701550089c16f402270b0f0089c0b0c022708710089c07e4022702fd0089c1d14022703010089402a6037e00a980d2802a603a200a980ef802a6156200a981ab802a606aa00a98138802a60d3200a98099802a60d3600a980c2802a602c200a980548047602fa011d80aa80476122a011d853f804760666011d80598047601ba011d84ed8047610aa011d817e804760226011d8180804760e8a011d83e7804760c1e088e8089c0684022701930089c240c0227011d047f4037607a600dd81ed8037604820b5e8059c0e94016703b30059c090416bd00a98558802a606ae00a981aa802a604e200a982e5802a60b9200a981ef802a6081e00a981db802a60bd600a984d2802a6161e00a980fc802a603e200a98334802a6090200a98306802a60cda00a9811d81232002b0133000ac2ac4002b0357000ac0d54002b0a01000ac16c4002b05af000ac16b4002b05ab000ac12a4002b0449000ac1b2c002b0391000ac1304002b00fd000ac05f4002b0737000ac0754002b0783000ac1a1c002b0193000ac0684002b0683000ac19fc002b067b000ac19dc002b0b39000ac19d4002b0673000ac2b14002b08ff000ac0bf4002b00150054c000c015303bb0054c1ab4015302c30054c2154015301130054c0f8c015301590481401161662004581a88011615620045803a801160d3200458020801160086004580998011606ae004581aa801160c3a0045830a801160b92004582e2801160b5e004582d58011613f6004582678011608a20045825f801161626004582568011615b6004580ed8011600da004580348011600e6004581388011601fa004585998011607d60045820d801160782004580c9801160bd6004585878011603f2004581618011610aa004583a28011605fa004581808011610b20045847f8011613de0045810c82bda0087061d0021c1854008708650021c04cc00870ab10021c010c008b00b30022c0754008b00a90022c0174008b08430022c064c008b01a50022c17ac008b0045006ec261c01bb0b2701ef402ce156200b381ab802ce06aa00b3856e802ce095e00b38260802ce13d600b3807d802ce02aa00b380ef802ce00ba00b380d2802ce0c8a00b3849a802ce02b60a528054c04cc01530ab10054c0d5401530a010054c0754015301850054c0174015301d10054c064c015301a50054c0114015301610054c2c9c015309850054c261c015306450054c28f40153055b0054c0f7c015303370054c052c015306b10054c27dc015306b30054c0504015305690054c0edc015309230054c19a4015301b10054c07ec0919004585588011606ae004581aa80116140200458254801160d96004581c88011601fa0045839b801160d0e00458341801160cfe0045833d801160cee0045859c801160cea00458473801160ce60ac48021c133c008704510021c12fc008704ad0021c076c1669) (ReplayFast.packedGroup 3 0x10f83e88100a00c70b310031c2ac400c700750031c1a6400c700410031c005400c703570031c16b400c7064d0031c25cc00c700430031c011400c703130031c04cc00c703550031c280400c704490031c1b2c00c7049d0031c0e4400c70a490031c130400c701770031c004400c707370031c03e400c70acf0031c075400c708f30031c1a1c00c701930031c065c00c701bf0031c1a0c00c7067f0031c19ec00c706770031c19d400c706730031c2b1400c708ff0031c0c0400c700250031c0f8c00c705eb0031c018c021f03bb0087c16f4021f08550087c2304021f02c904fe4018e1662006382f58018e03aa006385588018e0c9a0063824e8018e0892006380088018e02ee006381898018e06ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b90089c1a24022706850089c1a04022709e30089c1b04022703d30089c037402270a230089c19d4022706630089c19b4022706770089c0c9402270ad3036f4043e1562010f81ab8043e06aa010f830f8043e0c2a010f82d88043e033a010f84798043e11e2010f80898043e023a010f80bc8043e0bd6010f82de8043e10aa010f809d8043e0572) (ReplayFast.packedGroup 0 0x89c28040227))))
def a5 : List (Nat × Nat) := [(10,0x3f81f80f907803301500a304801c4060011), (33,0x7f03f01f20e006682a014607c038813c060011), (34,0xfe07003341820a805182200fa07102780c0040011), (46,0xe00660320146060), (49,0x3f81f80f907802a01460900388180060011), (84,0xb883f81f80f907003301920c105182800fe07d038818408003000f0070030011), (89,0x7f03f01820a304c00e803c018), (110,0x7f03f01820a304e00e803c01c), (135,0x2e00f906a03201820a8051828011008003e81c40dc0500180078038018), (137,0x5f81fc0fc06082e014609c04001fc0fa06e02f0078038018), (167,0x32014609803081680b2048)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b10021c0c34008700590021c0144008706b30021c0f5c008702c90334401060c3a0041830a801060b92004182e2801060bd209ee800ac2ac4002b0075000ac1a64002b0133000ac2cc4002b05e1000ac0d5c002b0355000ac278c002b0041000ac0054008700430022c1934008b02730022c0114011300890054c077c015300a90086c064c021b010d009dc2b7402770397009dc129c027709eb009dc1cdc02770687009dc1a0c0277067f009dc19ec02770677009dc018c02770675009dc0c4c0277006d009dc01a402770073009dc1b04027706bf009dc1074027705eb0087404361662010d82f0804361562010d834c804360266010d83268043603be010d805480436034a010d80c98043603a2010d818d80436020a010d81ab8043606aa010d8500804360f72010d8344804360d0a010d8340804360cfa010d833c8043613c6010d8338804360c3e010d830a804360b8e010d82d78043602c2010d84c380436021a013b8189804ee00d2013b8039804ee023a013b8089804ee13b6013b82f5804ee0faa013b817e804ee021e013b8206804ee0d9a013b8367804ee15ca013b81c0804ee082e013b807a804ee01f2013b833b804ee0ce6013b834e804ee0cf6013b8562804ee0cfe013b847f804ee0d06013b8180804ee0d0e013b83a2804ee0f9e013b839b804ee0592013b835a804ee0e1a013b8595804ee064a0b5e8087c16f4021f0ab10087c0d5c021f03550087c09cc021f064d0087c187c021f06150087c16c4021f0b0f0087c17cc0fa1010d8558804360d32010d84c38043602c2010d80ef804360266010d81aa80436130a010d832280436066e010d80a5804360276010d80868043e021e013d8418804f6156e013d855f804f60436013d857e804f6048e07fc809dc0ccc027703dd009dc053c027705eb009dc0814027705bd009dc2154027708c1009dc0bf402770301055b40416030a0105856e82b6a01530ab10054c0d54015306150054c067401530a470054c2b3c015301ab0082402261662008985588022600ea0089834c8022600820089800a802260086008983268022606ae008981aa8022604e6008980228022602660089834d802260bc200898500802260b8e008982e2802260d960089824e802260722008985248022609820089839b8022601ee0089807c80226159e008980ea802260d0e008980d5802260d06008980c9802260332008980cd802260cfe0089833d802260cee0089833a802260ce6008985628022600c60089818980226011200a98012802a607c600a982f5802a60152013b8131804ee1416013b8435804ee05e209da8054c2804015306cb0054c1cdc015306870054c1a0c0153067f0054c19ec015304c10054c075401530a490054c2b3c015304bd0054c0e44015303150054c086c015302210054c28b401530a3b0054c1dac015304910054c2d7c0153023d0054c0c94015307970241402260cf60089833b802260cea00898339802261562008981ab8022606aa0089807c802260b8e008982e2802260b62008982d7802260b5a008982d58022611fe0089817e80226000a00898436802260d5a0089810d80226044200898516802261476008980bf80226011208868031c2ac400c703570031c0d5400c700f90031c19dc00c706750031c19cc00c70ac50031c171c00c705c50031c16c400c705af0031c16b400c705ab0031c2b2400c708e70031c0bf400c700050031c21b400c706ad0031c088400c70019051d401160266004582f0801161562004581ab801160c3e0045830a801160b62004584fd80116072a0045826780116097e004582528011613d60045856d8011603b6004580b7801160e6e004580c980116034a00458343801160d060045833f801160cf60045833b801160cea0045833980116008a006381898018e00da006380348018e00e6006381f58018e0836006381e08018e0bd6006382de8018e136e006380f981f42008b01330022c2ac4008b03550022c2614008b010d05644010e15620043834c8010e0266004381a88010e1662004381ab8010e0c2a004382d58010e0086004580228018e0bda0063802e8018e1086006380ef8018e0bd2006382f58018e00c600a980d2802a615a200a98314802a6095e00a984c380f7a00c70b4b0031c018c01530185025740116166200458558801160d320045802180116063600458099801160bc2004582e3801160b8a004584ce8011605aa0045817e8011603ca004584bb8011610d60045810d8011615ce00458022802a603be00a98031802a6032600a98087802a6062600a98034802a600e600a981e1802a6034a00a98558802a60d3200a984c3802a2021f0ab10087c0d54021f08310087c2adc021f04f5057b4018e1696006384788018e02fe045a8022c2b9c008b01330022c12a4008b04c10022c117c008b04710022c0754008b00230022c1d9c008b00350022c064c11fd0043818d8010e0266004382f08010e0b8e004382e28010e13f6004382678010e097e004385898010e095a0043856d8010e03b6004384ce8010e05aa0043817e8010e03ca004384bb8010e0782004382338010e00e6004380118010e0ece004380c98236a002b0041000ac2ac4002b0075000ac1a64002b0133000ac2cc4002b05e1000ac0d5c002b0355000ac187c002b0615000ac16c4002b05ad000ac00540087064d0021c09cc008709730021c010c008b00450031c0c4c00c700630087c01b4021f00690087c01cc021f010f009dc0fb40277041d009dc0f0c027705eb009dc19ac027701f3009dc16f40fa1010f80ef8043e1562010f81ab8043e0b5a010f83268043e12e6010f81aa8043e04e6010f803a8043e0d32010f85988043e0bc2010f80c28043e02c2010f8087804ee03a2013b8089804ee0bd6013b808e804ee13b6013b842a804ee13fa013b8179804ee0592013b8131804ee04ca013b83e7804ee042e013b80f5822da023b00b3008ec06c4023b0663008ec19b4023b0923008ec0c94023b03b1008ec0d3c1569) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4381018010e07ca004381de8010e066e004384738010e082a004382a18010e00b6099e800ac2ac4002b0075000ac1a64002b0b31000ac1784002b0357000ac0d54002b0a01000ac1ee4002b0689000ac1a14002b0681000ac19f4002b09e3000ac19c4002b05c7000ac1714002b00150021c0c84008700b10021c02ac008700a30021c010400870a1f0021c119c00870a3b0021c1b6c008704690021c115400870a0b0021c21ac0087067b0021c045c00870a130021c0b540087067f0021c1b7c008703250021c091c0087023f0021c1164008706830021c1b34008706d70021c18a4008700f50021c1a1c008705390021c06c4008709830021c1474008706af0021c072c008702730021c03040087) (ReplayFast.packedGroup 2 0x10e0c3a0043830a8010e1562004383268010e10ca0043830f8010e09860043834e8010e0d52004384f58010e0e6e004383438010e0d060043833f8010e0cf6004382558010e1672004381ab8010e06aa004381388010e098a004382d88010e05f20043831c8010e0fce004380d68010e057e0043858b8010e134e004383158010e0626))))
def a6 : List (Nat × Nat) := [(10,0x7f03f01f20f005182400e2011), (32,0x1f80f006082c015a0a3), (33,0xfc07c83c01c20cf064830414607002800c002200e), (49,0x5f808803041700a9051814009e0490180080024011), (130,0xfe05181c40de04f), (135,0xf906682f01460a004f827413201c), (142,0x2fc0fe07e03041700a304c02000fe07d037017803c018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2782e48009e0b8a002782d78009e0b56002783268009e05a6002780d68009e162e0027812d8009e04be002783d28009e10f2002783bb8218a002b0b31000ac1784002b0ab1000ac171c002b05c5000ac01d4002b0699000ac0054004f03730013c0ddc004f03790013c2bb4004f01050013c0754004f00270021c0c84008700410021c0d940087009f0021c05fc008700a70021c0d9c008703630021c284c0087086b0021c091c0087023f0021c0d04008703610021c0da4008708f70021c074413050027800a8009e06ee002781b98009e06f2002780ea8009e15620027803a8009e0d32002780828009e15da002785988009e0bc2002781ab8009e06aa0027856c8009e03a2002780138010e06e2004380b08010e0086006381b68018e0c9a006381b58018e01ea006380628018e064a006385af8018e06d2006380d88018e01a6006380688018e1246006381b38018e0fbe006381a782ad2008703770021c0de4008701d50021c041400870aed0021c2b64008701bf0021c2bac008706150021c283c008706730021c19d4008706770021c19ec0087067f0021c1a0c008706870021c1cdc008706b50021c187c008703750021c1a7400870b310021c05f4008701290021c0554008703250021c29fc00870b5f01b44009e002a002781bb8009e06e6002781bc8009e03aa002785588009e00ea0027834d8009e0d32002785988009e06ae002781aa8009e0c3e002782d88009e06760027817c8009e004e004381b58010e0c520043807a8010e018a004381928010e16be004381b48010e06da0043806a8010e04e6004381538010e0fe203608013c0054004f0aeb0013c1854004f0a0f0013c19cc004f06750013c19dc004f067b0013c19fc004f06830013c1a1c004f07370013c1ad4004f03770013c0dcc004f03790013c0754004f061f0013c0dd4004f069d0013c2ac4004f00750013c1a6c004f06990013c2cc4004f0a010013c1ee4004f064d0013c06b4004f06af0013c080c004f01290013c0d84004f03250013c0354004f0b5f01b44005615620015803a800560d360015834c800561662001582f08005606ae001581aa80056062a0015830f800560c2a001582e3800560b8a0015800a8009e0986002781c98009e098a002782638009e0d3a002783548009e13d60027839b8009e14aa002785238009e0206002780218009e0642002780208009e08c20027804e8009e014a002780138018e08e6006382258018e022e006385098018e1416006384358018e10da006382428018e064a006381238018e05aa0063817e8018e082a0063824f8018e02ca006380198018e0c520063807a8018e09560063802c8018e0976006380eb8018e00d2006383b78018e038a07f8802cc082401910043800a8010e0c3e004382618010e0d3a004383548010e13d6004382638010e098a004381c98010e15620043803a8010e0d360043834c8010e1662004382f08010e00860059824f801660c52005982558016600b2006380448018e0976006380318028e062600a380368028e00d200a380398028e07ca00a3820a8028e077a00a382f58043a00c701610031c075c00c7012f0031c2ac400c703550031c0d5c00c700f50031c1cdc00c706870031c1a0c00c7067f0031c19ec00c700630051c05ac014707150051c19140147013f0051c052c14a5008985588022606ae008981aa802260c52008982558022604e6008981c9802260c3e00898261802260d3a008983548022613d60089839b802260d0e00898341802260cfe0089833d802260cee0089833a802260ce60089807c80226158a008980978022601ea008982f0802260b620089819d8022605f2008981538022601920089849f802260fe20089818980226040e0089850580226082a008980318022607ca0089810d8022602ca0089802f8022616320089806b811ca00b30015002cc2ac400b30075002cc1a6400b3069b002cc131c00b30043002cc127c00b30629002cc12ac00b304c5002cc2cc400b300590044c12ec011300890051c0c4c0147006d0051c01a4014700730051c0f94014704150051c0ef4014705eb0087402260976008980b08022603ae0089822580226093e008980088022607260089830f8022609860089834e802260d52008984f5802260e6e00898343802260d060089833f802260cf60089833b802260cea00898339802261562008981ab8022606aa0089807c80226158a00898097802260b56008983be802261592008981de8022602d6008984c3802260e2a008981f2802260666077a802cc2ac400b30357002cc0d5400b30015002cc01d400b30699002cc1a6c00b304c7002cc010c00b3049f002cc18a400b304ab002cc09cc00b30393002cc187c00b304c3002cc1a7400b306a9002cc27ac00b30737002cc1a1c00b30683002cc19fc00b3067b002cc19dc00b30675002cc19cc00b300f9002cc2b1400b3012f002cc03d400b30b31002cc16c400b3033b002cc0be400b302a7002cc032400b3093f002cc1fc400b30313002cc081c00b30415002cc02bc00b303e5002cc059400b3005f002cc2c6400b30325002cc035400b30b5f02494010e0c3e004382618010e0d3a004383548010e13d60043839b8010e0d0e004383418010e0cfe0043833d8010e0cee0043833a8010e0ce6004382748010e098a004381c98010e1662004382f08010e1562004381ab8010e06aa0043830e8010e0c2a004382e48010e0b8a004382d78010e0b56004383268010e04e2004384328010e09560043807d8010e01fa004380958010e16720043851a8010e158a00438021801660976005980eb8016602c2005980aa80166008a005981898016600da005980348016600e6005981f280166082a005981de801660bd6005984d2801660b7a00598587801660586005980f88016603e6005984388016603f200598242801660d8a0059817e801660e8a005980d48016611fe0059842c80166038a005984f7801660432005984e5811ca008b06450022c05ac11cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6383298018e10c6006383bb8018e0f4a006381038018e0fda006384e08018e058e00638302817e20087033b0021c2ac4008706990021c2cc4008700150021c0bdc008703570021c0d540087061f0021c1724008705c70021c16c4008709fb0021c12dc008709eb0021c0abc008707370021c1a1c008706830021c19fc0087067b0021c009c00870b130021c09cc008700d90021c0164008700c90021c1fc4008703c10021c2a44008703130021c0954008702070021c097c0087041b0021c2d7c0087078d0021c0fac008704950021c11e40087053d0021c141c008700510021c00c400870a7d0021c0c040087001f0021c23641475002781578009e16620027817b8009e15620027830e8009e0c2a) (ReplayFast.packedGroup 2 0x9e0676002785988009e002a0027817b8009e0bc2002785588009e06ae002781aa8009e0c3e0027830e8009e0c320027830a8009e0b92002782e28009e0b62002782d78009e0b56002783268009e04e2002781698009e057e002781598009e004e006385928018e11320063843a8018e117e006382eb8018e043e))))
def a7 : List (Nat × Nat) := [(10,0x1fc0fc07c83c0146090), (19,0x7f03f01f20e1064828c120041), (33,0x1fc0fc07c838414609003e0138060011), (34,0x10006102f01700a0030010004401c00c), (44,0x3e41c20cf0668304146099)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46f0053c029c0183040f0060c14c4018307e10060c00c401830b5f0060c08f4018300ef0060c1d24090100b18558802c60d3200b1803b802c60a7e00b181ab802c606aa00b18500802c60f7200b1850d802c6088e00b1851b802c6082200b1807d802c602aa00b1809a802c60a6200b184ff802c6019e00b18070802c602da06448055c2ac4015706990055c01dc015702d30055c1934015700a30055c0bdc015705e10055c0d5c015703550055c2804015707b90055c1a24015706850055c1a040157067d0055c278c015706710055c01440157009f0055c0ab401570b250055c0d1c015702e30055c029c015700fb0055c04d4015700a90055c01640157052d0055c14c4015705330055c25bc015703a90055c091415a500a98066802a60196046a802cc055400b3053f002cc038400b3016d002cc0164015309350054c191401530a310054c0574015306830054c27dc0d0d00a7829f8029e140200a7851e8029e088a00a782468029e08de00a782988029e019600a780d88029e0fc200a784a68029e037600a780ae8029e02be00a78506827da013f0ab1004fc1a64013f0077004fc14fc013f0357004fc0d54013f0a01004fc1ee4013f0a1b004fc111c013f0a37004fc123c013f00fb004fc0554013f0135004fc14c4013f00cb004fc0384013f016d004fc24d4013f0645004fc057413ed006385588018e0d32006380108018e0a7e0063800a8018e05a6006383268018e0086006385478018e1662006380518018e05ee006382f08018e06ae006385008018e13c60063830c8018e0892006383658018e0962006382988018e0e6e006381568018e0d0e006385928018e0d06006381a38018e05c60063833f8018e08e20063833d8018e019a0063833b8018e0cea006380318027e01c2009f80388027e00d6009f85518027e1506009f83608027e134a009f81618027e03e2009f80f98027e12ba08988031c11c400c70ab10031c193400c704a90031c178400c700ef0031c016400c704910031c2d7c00c7023d0031c014400c704830031c104c00c7003103a440166039a005980dd8016616120059840880166069a005981a78234200a3024105af40086002a00218169800861562002183268008606520021834c80086008600218547800861662002180518008605ee002182f080086099e0021825f8008615020021825b8008608a20021855d80086055a0021829880086164a002181718008608f200218066800860042005181878014600a20059820d8016602c60059802c8018e06020063801182c1a00b30479002cc106c00b30031002cc2ac400b30355002cc0d5c00b300fb002cc12fc00b30135002cc27ec00b309eb002cc2a1400b30045002cc017c00b3016b002cc052400b308f9002cc245c00b3056b0529401460bd6005184fd8014613d60051839b801460d0e00518341801460cfe0051833d8014608f2005181a3801461562005181aa8014606ae0051807e801460a620051809a80146099e005181008014600a2005985af8016604d20059824a80166044a005981738016608ce0059859c801660a2a094a8028c27ec00a309eb0028c1cdc00a306870028c1a0c00a3067f0028c19ec00a306770028c19d400a306730028c11e400a300cd0028c0e5400a302410028c091400a304950028c121c00a305370028c24e400a300790028c038c00a300ef0028c209400a3091b0028c04dc00a304f705344008613f6002184f5800860e6e00218343800860d060021833f800860cf60021833b800860cea00218339800861562002181aa8008606ae002181948008615760021807e80086026a002181ca800860c9a002182d8800860b5e002182d6800860b56002181f5800860a7a002180108014613d2005183f08014601ce005180718014611d20051809b8014613ae0aee8021c2ac4008706990021c2cc4008700150021c028c008702f70021c0d44008703570021c0d540087061f0021c1724008705c70021c16c40087033b0021c010c00a300270028c027c00a3053f0028c018c00a304530028c129c00a304b90028c09cc00a302b10028c022400a300110028c016400a300c90028c1fc400a304690028c0f0c00a303130028c095400a302070028c097c00a3041d0028c2d7c00a3078d0028c0fb400a304970028c11ec00a305070028c007c00a300510053c00c414f900a3811382c72013f0ab1004fc1a64013f0043004fc0764013f0b31004fc0054013f0351004fc0bdc013f0027004fc018c013f0089004fc0d5c013f0355004fc09cc013f061f004fc16c4013f033b004fc0ac4013f07f1004fc0cac013f053f004fc1784013f0a01004fc1874013f05c9004fc171c013f05af004fc16b4013f0973004fc01d4013f0059004fc0324013f07e7004fc2c54013f0313004fc0954013f0207004fc096c013f025f004fc2d7c013f078d004fc2acc013f0959004fc255c013f034d004fc25e4013f05f9004fc196c013f062b004fc0cdc013f009f0051c03d4014700a30053c033c014f00e10053c06ec014f091d0053c06bc014f01b10053c27d4014f0a310053c1a1c0d0500a382018028e080a00a381e98028e081600a382038028e0a2a00a3800f8252a013f0459004fc122c013f03dd004fc2b84013f040d004fc0ed4013f0051004fc141c128900758558801d60d32007581ab801d606aa00758500801d60f7200758223801d6093600758361801d6071e00758208801d608ba00758298801d601f200758008801d60d0600758033801d6019e0075828a801d60cfe00758070801d60cf600758071801d601d60075833b801d612120075833a801d6020e00758339801d2011305c90044c1714011305e90044c0894011302dd042e401d60b62007582d7801d60b5a007582d5801d611b600758475801d609fa0075801681ab200c70ab10031c1a6400c703570031c280400c707b90031c185400c705ab0031c17b400c708430031c17f400c705ff0031c096c00c708830031c0abc00c70a1b0031c18a40935) (ReplayFast.packedGroup 4 0x218558800860d320021802180086151e0021859880086002a002180518008605ee002181ab8008606aa002183268008604e2002181698008600420063829f8018e00c600a7856e8029e072e00a782298029e095e00a782608029e097200a784f58029e0a6200a7807d8029e02aa00a7809a8029e00ee00a781568029e09d200a7839b8029e146a00a785928029e0d0e00a781718029e0d0600a7823d8029e0cfe00a7833d8029e0cee00a7833a8029e0ce600a78053802ae01c200ab8192802ae018e00ab85af8125a014f00e30053c05b4014f01370053c24d4014f09110053c0bf4014f06c50053c0ccc014f0275043f4018e15620063834c8018e00420063829f8018e002a006381698018e06ae006381aa8018e04e2006383268018e0086006385478018e1662006380518018e05ee006380318029e00ee00a780558029e016200a781568029e164a00a781a38029e05c600a780538031602aa00c5809a80316018200c5802c803160a4a00c5829880316080600c5821e8031602c600c58018803160c8a00c5802280316037a0b488060c0c9401830b5f00544016602aa005985588016606aa005981ab8016601f60059817b801660c9a0059816980166164a005981a3801660a7e005982f08016614020059802c8030601c200c185af8030602da00c180dd8030604a600c184888030610f200c1819980306068a00c1843a80306069a075c8053c01dc014f053f0053c1114014f))
def a8 : List (Nat × Nat) := [(16,0xfe07e03e41920a30480138060011), (33,0xfe07e03e41c20a30480138060011), (40,0x1fc0fc06082ec14609f), (44,0x3f81f80f907883401920c105182000fe07d030814009a04101f00e0060020), (58,0x6703201580a8051827810007f02700f0060011), (68,0xf1066830415a0a3), (79,0x6703301740a805182000fe07d0308138060011), (81,0xf907883041520a3), (84,0x1740ae05181fc08203f), (96,0x7f03f01820ae05181fc08203f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95833b802560cea0095833980256026e009580718025601c20095819280256018e009585af8125a00eb0b31003ac005400eb0351003ac028c00eb0043003ac2ac400eb0699003ac2a3c00eb0021003ac029c00eb009f003ac022400eb0357003ac0d5400eb0273003ac0cac00eb053f003ac280400eb07b9003ac1a2400eb0685003ac1a0400eb067d003ac278c00eb0671003ac187c00eb0615003ac02ac00eb0077003ac01d4012b00950061c28e401870acb0061c113401870a1f0061c19ec018700f70061c03d4018701390061c1a740187067f0061c1a0c018706870061c1cdc018706b50061c0314018700c10061c10f401870a190061c0344018700e10061c24e40187051f0061c25bc018700d90061c1104018702610061c06c4018700870061c072c018500d9811e82d7a01a30a390068c19ec01a3067f0068c1a0c01a306870068c2ac401a303550068c0d5c01a300f50068c280401a3016d0068c073401a309e10068c098401a301630068c0144080500c5851c803160cf600c5833f803160d0600c5834380316027200c585588031606aa00c581ab8031601ea00c58500803160f7200c58344803160d0a00c58340803160cfa00c5836c8031600ee00c5829f8031613c600c5833880316043e00c583fd80316163600c5821f803160d9a00c5849c8031602c600c580b682782012b02a9004ac01dc012b0089004ac0cac012b053f004ac028c012b02f7004ac2804012b07b9004ac1a24012b0531004ac0314012b00c1004ac0384012b00e3004ac0394012b00eb004ac03b4012b00ef004ac03cc012b016d004ac06ec012b01cd004ac025401a301390068c1a8401a3038d0068c116401a3046d0068c19fc01a3067b0068c19dc01a306750068c19cc01a300cd0068c036401a3048b0068c06c401a309610068c021c01a306590068c2c0401a3007b04774033608da00cd85af8033600a200cd812980336047a00cd806680346081a00d1823f803460e9200d184d880346068e00d181a0821da012b0089004ac0cac012b0ab1004ac0d5c012b0355004ac0c54012b00b1004ac0344012b0311004ac0144012b00d9004ac03dc012b00f9004ac0044012b08db004ac13f4012b0107004ac00bc012b010d004ac1454012b001f004ac2654012b0909004ac298c012b0591004ac0254022f010b008bc17ac022f0201008bc043c022f01170094c1d34025309170094c02cc0253038b0094c05740253015f0094c1d540f39011780d88045e010e011784058045e0f8e011780618045e0a0a011782d281c22021b0a010086c1ee4021b06890086c1a14021b06810086c19f4021b06db0086c0e1c021b06750086c19cc026d010785588041e06ae010781aa8041e01f20107807b8041e062a010782358041e08ea010781c48041e08aa0107828a8041e132a010784848041e1016010782c88041e09f60708806cc2ac401b30355006cc0c5401b3038d006cc116401b3048b006cc11b401b30515006cc06c401b30961006cc205c01b30a0d006cc00bc01b309ad006cc13d401b306e302a240346156200d181ab8034606aa00d1818a80346019a00d1807a8034601f200d180088034611b600d185548034609fa00d180b180346006200d1840280346005a00d1853a803460c8a00d181c480346027e00d180a581bf2019b040d0066c00c408d900c5829880316055200c5803b80316011200c5829f80316140200c582e4803160b8e00c5810f8031605c600c583c6803160ff600c584e28031616b200c5819280316047e00c581a280316060600c580708031601c600c580dd80316039a00c584d480316016200c5809c80316145600c582458031608fe00c5834380316036200c583c480316107609f68058c23ac016308e70058c0044160500758558801d60d320075803b801d61662007581ab801d606aa00758500801d60f72007582d8801d60b5e007582d6801d60b5600758223801d6093600758361801d6071e0075803a802c608ba00b18298802c601f200b1809c802c6002200b18341802c600a200b1828a802c60cfe00b18518802c60cf600b18065802c60cee00b18070802c60cea00b18071802c601d600b18076802c60ce600b18423802c6132a00b1840b802c609f606ac8055c2cc4015700150055c0d44015700a30055c010c01570ab10055c1a6401570a8f0055c0084015700a70055c027c015700890055c0d5c015703550055c09cc0157053f0055c16b4015709730055c0bdc015704490055c12c40157049d0055c117c015702a90055c02ac0163006b006f402ae140200ab8365802ae0e6e00ab8343802ae0d0600ab833f802ae0cf600ab833b802ae0cea00ab8339802ae0a2a00ab8008802ae0a6200ab81c8802ae151e00ab8558802ae06aa00ab8031802ae08e200ab8060802ae01c200ab8071802ae01d600ab850b802ae020e0908804fc2ac4013f0699004fc0d5c013f0615004fc16ac013f05ed004fc0174013f0843004fc178c013f024f004fc0964013f05e9004fc17ac013f009f0055c12bc0157062902534027e1562009f834c8027e1642009f82988027e00ee009f830a8027e0b56009f81ab8027e0bda009f829f8027e0b92009f82e38027e013e00ab83c6802ae13a600ab83f0802ae01da00ab80dd802ae015600b18314802c602aa00b1822c802c6091600b180c0829fa0157048d0055c116c015703df0055c021c01570515049b4029e004200a785588029e0d3200a780218029e151e00a785988029e002a00a780518029e05ee00a784fd8029e072a00a782678029e097e00a785408029e096e00a782288029e162600a782528029e13d600a7809c8029e055200a782988029e002200a780448029e0e6e00a782338029e0d0e00a7829d8029e0a2a00a783418029e0cfe00a7833d8029e0cee00a7833a8029e0ce600a780318029e08f200a783f08029e01c60a168031c14c400c705c90031c171c00c7021f0031c0b8c00c7078d0031c21dc00c703250031c0d0400c700e10031c03ac1211) (ReplayFast.packedGroup 3 0x9581f1802560586009584d2802561132009585398025603e6095c803ac14c400eb001b003ac038c01c1004381928010e0196004385af8124200370ab1000dc0d5400370357000dc03f400370ac5000dc04ac003705b1000dc16bc003705ad000dc16ac00370ac9000dc239c00370003000dc006c0d590021859880086002a002180518008605ee002181a88008615620021834c8008600860021854780086004200758053801d60a7e0075804f801d601120075803a8025615ba009581cb8025608a6009582538025609820095825c8025613e6009582348025613d6009582988025600220095803b8025605520095828a802560e6e00958031802560d0e0095823d802560d060095833f802560cf6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75800a801d605a600758558801d60c9a00758010801d6166200758051801d605ee007582f0801d606ae00758500801d60c3200758224801d60d960075825f801d6072200758254801d60e6e0075829f801d60d0e00758341801d60cfe0075833d801d60cee0075833a801d60ce600758021801d600ea009580388025600d600958551802561506) (ReplayFast.packedGroup 0 0x758013801d6151e))))
def a9 : List (Nat × Nat) := [(13,0xb00110051813c09a0300148080024011), (16,0x7f03f01f20a30480138060011), (33,0xfe07e03801820a303f818008203f), (49,0x4001e20d0067830415e0a304001040780300148090040008), (58,0x3f81f80f9064828c12007f0300104060011), (88,0x4401e20cd056028c0a0030014808002200e), (102,0x4b825010007f03f01e20d006403041760ae054028c09004101800b4052011), (108,0x1fc0fc06082ec16e0a3)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2380b08008e1596002380aa8008e03ae002380988008e164e002380228008e02d6002381808008e0046008d85778023615ea043a800dc2cc4003705e1000dc0054003702f7000dc028c00370021000dc2ac40037064d000dc0b4c00370075000dc1a6c003702ad000dc2c9400370299000dc0a5c00370095000dc026c0037029b000dc0b8c00370347000dc0d5c00370619000dc030c00370add000dc0e5c003704af000dc11ec003709eb000dc00d400370737000dc1a1c00370683000dc19fc0037067b000dc19dc00370675000dc19cc0037008d000dc006c011f006d0047c01a4011f00730047c0fb4011f041d0047c0f0c011f09a50047c0b0c011f09670047c07cc011f095d044c402360c2a008d8558802360f82008d85238023606aa008d81ab8023601fa008d81cb8023615ba008d8267802360122008d804b80236011a008f81928023e16be008f824b8023e0a72008f804780316137e00c58234803160bd200c581128099a011b09eb0046c1cdc011b06870046c1a0c011b067f0046c19ec011b06770046c19d4011b06730046c1874011b06190046c16c4011b05af0046c16b4011b05ab0046c23b4011b091b0046c01ec011b007d0046c1ab4011b008d035d4029e014e00c5849a8031602b60a528061c008401870b310061c1784018700150061c0bdc018700a30061c2ac40187064d0061c0b4c018700750061c1a6c018702ad0061c2c94018702990061c0a5c018700950061c026c018701310061c0a6c018702e30061c0d1c018703290061c0d5c018703550061c1864018705ad0061c16ac018701610061c030c018b00c50086c03f4021b01550086c2bdc021b00d10086c0c4c021b00690086c01cc021b01070086c21d4021b08990086c21fc021b05d70086c176c021b08690086c1cd4021b07f50086c181c021b022904ae4041e03ae010782f08041e0666010781618041e122a010780e78047201a301550068c075c01a301610068c04c401a30a010068c1ee401a306890068c1a1401a306810068c19f401a30b270068c011401a3016b0068c0c0401a300230068c2bbc01a30af50068c1b6c01a303870068c19d401a30673000d4031602c200c580988031605a600c58558803160c9a00c5817b803160bc200c581ab80316140200c583dc8031613c600c58338803160c3200c583578031608de00c5834180316006a00c5833f803160cf600c5833b8031601a200c580628041e00da010780348041e00e6010781ef8041e0d9a010781db8041e0586010784d28041e12ce0107844c8041e03e6095c8062c2ac4018b064d0062c28f4018b01d70062c2804018b00c50083c0714020f016b0083c1914020f09170083c0544018d00d181928034601a600d185af828c2018f08fb0063c23f4018f01af0063c15a413ed00c58558803160c9a00c581948031615de00c584758031611ce00c581808031615ea0afa8061c0ca4018705e10061c2ac4018703570061c0d54018706190061c1854018709fb0061c0e5401870abb0061c11e4018709eb0061c1f04018700fd0061c00d4018707370061c291c018706870061c1a0c0187067f0061c19ec018706770061c19d4018706730061c0304018700ab0061c025c0187001b0061c01b4018700690061c01cc018703eb0061c106c018703c10061c0b0c018709a50061c259c018708990061c07cc12b900c181928030601a600c185af81252015709fb0055c1874015706190055c23b40157091b0055c01ec0157007d0055c29a40157008d035d4029e0c8a00a7848b8029e029200a7808a8029e14a600a782b38048a01370ab1004dc1a6c01370b25004dc0b8c01370357004dc0d5401370a01004dc187401370615004dc1124013706cb004dc12fc01370391004dc1304013704a9004dc11c401370737004dc2794013707c1004dc03f401370035004dc1a1c01370a1d004dc1a0c0137067f004dc19ec01370677004dc19d401370673004dc027c01370b2f004dc025c0137009b0053c006c014f03130053c029c015702630055c21e4015705e904314029e140200a783658029e0e6e00a783438029e0d0600a7833f8029e0cf600a781128029e05ce00a7822f8029e167200a782a08029e0a2a00a780c082412013f04c1004fc0c94013f00d3004fc2d7c0921009582d6802560b56009583ee80256134e0868803ac2ac400eb064d003ac008400eb0b31003ac005400eb00a3003ac0d5c00eb0355003ac009c00eb0a8f003ac01d4012b04cf004ac2b74012b0397004ac114c012b04af004ac1304012b09eb004ac03ec012b012b004ac0554012b0077004ac1cdc012b0687004ac1a0c012b067f004ac19ec012b0677004ac19d4012b0673004ac006c012b016b004ac1914012b0935004ac056c14a500758013801d6151e00758558801d60c9a00758194801d6004200758598801d6002a00758051801d60bc2007581ab801d606aa00758500801d60f7200758344801d60d0a00758340801d60cfa0075803a8025600ee0095809880256012a009f836c8027e08a2009f85658027e070a009f833a8027e01fa009f85938027e0ce6009f80b58027e158a009f84738027e15de009f81808027e0046009f857a810ea012b0131004ac01dc012b0ab1004ac0d5c012b0355004ac0d64012b064d004ac0ca4012b05c9004ac171c012b0531004ac0254013f053f004fc027c014f00e10053c24e4014f03250053c032c014f00cf0053c0304014f0b5f0053c11f4014f040b0053c087c014f048d0053c2b4c014f088b0053c2c9c014f00b30053c0c0c014f016b0053c003411d5009f80b08027e0262009f80718027e02da009f85938027e122e009f819982cf2012b0161004ac04c4012b0ab1004ac0d5c012b0355004ac1854012b09fb004ac0e54012b0abb004ac27ac012b07c1004ac03f4012b0737004ac291c012b0687004ac040c012b0683004ac19fc012b067b004ac19dc012b0675004ac19cc012b0ac5004ac006c012b0125004ac05ac012b0121004ac04540c89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f0011c0214004701250011c008c00eb069b003ac24fc00eb00c9003ac0f0400eb0207003ac14d400eb07cb003ac0fac00eb0507049d4008e06ae002381aa8008e06b2002382988008e023e002380808242200370021000dc2cc400370015000dc028c003702f7000dc178400370ab1000dc0d5c00370619000dc0ca40037064d000dc0b4c00370075000dc1a6c003702ad000dc2c9400370347000dc0b8c0037029b000dc0a6400370297000dc02540037009b000dc04c40037001b0011c114400470acb0011c114c0047043d0011c0554004701610011c00d4004700230046c01b4011b00690046c01cc011b03d50046c100c011b03a90046c041c011b09a50046c259c011b08990046c07cc12b9) (ReplayFast.packedGroup 2 0x470b310011c028c004702f70011c2ac4004703570011c0d540047061f0011c1854004705b10011c27ec004704bf0011c2c4c004704a50011c09cc004702b10011c0224004700f70011c04bc004700110011c1fc4004704670011c291c0047041b0011c1454004701030011c0594004700330011c1cb40047))))
def a10 : List (Nat × Nat) := [(13,0x7f03f01f20c90518240060011), (17,0x1f80f9078832014609003f81f00c004f01800a4040011), (74,0x10007c83a01c20de068033c1920c606082a0146090), (79,0x7f03f01c00c1051818007e02f), (83,0xdd81600a702000dc06102e01500a004f026811404000e), (85,0x38a84b81f80a303e01b807c03001780a401c004), (96,0x7f03f01820a303f81f007e02f), (99,0x1c08d5e17e04001fc0fa06e02f01640a803e), (104,0x1e20cc05181fc0fa0610278134090030014808002200e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c104384010e0626004382f08010e06a2004385588010e06ae004384f18010e0c2a004382d58010e0bda004383db8010e00ea004384218010e0bfa0043834d8010e0bd60043843882a5200470b310011c0054004700210011c006c004700330011c028c00470ab10011c0d5c004705ad0011c25cc004702f70011c0d44004703550011c2804004709e30011c008c0087033b0021c04c4008701610021c010c009f02730027c0224009f00b10027c038c009f00850027c025c009f016b0027c013c011b069b0046c0aa4011b005b0046c075c011b09870046c1914011b09170046c1584011b014b0046c0ccc011b008d004dc27840137077d004dc1a1c01370683004dc19fc0137067b004dc19dc01370675004dc1b0401370855035f402360666008d85688023610aa014e802dc00cc00b70ab1002dc0d5c00b70355002dc185400b709fb002dc129400b70467002dc03dc00b700f9002dc004400b70515002dc291c00b70103002dc016c011b04790046c03040155005b810f8016e0ff6005b81718016e10ee005b82438016e0682005b829782422009f0ab10027c0d54009f05310027c0774009f09170027c013c00b7053f002dc038400b70325002dc032c00b70b5f002dc122c00b70457002dc004400b7010b002dc14541211004f85588013e06aa004f82528013e08ce004f80088013e0216004f828a8242200870b310021c00cc00870ab10021c0d5c008706150021c16ac008705ed0021c2c4c008708430021c17ac008700430027c1264009f03df0027c1cb4009f016b04c34010e1562004383148034200470b310011c0054004700210011c006c004700330011c028c00470ab10011c0d5c004705ad0011c25cc004705e10011c0d44004706150011c16ac004700230021c010c009f032b0027c18a4009f012b0027c17b4009f07b70027c01d4009f08430027c17f4009f069b0027c0c8c009f025b0027c17ac009f08710027c2bbc009f03dd0027c0ed4009f005b0027c141c15e100338558800ce06ae003381aa800ce1402003383dc800ce0d1200338342800ce0d020033833e800ce0cf2003382e4800ce0b8e00338181800ce0066004f801a8013e043e004f84458013e048e004f82068013e0d9e004f81c08013e01f2004f833982b12006b00350027c2ac4009f09d9057b4010e0036004380108010e16620043800a8010e01460043817b8010e1562004381ab8010e06aa004385008010e0c2a004380218013e0d36004f803a8013e0112004f81548013e011a004f80428013e012e004f80278026e0d96009b81c88026e093a009b822f8026e0e6e009b84f28026e01ee009b807c8026e0022009b828a8026e0d0e009b850e8026e0d06009b833f8026e0cf6009b833b8026e0cea009b83398026e00fa009b82388026e013e0b2e803ec087c00fb02e3003ec1fec00fb0877003ec120c00fb0341003ec14bc1211004f85988013e002a004f817b8013e0146004f80108013e0036004f803a8013e0112004f80468013e012e004f80e28013e00be004f8027801f600b6007d8154801f61562007d81ab801f606aa007d8139801f60046007d81a8801f6062a007d830f801f60b62007d849f801f60192007d83f8801f6040e007d8047801f60136007d8061801f601ee007d807c801f6025e007d8062801f60202007d8476801f61236007d807e801f600f2007d803d801f600fa00cd80db80336019a010780b28041e0e4a0107847c8041e0c7e010782828041e09fe010782b68041e0de209628080c0c94020300d30080c035c02030b5f0205403f6062a00fd8476803f6123600fd83a6803f600f200fd803d803f600fa00fd8066803f602ca00fd8392803f6109e00fd8282803f609fe07088066c2cc4019b03d30066c1014019b04090066c1ce4019b00d9020540316156200c581aa8031608aa00c581d78031607b200c5828a803160a6a00c583e5803160a0e093a8061c28ac018704590061c0ed40187040d0061c0f74018706870061c15040187000d0061c14d40187001f0061c141c018709d50061c014c1581009b85588026e06aa009b808d8026e0322009b82368026e08aa009b81d78026e07b2009b828a8026e0a6a009b83e58026e0a0e093a8047c0324011f02070047c2ac4011f03570047c0d54011f02730047c187c011f05b10047c1f9c011f02f70047c24fc011f02a90047c1784011f05c90047c171c011f021f0047c0b8c011f078d0047c2714011f08770047c0934011f028f0047c2acc011f02f50463402361562008d81ab8023606aa008d8139802360c3e008d82d8802360e5a008d824e8023608b2008d849f802360192008d81da80236040e008d854b80236003e03dc803ac0bdc00eb0351003ac2ac400eb0357003ac187400eb0615003ac16ac00eb05ed003ac017400eb0843003ac17f400eb05ff003ac0abc00eb05e9003ac26cc00eb08c7003ac218c00eb0257003ac0a640e3d0043800a8010e00420043800d8010e0046004385988010e05ee004381a88010e1562004381ab8010e06aa0043830f8010e0b62004382988010e0a7e004380ec8010e00ea004381398010e011a004380718010e01c2004381928010e0196004380678010e0086008f85af8023e0562008f83f88102a011b0b310046c0054011b03510046c0084011b001b0046c008c011b053f0046c0764011b00750046c0224011b0ab10046c0d5c011b03550046c09cc011b05310046c0d64011b00a30046c0bdc011b061f0046c16c4011b05af0046c16b4011b09c70046c02c4011b049d0046c1164011b032d0046c1fc4011b040d0046c1954011b0ae10046c0594011b00e10046c03ac011b00ef0046c0734011b008d0047c11b4011f00cd0047c0644011f0ac702454023603b2008d82e4802360b8e008d810f802361116008d85ac80236047e008d81a380236158e048a803ac14c400eb0ab1003ac0d5c00eb0615003ac16ac00eb05ed003ac126400eb0843003ac1cb400eb05e3003ac038c00eb048d003ac032c01c1) (ReplayFast.packedGroup 3 0x4d833f801360cf6004d833b801360cea004d8339801360c2a004d85588013606aa004d81ab8013601ee004d850e801360a2a004d80088013601f2004d84f2801360722004d8189801360b62004d82d7801360b5a004d82d580136004a004d800c8013607c6004d8356801360bd6004d807f801360e6a004d813180136064a004d810b8013608e2004d85978013600f6004d804c801361332004d84c780136132a004d8241801360612004d80268019e119e03ba8027c2ac4009f03570027c0d54009f02730027c0c4c009f00a30027c16b4009f09730027c0bdc009f05e10027c187c009f05b10027c01c4009f006b0027c019c009f00df0027c0ac4009f07f10027c0f4c009f03a50027c16f4009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb2d0026c1b2c009b03910026c1274009b045f0026c1cdc009b09e50026c03dc009b00f90026c04bc009b00110026c1454009b06870026c2874009b06830026c19fc009b067b0026c19dc009b06750026c19cc009b004d0033c23fc00cf00850033c025c00cf007d0033c11c400cf009f0597401361402004d8365801360e6e004d8343801360d06) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x330021c028c00870ab10021c0d5c008705ad0021c25cc008702f70021c1784008703550021c2804008706150021c010c009b00890026c013c009b069b0026c0aa4009b) (ReplayFast.packedGroup 0 0x8700230021c0c4c00870b310021c0054008700210021c006c0087))))))
def a11 : List (Nat × Nat) := [(17,0x1fc0fc07c828c12007f01800a4040011), (25,0x3c41900c1051813c02200f), (26,0xae051813c02200f), (33,0x1fc0fc07c828c12007f03000c0052011), (39,0x3e41e20cd06403041460900300104042011), (45,0x25c12808003f81f80f1068033c1900c1056028c0fe07c02780c0052011), (71,0x7c83c41c20cf066830415e0a3), (128,0x7f03f01820a304f01fc07e02f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21834e8008608a20021800d8008606420021817b800860bc2002185588008606ae002181aa800860c3a0021830a800861642002182228008605a6002183e08008601f60021835a80086004200338095800ce004a00338224800ce03ae00338593800ce039e00338595800ce064a0033806d800ce04ce0033834d800ce0bd200338156800ce10c608788012c0054004b02d30012c2ac4004b03570012c0d54004b02710012c2cc4004b00a30012c0bdc004b061f0012c16c4004b00270012c0acc004b069b0012c2c8c004b07e70012c0a5c012900218558800860d32002182238008615320021854380086055a00218171825d2002f001b000bc0c84002f0b31000bc0054002f02f7000bc2ac4002f0357000bc0d54002f0a01000bc1ee4002f0689000bc1a14002f0681000bc19f4002f09e3000bc19c4002f061f000bc1854002f05c9000bc171c002f00ad000bc0284002f00a5000bc005c004306990010c1a6c004300230010c0084004b064d0012c0224004b06db0012c119c004b04630012c1164004b04550012c28ec004b069d0012c03dc004b00f50012c04bc004b0b1b0012c1e34004b008f0012c19ec004b06cd0012c0c94004b045f0012c19fc004b01650012c075c004b06830012c1a1c004b07370012c2784004b06b50012c073c1655002185588008606ae0021830a800860b5600218010817b2004705e10011c2ac4004703570011c1864004705ef0011c17f4004706010011c274c0047089d0011c1fec12b9002185988008601460021817b800860c3a0021830a800860b92002182e28008605a60021815680086164a0021843c8008605c60021814c80086052e002184318008608de0021823c80086006a0021804a800860bd2002183bb80086025600218238800860602002180eb800861202002180b582c9a00370b31000dc0054003700a3000dc2ac400370357000dc0d5400370021000dc006c004700330011c008c004b0add0012c114c004b04a70012c18dc004b06290012c03dc004b012f0012c0044004b04af0012c0224004b04690012c010c004b072d0012c23fc004b03130012c0094009b03ed0026c17ac009b004d0027c01a4009f00730027c1074009f010f01e1401360626004d8558801360c2a004d802780136143a004d806481a6a008700110021c0e5c00870add0021c133c008700850021c010c009b04970026c2d7c009b00d90026c08fc009b04890026c268c08f5004380488010e010a004384f58010e0e6e004383438010e0d060043833f8010e0cf60043833b8010e0cea004383398010e0a2a004382a08010e0c2a004385588010e06aa004381ab8010e01ee004385238010e01f20043830e8010e0c32004382d88010e0b5e004382d68010e0b56004384058010e102e0043835d8010e0d5a004380b9826d20047001b0011c2cc4004700150011c028c004700230021c2c84008700430026c0c4c009b004d0029c01b400a700690029c01cc00a703d50029c100c00a703a90029c17ac021d004d8189801360146004d8590801361562004d822480136009e004d806481a6a00870a010021c008400870ab10021c0d54008703570021c2cc4008700150021c028c0087001b0021c008c008704430021c03d400870a390021c19ec0087067f0021c1a0c008706870021c2ca4008707b90021c1a24008706850021c1a040087067d0021c2c84008700890021c287c008706d90021c19d4008706730021c09cc0087012f0021c03e4008703850021c1144008700330021c16c4008705af0021c16b4008705ab0021c010c009b01d70026c2784009b016b0026c2644009b08eb0026c0064009b000503564010e1562004381aa8010e06ae004385988010e002a004380518010e0036004380118010e08860043807b8010e0c2a0043851c8010e0cf60043833f8010e0d06004383438010e0e6e0043835a8010e1642004381398010e0042004380978010e01ea0043830f8010e089a0043834e8010e08a2004380198010e05ee004385008010e0b62004382248010e0562004383f88010e080600438021801360d36004d859680136127e004d804780136040e004d81d480136015e004d821e8013607aa004d802f801360202004d83928013600a6004d83f4827da008701d90021c2c14008700cf0021c07141655002385988008e002a002380108008e0036002380198008e0146002385588008e06ae002382d68008e12e60023817b8008e0bc2002381aa8008e0b5e002382d58008e0046004381898010e0086004d803b801360262004d80b08013600da004d80348013600e6004d834d80136009a005b80448016e0552005b80338016e01ee005b807c8016e0022005b80358016e0602005b842d8016e0522005b847f8016e0bd6005b80428016e012e005b839a8016e04c6005b802d801d6064a0075810b801d603ae0075803d801d610aa00758087801d60cd2007584fe801d6080a00758203801d603f6007582a0801d60a2a007580c8801d60e82040a8035c022400d70ab10035c1a6c00d701610035c0bdc00d705e10035c01ac00eb01d7003ac01d400fb05eb003ec1cd400fb0263003ec0c9400fb0217003ec01ec00fb0855003ec276c00fb0745003ec27f400fb060f03e7401ee0166007b81d7801ee075a007b80c8801ee010e007b808e801ee039208ec803ac280400eb07b9003ac1a2400eb0685003ac1a0400eb09e3003ac187c00eb0615003ac1b0400eb03d3003ac291400eb03e7003ac0dfc00eb00dd003ac19d400eb069d003ac19dc00eb067b003ac19fc00eb0683003ac1a1c00eb0737003ac1ad400eb0071003ac1b7400eb0191003ac034c00eb0113003ac0724165d0071810f82c6a00d70ab10035c0d5c00d703550035c09cc00d703c10035c0fac00d7041b0035c16f400d70b1105874019e07ba006781da8019e081a006782f58043a009b05e10026c0d44009b0ab10026c0d5c009b06150026c16ac009b05ed0026c1edc009b08430026c17f4009b05eb0026c21c40f89) (ReplayFast.packedGroup 3 0x5ec800bc006c002f0321000bc2cc4002f0015000bc028c002f0ab1000bc0d5c002f0355000bc2804002f07b9000bc1a24002f0685000bc1a04002f067d000bc187c002f0615000bc1724002f05c7000bc005c00430a390010c11440043044d0010c19ec0043069d0010c19fc004306830010c1a1c004307370010c00840067032b0019c09cc006700890019c2b2c00670a870019c287c006700f70019c03d4006706990019c1a6c0067009d0019c1ad400670b290019c04bc0067043d0019c1e340067008f0019c0c94006704490019c075c006709e10019c073c16550021859880086002a0021805180086002e0021851c800860cf60021833f800860d0600218343800860e6e0021830f80086089a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6850011c1a040047067d0011c278c004706710011c0284004700a50011c1b6c004704550011c0f5c00470b1b0011c01840d99002181908008601460021817b800861562002181ab800860c2a002182d58008608a60021805680086014200218052800860d360021823d8008608d200218011800860f6a00218171800860112002185928008605a6) (ReplayFast.packedGroup 0 0x11c2ac40047003f0011c1a6c004703210011c2804004707b90011c1a240047))))
def a12 : List (Nat × Nat) := [(11,0x7f03f01f20a304801fc040011), (13,0x3f81f80f90518240060011), (16,0xfe07e03e41e20c105181f8062011), (17,0x7882b014609c01880a4042011), (18,0xfe07e03e41c20c9058028c12004f), (56,0x1e20cf06082bc14609f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17000dc2cc4003702f7000dc178400370619000dc009c00370aa3000dc2a0c00370371000dc0b0c00370a89000dc22640037071d000dc29cc003701f304ae4004e002e001385758004e0c2a001385078004e0ce60013833a8004e0cee0013833d8004e0cfe001383418004e0d0e0013839b8004e0d6a0013830f8004e06ea0013834e8004e06f2001381bb8004e16620013800a8004e0146001381b18004e1562001381ab8004e06aa001385008004e0b92001382e38004e0026001b81908006e0036002183268008604e6002180448008606d6002185438008614b20021807a800860d320021834d8008606ce0021859480086011e002183c68008606e2002181928008603ae00218096800861656002180e78278200370013000dc0c8400370017000dc2bac00370615000dc283c00370673000dc19d400370677000dc19ec0037067f000dc1a0c00370687000dc1cdc003706b5000dc187c00370375000dc1a7400370379000dc0ddc00370b31000dc0054003702f7000dc178400370ab1000dc18740037036d000dc18a40037036b000dc0b4c00370021000dc1a640037069b000dc0094003702ad000dc0dc400370879000dc075c0037001b0011c218c004703250011c17a404cd0021800a80086002e002185588008606da002183148008606d60021816980086002600218575800860c2a00218507800860ce60021833a800860cee0021833d800860cfe00218341800860d0e0021839b800860d6a0021830f8008606ea0021834e8008606f2002181bb800861662002180518008605ee002180138008603b20021854c8008601b6002181b8800860036002181b780086055a0021817182c9200370ab1000dc0d5400370357000dc03ec00370b2b000dc049c003701cf05934004e002e001385758004e0c2a001385078004e0ce60013833a8004e0cee0013833d8004e0cfe001383418004e0d0e0013839b8004e0d6a0013830f8004e06ea0013834e8004e06f2001381bb8004e002a001385988004e1562001381ab8004e06aa001385008004e0036001383268004e04e6001381b58004e01ea001380108004e0d320013834d8004e1652001380098008e03ae002380968008e13c2002380e78008e1656002381928008e16be002381b48008e01aa002380698008e06c20023803880d9a002706150009c005400270ab10009c0d5c002703550009c006c002702730009c16ac002700210009c1a6c002707b50009c1a64002700170009c19340027036b0009c03e400270b310009c0224002703650009c0de400270aeb0009c0ddc0027035b0009c0dd4002700a30009c0d8c002702f70009c0c540027061f0009c16c4002703710009c1fc4002700c90009c24fc0027008f0009c0d84002702070009c0d74002703670009c00e4002700d70009c0d7c002700130011c0644004709cd0011c0da4004700d90011c1fbc004709a30011c02640f2d0021800b8008616620021800a800860146002181b1800860036002180448008606ca0021828a8008606ee002182a0800861562002181aa8008606ae002183268008606d60021807a8008604e600218575800860c2a00218507800860ce60021833a800860cee0021833d800860cfe00218341800860d0e0021839b800860d6a0021830f8008606ea0021834e8008606f20021817b800861402002182988008603b20021812e8008601c2002180758008602da002180e680086132a002185958008606de002180108008e0046003381b3800ce14320033803c800ce04c20033806c81fba0047033b0011c1854004705ab0011c2ac4004703570011c1ed4004703550011c03d400470a0f0011c19cc004706750011c19dc0047067b0011c19fc004706830011c1a1c00470a010011c087c00470b1b0011c018c004703610011c042400470aab04f0400860c2a0021800a800861562002181ab8008606aa00218139800860b560021800b8008606ee002181bc8008603b20021812e800860c9a002181b58008601ea0021830f8008606ea0021834e8008615d600218507800860ce60021833a800860cee0021833d800860cfe00218341800860d0e0021839b800860d6a002185958008606de002183da8008616620021817b800860b62002181b8800860fe20021806480086011e002181b08008604aa002181b38008613fe002185af8008614320021856380da200370017000dc2bac00370615000dc283c00370673000dc19d400370677000dc19ec0037067f000dc1a0c00370687000dc1cdc003706b5000dc187c00370375000dc1a7400370379000dc0ddc00370b31000dc0054003700a3000dc0bdc00370ab1000dc0d5c00370355000dc0db400370629000dc03ec0037036b000dc0b4c0037001b0010c1a640043069b0010c0ab400430b250010c0b8c004302990010c0a5c004303670010c0254004303710010c075c004301270010c2c9c004301cf0010c2cac004303250010c034c00430b5f01b44006e002a001b800b8006e1562001b81b68006e0c52001b81b58006e05a6001b81aa8006e06ae001b807d8006e15d6001b830a8006e141e001b83398006e0cea001b833b8006e0cf6001b833f8006e0d06001b83438006e0e6e001b835a8006e0c3e001b81ba8006e0d3a001b81bc8006e06ee001b81ad8006e1662001b80518006e06c6001b817b8006e1402001b818a8006e004e001b82988006e0a7e001b80ec8006e04ba001b81b88006e01c2001b80aa8006e0376001b80e68006e1656001b81b78006e055a001b85928006e00b2001b81a38006e0232001b81308006e112e001b80288006e01b2001b80d78006e06c2001b83f78006e1536076e800bc2cc4002f0015000bc028c002f02f7000bc1784002f0ab1000bc2804002f07b9000bc1a24002f0685000bc1a04002f067d000bc006c002f0321000bc0084002f00170011c0c4c0047003f0011c098c0047069b0011c17a4004705eb0011c008c00670a1f0019c0f540067009d0019c01840067043d0019c2c6c0805) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x67f000dc1a0c00370687000dc1cdc003706b5000dc187c00370375000dc1a7400370379000dc0ddc00370b31000dc0054003702f7000dc2ac400370357000dc0d5400370a01000dc0db400370629000dc03ec0037036b000dc0b4c0037001b0010c1a640043069b0010c2ca4004302ad0010c06b400430b250010c0dc4004302e30010c075c004303670010c008400470b2b0011c0c94004700d30011c2d7c06d100218558800860d32002183148008606d60021834d80086035a002181b880086024e002180aa8008605a60021817b800860bc2002180e78008603a60021848a8008606660021843a800860bae002181a68008604c6002184c080086044a0364800dc0054003702d3000dc004c0037) (ReplayFast.packedGroup 2 0x2185588008606ae002181aa8008604e6002181898008605ee0021830f800860b62002181b8800860562002183f88008606c2002185378008600ca002181658008606ba0021816081fb200370013000dc0c4c00370017000dc2bac00370615000dc283c00370673000dc19d400370677000dc19ec0037))))
def a13 : List (Nat × Nat) := [(9,0x1fc0fc07c828c120020), (11,0x1fc0fc07c828c120011), (13,0x1fc0fc07c8330146090), (16,0x1f20f106683041460900300104042010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67b0029c19fc00a706830029c1a1c00a700190029c010c00a7004f0029c008400a702e10029c0b7c00a706a7035c4013e0672004f81678013e05a2004f84bf8013e069e004f80268013e0c86004f83bc81efa009b02bb0026c189c1135004382f28010e04de004380f48010e0ba20043842f8010e115a004381078010e066e004383538010e123a0043835c8010e069a0043813b8010e0bba004382da8227a006705e50019c234c006705cd0019c088c006707470019c083410b900198348800660d2a001981258006603ba001983de800660d1e001983498006603620019841d800660a6e00198506800660a5a0019841680066003200338012800ce068e00338010800ce04de003380f4800ce115a0033819b800ce10320033848e800ce0d3a003382d3800ce0eda0764800dc1a5c00370691000dc1a540037024b000dc1a4c003707bd000dc1a3c003701dd000dc266c003701cd000dc207c00370823000dc14dc003701bb000dc2834003701b1000dc0aa40037016d000dc03cc003700ef000dc177c0037082d000dc0b5c0037033b000dc009c00370687000dc1a0c0037067f000dc19ec00370a39000dc28ec00370033000dc203400370087000dc19640037030d000dc00fc0037001b0021c0d1c008708110021c02dc0c81003f80ee800fe0f7a003f8347800fe0d26003f80d8800fe1076003f8348800fe0bbe003f819c800fe059e003f8168800fe1096003f853a800fe0d3a003f82f8800fe0e26003f83b6800fe146a003f8199800fe0d8a003f8489800fe029606b28013c1a5c004f06930013c1ef4004f068f0013c0774004f099b0013c0734004f081f0013c06c4004f083b0013c14dc004f01bb0013c2834004f02a90013c14b4004f02d70013c0d24004f0027001fc229c007f0037001fc00e4007f0851001fc1c7c007f06b9001fc0b7c0d4d003981a2800e605b60039816c800e6123e003983c4800e60d4e003982d3800e60d6e09f6801bc0774006f0537001bc2834006f01b1001bc0094006f0347001bc2224006f0345001bc247c006f0789001bc167c006f05a7001bc27dc006f076d034e4009e0d2e002783498009e0f7a002783478009e03ba002784cd8009e039a0027840f8009e067600278013800ce006600378170800de05be0037835381ae2006706970019c1a44006706950019c092c006702a90019c177c0067082d0019c1a4c006702d70019c00dc006700210019c00cc007301e3001cc173c007302eb0459400de0bbe0037819c800de12fe003781a7800de0ec20037835c800de0d4e0037830d800de0c860037815d800de0c4e089a8019c1a5c006706910019c1a540067024b0019c177c006706930019c1a3c006700210019c09bc006701e30019c173c006700230019c227c006708b50019c25ac0067022b0019c1ae40067086f0019c18c4006706a70019c0a54006702370019c08e411510027834b8009e0d220027834a8009e0496002783478009e03ba002783498009e1336002780e68009e0f7a002780d88009e10760027829b8009e0376002785068009e0552002782ef8009e0a5a002784168009e05ae0027819d8009e0032002780128009e068e002780108009e04de002780f18009e0b9e002780118009e11020027844f8009e116a002784598009e0576002781158009e05d6002784378009e0c620027814a8009e03ee002780fe8009e0e2208aa8012c0774004b074d0012c2534004b069d0012c0574004b05f10012c17d4004b05f70012c28cc0d91001980ee800660f7a00198347800660d26001980d88006610760019829b80066141a0019819c80066059e001981688006600320025853a800960b4e0025834e800960f42002582f880096146606c88011c09bc004701e30011c173c004708810011c0b0c004708c30011c079c004705c1045c400860f9a0021800b80086053a0021813c81922003307bd000cc0ce4003300190010c29d4004305f1034e4006e002e001b80f18006e0b9e001b845a8006e0632001b81158006e11de001b8181822320033082d000cc0ce4003302cf000cc0b4400330643000cc212c0033076d03df4005e0f9a001784468005e053e0017814e8005e0b7200178144818b2002b0505000ac1a3c002b01dd000ac1a4c002b099b000ac03bc002b0087000ac24cc002b00ed000ac14dc002b0997000ac0734002b00e3000ac14b4002b07bd000ac1a44002b08e7000ac1f4c002b0019000ac1444002b00b7000ac1ba4002b083704b24004e1662001385588004e0bc20013800a8004e05ee001380518004e002e001381b18004e0026001b81898006e0036002180448008600420023834d8008e165a002381b88008e0046002581b380096004e0025852c80092004f00170013c2cc4004f05e10013c0054004f02f70013c004c004f001b0013c0084004f03130013c2ac4004f069b0013c2cb4004f03710013c008c004f03670013c0de4004f03250013c034c004f0b5f01b44009615620025859880096002a0025800b8009600260025800d8009600420025834c8009606f2002582f08009605ee00258189800960d36002585968009606e2002580118009606ce002580c88009606ee002580eb800960146002581b1800960112002581b2800960a2a002581ab8009606aa002583268009606d60025807c8009601ea00258575800960c2a00258507800960ce60025833a800960cee0025833d800960cfe00258341800960d0e0025839b800960d6a0025830f8009606ea0025834e8009606b60025818a800961656002580e3800960392002580e580096004a002781b48009e00a20027806c8009e06c2002783f78009e007207968012c0644004b05410012c0d6c004b05b10012c16bc004b05ad0012c16ac004b01b10012c021c004b08130012c23b4004b003705144008e15620023834d8008e06260023810f8008e1636002381318008e13ce002382f580d7a004303130010c00840047033b0011c01bc00470a890011c29dc00470aa30011c17ac021d) (ReplayFast.packedGroup 4 0x370697000dc1a3c003701dd000dc1a4c0037099b000dc0734003707bd000dc06c40037083b000dc14dc003701bb000dc2834003702a9000dc05b4003700ef000dc1a44003705df000dc20b400370695000dc0b5c0037024b000dc006c00b30053002cc1a1c00b30683002cc19fc00b3067b002cc28e400b3005b002cc016400bf005f0030c008400c303470030c0b9400c308110030c00cc00c300b70030c28ec00c3008703204017e0672005f81678017e05a2005f84bf8017e069e005f80268017e0c86005f85258017e0c2606b4802cc1a4c00b301bb002cc283400b3016d002cc0b5c00b3026f002cc078c00b30059002fc220400bf0a53002fc0ccc00bf014b002fc05741225005b80dd8016e0d2a005b83498016e0b4e005b84068016e1002005b851d8016e068a0032802cc1a4400b305df002cc0b5c00b3026f002cc078c00b305cf002cc234c00b30881002cc22cc00b30a3b002cc0bcc00b302eb002cc203400b30743035a4014e09d60053839b8014e151a005384fb8014e0b4e005380a58014e02ba0053841b8014e0d6a005384898014e069e005381998235a00370697000dc1a4400370695000dc092c00370693000dc1ef40037068f000dc07740037099b000dc07340037081f000dc208c003701b1000dc0aa4003701bb000dc14dc003705df000dc20b4003707d7000dc0b5c0037001b0029c0b7400a700330029c28e400a7))
def a14 : List (Nat × Nat) := [(9,0xfe07e03e4146090), (10,0x71018007f030814008203001780b404001e00e006c02200e), (11,0x7703781a00cf06682f814409f04d024810804e), (12,0xeae6af0e205f82f80fc076034019e0cd06482b414409f03f81f40c204e02080c005e020), (13,0x2020fe07e03e41e20cf06683241800ae051027c12007f03e818409c04101800bc050020), (16,0xee06f034019e0cd06482f81760a204f824810804e), (17,0x3e41d00e006803341920c00548284120085), (18,0x1d5cd5e17e03f81e80dc06102b015008203e01e00e0060020), (19,0x38b9abc2020fc07c83c419e0cd064830015c0ac051027c12007f03e81a80c204e02080c005e020), (25,0xf107603241760b805682a4144092), (27,0x3ab9abc2fc17c07e03c41d00d005801fc0fa06102b010407c03b01c00c005e020), (28,0x3ab1abc2f80fc07883b419a08003e81e80d406102b015007803b), (31,0x7570e205f82c00f9078837c19e09f03f81f40c806102a010405e020), (33,0x3ab1c5c2f80ec074034019e0cd06482ec1700b2056821410007d03d01a80cc03c), (38,0x1f20f607403541920b8), (39,0x1d58d5e17e07c83a01be0cf06482e013e09203f81f408203b), (41,0xe2c6af0bf05f02c00fc07c832417008003f81f40c205602a00f8076020), (45,0x2fc07102820fc07883241700a9051024810007f03e8194078030)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bd0037c1c2c00df06f90037c143c00df082104144016e0d26005b83de8016e03ba005b83478016e103e005b83488016e0d2a005b81258016e0362005b841d8016e0a6e005b85068016e0552005b82ef8016e105a005b801f8016e00b6006f8032801be0d3a006f82f8801be0bea006f82fb801be0e26006f851a801be0d8a006f8359801be0666006f80a5801be02ba09128032c160400cb08190032c1d3400cb06d10032c0cdc00cb01570032c0d1c00cb07b30032c008400cb05e70032c07dc0e35005b80138016e0c26005b830b8016e0c36005b835281af2004f069d0013c20e4004f08190013c1d34004f06d10013c0cdc004f01570013c0d1c004f07b30013c0084004f05e70013c07dc0e350019834b800660d26001983de800660d1e001980ee800661336001980e680066103e001980d88006610760019829b80066037600198506800660552001980b6800660d22001982ef8006605ae001980298006600c600198013800660eb60019816e8006200370697000dc1a3c003701dd000dc1a4c0037099b000dc0734003707bd000dc06c40037083b000dc14dc003701bb000dc28340037016d000dc03a400370691000dc177c0037052d000dc20b4003702d7000dc0c140037001b002dc28b400b7067f002dc1a0c00b70687002dc018c00b7006f002dc01f400b7084b002dc25fc00b7034f002dc164c00b700b9002dc013400b7005b0032c28e400cb04210032c1b7400cb0a9d0032c1a0400cb0a4d0032c1a240d09005b816b8016e0d22005b82ef8016e009a005b83498016e02da005b80dd8016e039a005b85068016e0d1e005b80d88016e1076005b85168016e0cfe005b83418016e0d0e005b80318016e00f6005b83bc8016e0d16005b80398016e0ec2005b80328016e149a005b83448016e0d0a005b83408016e0dba005b802d802160d7a00858136802160c4a0085816d81d0a00cb01bb0032c03a400cb06930032c2a7400cb07890032c166400c9007d80b1801f600ee007d8033801f60d12007d833b801f60d0a007d834081b7200f70a2d003dc19fc00f70683003dc1a1c00f7006d003dc058c00f7042f003dc10c40d39006f8516801be0cfe006f8341801be0d0e006f834b801be0d1e006f80ee801be0d26006f84cd801be039a006f83de801be0362006f841d801be0a6e006f80dd801be141a006f8348801be0bbe006f8416801be05ae006f819d801be00de007b8027801ee0ef2007b803a801ee1472007b836e801ee0d02007b8342801ee0d12007b803b801ee12fe007b81a7801ee009a007b8512801ee056e007b813a801ee03ea08c8803bc2124149d0075834b801d60d220075834a801d6049600758154801d60bbe00758347801d605ae00758039801d6004200758137801d603c6007582e7801d6004600758440801d6116a0075815d801d6056e00758115801d60bf2007580fe818c200e702e50039c1c8400e7026d0039c18940e85006f8516801be0cfe006f8341801be0d0e006f834b801be0d1e006f80ee801be0d26006f84cd801be039a006f83de801be0362006f841d801be0a6e006f80dd801be141a006f8154801be02da006f8348801be0bbe006f8296801be105a006f8012801be068e006f8034801be0d12006f8342801be0d02006f836e801be00da006f8035828e200db0a750036c1a7400db05f10036c17d400db05f70036c1c4c00db06c90036c0ccc00db0a330036c052c1225006b834b801ae0d22006b834a801ae0496006b82ef801ae0d1e006b819d801ae0672006b80ae801ae0042006b8137801ae03c6006b82e7801ae0046006b8440801ae116a006b815d801ae056e006b8115801ae0d92006b8318801ae03fa0a328034c1e4c00d3069d0034c154c00d30a750034c21241499001b834b8006e0d1e001b80ee8006e0d26001b84cd8006e039a001b83de8006e0362001b841d8006e0a6e001b80dd8006e141a001b81548006e02da001b83488006e0bbe001b82968006e105a001b83b18006e05ae001b81828006e1046001b840f8006e003600698018801a600ce0069833b801a60cf60069833f801a60d0600698343801a600c60069802f801a600ca006983ad801a60db2006982d3801a60cfa006983d0801a610020069848e801a60d02006982c6801a6066e00698342801a60dc200698344801a6060e00698526801a6057600698135801a60c4e08cc802fc00c400bf005f0034c109400d30423034e4019e0f5e006783668019e0ce209c28032c073400cb068f0032c1a4c00cb01b10032c20ec00cb01bb0032c283400cb016d0032c1a4400cb05df0032c1d8c00cb06950032c00e400cb00330032c018c00cb07790032c1d6c00cb08390032c169c00cb080d0032c1ebc00cb07a10032c200400cb091d0032c1b6c00cb058d0032c0cdc00cb067d0032c1b8400cb06810032c0c1c00cb06850032c1a2400cb0a4d0032c0aec00cb026b0032c189c1199006385468018e13ee006381a68018e0296006380ae8018e106e006384898018e069e006381998226a006306910018c1a3c006300310031c058c0cdd006183b9801860f5e006182c081a7200bf068f002fc077400bf0693002fc266c00bf01cd002fc1ef400bf01b1002fc20ec00bf0537002fc06ec00bf0a0d002fc14b400bf0691002fc00dc00bf0223002fc016400bf0575002fc203400bf069d002fc10ac00bf0795002fc00c40cdd005983de801660d1e00598296801660d260059829b8016603ba005984cd80166039a005980d880166037600598506801661076005980128016600b2005f853a8017e0d3a005f83b681d9200b307bd002cc1a3c00b3052d002cc1a4c00b30537002cc077400b3099b002cc073400b301b1002cc06ec00b30a0d002cc20ec00b30025002cc03cc00b300ef002cc03b400b30163002cc057400b309f7002cc1db400b3069d002cc20e400b30557002cc10a400b30819002cc021c00b30157002cc05a400b30997002cc24cc00b30659002cc005400b3002b002cc1ba412c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f819a8023e0bf2008f815b8023e04ea008f80fa82322011b04ef0046c1414011b07030046c1b44011b065f0046c2084011b07b30046c224c011b090f0046c1704011b01e70046c0bf4011b0317045c4021606360085834b802160d1e008580ee802160d26008584cd8021601d60085829b802160a5a008580dd8021603620085803c80216103a008583de80216039a0085840f802160d220085834a80216049600858194802161076008585068021601e6008584168021606560085819c8021602ba008580328021600de00858277802160a0a00858382802160e060085832c8021610420085804380216121e00858394802160a56091e8037c0c6c00df06930037c14dc00df068f0037c14b400df) (ReplayFast.packedGroup 2 0x8d818d802360d2e008d83478023603ba008d8349802361336008d8075802360a6e008d8296802360376008d80d880236103a008d8348802360d2a008d8125802360652008d80e6802360f7a008d841d80236141a008d807380236105a008d81a8802360c86008d80108023604de008d80468023e00de))))
def a15 : List (Nat × Nat) := [(12,0x1abc2020fc07c83c419e0cd064830015c0a204f82400fe07d03501900c204e02080c005e020), (13,0x8083f81f80f9078833c19a0c906002b814407f03e818409c04101800a0040011), (19,0x1d5ce065d00bf05f01e40de068033c19a0c905f02ec14409f04902000fe07d030813807c03c), (24,0x71015c09e03f8184082030017808003e011), (44,0x1d5cd5e1c406002b013c07f03e81900c204101800bc040011), (45,0xeae5d00e205f82f816007c83c419e0cd064828813e07f03e81a80c8061027010405e020), (47,0x1d5cd5e1c407e03c41d00d006002b813c07f03e818408203001780a0040011), (48,0x7572e8028813c01e), (49,0xe046af0bf05f02c00fc07c83a017008003f81f40c205602a00f8076020), (50,0x5d00bf05f01bc0d006783341920be05d828813e09204001fc0fa073030813807c03c), (51,0x5d0051027812401e), (52,0x75735885f810007f03081580a803e), (53,0x35783e41dc0e8068033c19a0c906002a414409f04902400fe06102f81580a804e), (54,0x3ab9abc2fc16007c83c417008003f81f40c205e02b015007c020), (55,0x3880c004001e00e407003501980c805a02b015009004101800a404c012), (57,0x2020f907903c41de0cf06683241520a2), (58,0x8083e41e40f1070037819e0cd06483001520a204f824812004e), (59,0x6b103f81840be054), (61,0x7570bf05801f20f105c02b813c08003f81f40c205602a00f805c020), (62,0xae051027812407f030817c0a802e), (66,0x2e8034019e0cd064830014409f03f81f40f007003501840be04e02080c005e029), (70,0xba00f907b03c81dc0d4068033c19a0c9060028813e07f03e81c80e006a033018409c04101800a404c020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ef0027c1964009f01c30027c0c0c009f030d0027c02ec009f03090446400fe0cee003f80d8800fe0da2003f8385800fe0a0a003f832f800fe0cb2003f83d9800fe010e003f84af828ea005706970015c1a3c005701dd0015c1a4c0057099b0015c0734005707bd0015c06c40057083b0015c14dc005701bb0015c2834005701110015c1a44005705df0015c14b4005707630015c0cec0057002b001fc15d4007f05a7001fc1a74007f07a1001fc2004007f091d001fc17c4007f05f5001fc1c4c007f0667001fc162c007f0583001fc1634007f0157001fc0ccc007f0895001fc04e4007f092d001fc1b84007f030b001fc002c007f0501001fc0c1c0dfd002b8276800ae0d2e002b8349800ae0f7a002b8347800ae03ba002b84cd800ae039a002b840f800ae0d22002b834a800ae0496002b80d8800ae1076002b829b800ae0376002b8506800ae0552002b80b6800ae0bbe002b8416800ae007e002b80158013e0d0e004f83418013e1456004f833f8013e0272004f833d8013e0cee004f801b8013e0d3a004f83098013e0be2004f830b8013e0bea004f82fb8013e0c36004f83bf8013e146a004f83628013e0d4a004f848b8013e0d7a004f80ae81aca006f0581001bc2064006f074d001bc1b44006f0337001bc055c006f0347001bc006c0f65002b834b800ae0d1e002b80ee800ae0d26002b84cd800ae02da002b80e6800ae0a6e002b80dd800ae141a002b801f800ae0d22002b834a800ae0496002b8188800ae0f7a002b80d8800ae1076002b8154800ae0bbe002b8296800ae105a002b8031800ae004a002b801b800ae00da002b81a3800ae0eda002b80ae800ae0d3a002b841c800ae0aae002b840c800ae066e002b80ab800ae02d2002b800a800ae0036002b81fb800ae044603f0800dc179c003701f7000dc1c6c002d001583478005603ba00158349800561336001580798005601de00158076800560a6e001583de80056010e001584cb8005612660015832c80056002a001b80158006e0dd20964800cc1a5c0033068f000cc077400330693000cc266c003301cd000cc1ef4003301b1000cc20ec00330537000cc06ec00330a0d000cc05b4003300f3000cc03ac00330691000cc177c0033052d000cc20b4003302d7000cc0cac00330349000cc0d4400330329000cc006c0033031b000cc0064009f00270027c28b4009f007b0027c01f4009f067f0027c212c009f0a750027c25fc009f06830027c164c009f00b70027c1a1c009f081d0027c018c009f075b0027c1674009f05990027c1964009f091f0027c1e24009f05050027c14ac009f06f90027c208410510027818d8009e0d1e002780ee8009e0d26002784cd8009e039a002783de8009e03620027841d8009e0a6e002780dd8009e141a002780b68009e01e2002780778009e01d6002783488009e0bbe002782968009e105a002783b18009e06920027803c8009e10460027840f8009e0062002784038009e104a0027840e8009e00ce0027833b8009e0cf60027833f8009e0d06002783438009e00c6002783ad8009e004a002780368009e00b2002780e18009e0eda0027818e8009e01760027834e8009e1072002782818009e0b3e0027840c8009e1002002780ab8009e02d2002783948009e0306002783768009e1232002780018253a0033001b000cc0c6c00330697000cc1a3c003301dd000cc1a4c0033099b000cc0734003307bd000cc06c40033083b000cc14dc003301bb000cc28340033016d000cc03cc003300ed000cc03ac003300e5000cc1a44003305df000cc14b40033082d000cc1a54003302d7000cc0c140033024b000cc0064004f0a2d0013c19fc004f06830013c1a1c004f00630013c009c009f004f002dc1de400b70839002dc019400b7084b002dc25fc00b7034f002dc164c00b700b7002dc013400b7081d002dc1d6c00b7005b0047c1664011f06dd0047c1e24011f06810047c2934011f068903424019603ba0065816b801960d26006583de801960d22006582ef8019602da006580dd80196039a0065829b80196141a006583478019603620065841d80196145a0065833f801960d06006583438019600c60065834a80196105a0065812580196004e006583bc801961072006580278019600a600658188801960552006580798019601e2006580768019601d600658072801960fae006580ae8019600ee00658344801960d0a00658340801960dba0065833b8019600ca008f802d8023e0072008f80468023e0eb6008f819e8023e101a008f83908023e1476008f802180082011b07bd0046c1a3c011b07a90046c0204011b09210046c140c011b08930046c26d4011b06f30046c003411a9005b833b8016e0496005b81548016e05ae005b802d802360042008d8172802360e42008d8136802360c4a008d845880236062e008d82e98023610160a3a802dc0d0c00b706d1002dc0aa400b7026f002dc016c011b00b90046c0214011b06210046c09dc011b089f0046c20bc011b02fd0046c0784011b03330046c231413a1008583128021605b6008582ea822c200b701b1002dc204400b70827002dc167400b70a7f002dc196400b70337002dc055c00b7030d002dc1ecc00b705e7038d4009e145a0027833f8009e0d06002783438009e0552002780348009e00da002783448009e0672002780ae8009e0d0a002783408009e0dba0027833b8009e004e005b82f88016e0bea005b82fb8016e146606c8800cc0c6c00330697000cc1a4c003301b1000cc0aa40033068f000cc07740033099b000cc0734003301bb000cc05b4003300eb000cc14dc00330691000cc177c0033052d000cc1ef4003302d7000cc0d2400330351000cc01e400330823000cc207c0033081d000cc006400b70687002dc1a0c00b7067f002dc19ec00b70677002dc016c010b00850046c212c011b0a750046c25fc011b03470046c0d3c011b004d0046c0234011f06130047c185c011f05f50047c17dc011f061b0047c292c011f06a70047c1ae40d69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5df001fc20b4007f075b001fc018c007f0687001fc1a0c007f0a2b001fc19fc007f0139001fc19ec007f0a39001fc00fc009f03390027c25fc009f09170027c0d3c009f03330027c226c009f06650027c189c0c85003f833b800fe0cea003f834b800fe0d26003f83de800fe0d1e003f80ee800fe1336003f80e6800fe103e003f8348800fe0d2a003f8125800fe0362003f841d800fe0a6e003f80dd800fe141a003f8154800fe01e6003f8078800fe01de003f8073800fe0a5a003f8416800fe0ec6003f801b800fe009e003f8425800fe128e003f81a3800fe066e003f80a5800fe02ae003f800d800fe007e005983608270a009f01b10027c0574009f003f0027c1444009f05130027c1d4c009f) (ReplayFast.packedGroup 2 0x27c0aa4009f06670027c1c84009f071f0027c006c009f03f50027c088c07dd003f8496800fe124e003f80028228a0057002b001fc1a5c007f0693001fc1ef4007f068f001fc0774007f099b001fc0734007f081f001fc06c4007f083b001fc14dc007f01bb001fc2834007f016d001fc1a44007f))))
def a16 : List (Nat × Nat) := [(10,0x1c406001fc0f406102d014008203001780b404402000f0070024011), (12,0x4041fc0fc07c83c419e0cd064830015c0a203f81f40c204e02080c0040011), (13,0xee06f03701a00cf06682f81760a204f827412404e), (19,0xe203f81f80f907883a01800ae05102780fe07d030813008203001780a4040011), (21,0x1f80f907883a019e0cd064030014409f03f81f40d4064030813808203001780a0040011), (27,0x2e805f82f80de068033c19a0be05d828813e09204001fc0fa073030813807c03c), (31,0x52028c06803301600ac0500270124088011), (39,0x3e41e20ec07203781b80cf066832017c0bb051027c12404e02400b005001c), (66,0x3e41e20e80728334188085), (70,0x38817e09b04a01fc08003f81e80e406702d01580a804101800a403c011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2780188009e004e005f80338017e0cee005f833d8017e0cfe005f83418017e0d0e005f80318017e00be009783ad8025e0aea009782d38025e0f42009784008025e123a0097804e8025e0b16009782c18025e0b1a009780ab8025e0d12009783708025e00b206a08032c073400cb01dd0032c1ef400cb068f0032c1a4c00cb01b10032c20ec00cb05370032c06ec00cb0a0d0032c05b400cb00ed0032c03ac00cb06910032c177c00cb052d0032c20b400cb07630032c0d2400cb0a2d0032c01ec00cb007d0032c19fc00cb084b0032c29d400cb097f0032c1a0c00cb05930032c02dc00cb06870032c018c00cb0065004bc24a4012f075b004bc169c012f07a1004bc2004012f06fb004bc1634012f0501037040196145a0065833f8019603ba006583de801960d1e006583498019603620065841d801960a6e0065829680196012e0065804f801960b320065834480196123e00658350801960a5609948015c0064005706970015c1a3c005701dd0015c1a4c0057099b0015c0734005707bd0015c06c40057083b0015c14dc005701bb0015c28340057016d0015c0444005700f10015c038c005706910015c177c0057052d0015c1d8c005702d70015c00ac00cb0a2d0032c19fc00cb06830032c1a1c00cb00630032c026c00cb00650050c15c4014305750050c169c014307a10050c20040143091d0050c02740143058b0050c160c0143058d0050c055c014306890050c1b840143005903504026e03ba009b816b8026e0d2e009b83498026e0f7a009b83488026e0bbe009b83478026e1336009b80b68026e0376009b80e68026e0a6e009b85068026e0362009b841d8026e0032009b80158026e145a009b833f8026e0d06009b83438026e00c6009b80768026e105a009b82be8026e012e009b80478026e0ef2009b804f8026e0d12009b83508026e013600a1809c80286067200a1832180286122e00a184bf802860c4e00a1819980286069e089a804fc1a4c013f01dd004fc14dc013f0a0d004fc06c4013f0077004fc212c013f0599004fc1e24013b0a4d004ec2944013b083f03634026e03ba009b834b8026e0d26009b829b8026e0d1e009b84cd8026e01da009b80dd8026e0122009b82bf8026e145a009b833f8026e0d22009b834a8026e0496009b80d88026e0552009b80e68026e01d6009b82968026e105a009b83de8026e0d0a009b83508026e0d02009b80088026e0272009b836e8026e129e009b833b8026e1476009b81808026e0da2009b82f28026e05ba009b804d802761022009d805b80276132a009d818b802760a56009d843080276123a009d81748026201370347004dc166401370099053f40196145a0065833f801960d06006583438019603ba006583de801960d1e006583498019603620065841d801960a6e00658506801960d22006582ef8019600ca009b819c8026e1096009b84bf8026e00da009b82c981d6a00cb0a2d0032c19fc00cb06830032c1a1c00cb06910032c1a5400cb024b0032c0c4400cb01dd0032c1ef400cb068f0032c1a4c00cb01b10032c20ec00cb05370032c283400cb02a90032c177c00cb082d0032c01940137008f004dc1de401370839004dc1d6c013707a9004dc069c01370503004dc20440137063d004dc20dc013706f3004dc0d1c01370077004dc1a2401370685004dc1a8401370681004dc04e4013706dd004dc19dc013706d1004dc026401370911004dc051c013708d5004dc0014013704f9047540266066e009980ab80266003607b2804bc1a4c012f01dd004bc14dc012f0a0d004bc06c4012f0691004bc177c012f082d004bc1a54012f0091004bc0254012f06dd004bc1a04012f0685004bc28fc012f0689004bc04e4012f0077004bc245c012f084b004bc25fc012f0333004bc1664012f034f004bc247c012f034d044d4025614720095851d802560bca0095816e802560b9a009581118025612e20095839182182012308150048c14ac1015008f834e8023e00da008f82f88023e0bea008f82fb8023e02ba008f851981b2200cb08190032c1d3400cb03370032c055c00cb03470032c006c07f5002b8154800ae0d2e002b8347800ae03ba002b8349800ae1336002b80e6800ae0376002b80b6800ae01de002b8075800ae0a6e002b8348800ae0bbe002b8296800ae0f7a002b8195800ae0692002b8411800ae00560065803c80196104a006580328023e14ea008f819c8013a00cb031b0032c06c400cb00790032c207400cb081f0032c20ec00cb0a0d0032c016c00cb06670032c28ac00cb069d0032c1a1c00cb075b00314016e0636005b80d88016e00f2005b840e8016e0022005b84ca8016e1346005b82878016e0a56005b83828016e0e5208008027c0c6c009f06970027c1a3c009f01dd0027c1a4c009f099b0027c03ac009f05370027c14b4009f01bb0027c06c4009f00790027c2074009f08070027c1a44009f06950027c092c009f03110027c0734009f00e30027c20b4009f07bd0027c0cac009f05570027c1604009f05530027c167c009f08190027c1d34009f0a750027c2004009f03370027c055c009f03470027c05a4009f00150027c006c009f07290027c0ffc009f06ed0027c0044009f002f0475400ae0d2e002b8349800ae0f7a002b8347800ae03ba002b84cd800ae039a002b840f800ae0d22002b834a800ae0496002b80d8800ae1076002b829b800ae0376002b8506800ae0552002b8088800ae0a5a002b8416800ae0ec6002b80158013e067a004f82ba8013e0b4e004f84068013e0f42004f84008013e123a004f81a28013e0b16004f82c18013e0b1a004f819b8013e02ae004f83708013e00b2004f83338013e009e005b83218016e0e42005b81688016e107e005b838f8016e0d8e005b83448016e0d42005b833f8016e0cf6005b851c8016e04460a3a802cc140400b306f7002cc0c1c00b30697002cc1a4c00b30537002cc1a3c00b3052d002cc1ef400b30139002cc00fc00b30147002cc1bfc00b304f3002cc13c4129d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x498272801260d3e0049841a801260f7200498344801260d0a00498340801260dba0049833b801260da200498338801260d5600498516801260cfe00498341801260d0e0049839b801260d1e004980ee801260d26004984cd80126039a004980788012601da004980758012601ce0049829b801260d22004982ef801260a5a004983de801260ec60049834a801260056004982718012600be004984fb8012602be004980d4801261076004983f2801260b360049805f80126017a004983dd801260eae004982c7801260b2a004980248012e0096006584e880196058600658539801960f66006584198019613260065804a801960f3e00658487801960a520a60802fc177c00bf0335002fc20dc00bf034f002fc013400bf0643002fc17e400bf02b7002fc09d400bf01f50464400ae0e6e002b841a800ae0d1e002b80ee800ae0d26002b84cd800ae02da002b809c800ae004e002b84fb800ae02be002b809f8245a004f068f0013c0774004f06930013c266c004f01cd0013c03cc004f05370013c1ef4004f01b50013c0574004f08370013c212c004f09470013c164c004f056f0013c1eec004f059d032c4006605520019834b800660d1e001980ee800660d26001984cd80066039a001980dd8006602da00198088800660a6e00198348800660bbe0019829680066105a001983de800660ec60019816b800660656001980d880066141a0019841d800660032002780158009e00ca002784118009e103e) (ReplayFast.packedGroup 0 0x1260736004984168012608ee004983468012609ce))))
def a17 : List (Nat × Nat) := [(12,0x2020fe07e03e41e20cf066830015c0a203f81f40c204e02080c0040011), (19,0x3a01bb43880c003f81900c205b0280104060020), (21,0x740357871018007f03201840a804902080c0040011), (36,0x3880fe07e03e41e20e806783341800ae051027c0fe07c03201840a804101800b8040011), (39,0x3f01bc0d006783341900c0051027c0fe07d03981c00d4061027010406002f014808002200a), (44,0x2900c003901a00cc06102d01580a804e0248110082030010007002a011), (45,0xbe04a01f808003f81f40e4070035019809804901e00ec07003701800bc052011), (47,0x5f81f20f2074033c1920b704f824810007f030816c07c03b), (71,0x3ab9abc2fc16007c83c417008003f81f40e406102b015007c020), (72,0x17c09602000fa06b01e00ec06002d), (74,0xbf00f107403341760b80510248058028), (76,0x16981dc0de068033c19a0be05d828813e09203e81840ba04e), (78,0x35881680ac054), (79,0x1ac438817c07e01fc0fa06b0308158082020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf833f802be0cf600af833b802be147200af804a802be0cea00af803a802be132e00af8321802be057600af8135802be110200af817e802be03ca00af83a3802be03c600af841e802be0d7e00af817f802be0d560784801dc1a3c00770933001dc153c00770551001dc14b4007707bd001dc1a4c0077031b001dc01e4007707c3001dc209400770809001dc201c00770917001dc1c240077003b0057c143c120d00a5834b802960d1e00a580ee802960d2600a584cd80296039a00a580b68029601e200a580778029601da00a580758029601ca00a5829b802960d2200a582ef80296105a00a583de802960d2a00a5816b802960aea00a5805580296014a00af8343802be0d0600af833f802be0cf600af833b802be009200af8057802c60be200b182fa802c60bee00b18389802c6146a00b18199802c6058600b18362802c60f3600b18359802c6140a00b180ae802c6106e00b1804a802c6122e00b1805c802c6010e00b1828d802c6121600b1801e82312015f05770057c19dc015f06d10057c1a5c015f068f0057c0774015f06930057c266c015f01cd0057c03b4015f05370057c1a44015f05df0057c14b4015f082d0057c1ef4015f07630057c1a54015f02d70057c0cec015f03050057c017c015f00ad0057c28e4015f00950057c01d4015f00870057c146c015f09370057c242c015f06430057c1ecc015f03010057c179c015f01f70057c170c015f02cd0465402b60aee00ad82ba802b601de00ad8075802b6063600ad803c802b60a2e00ad8412802b6100e00ad8483802b6134200ad8001802b60b0a00ad837e802b60a0206e08024c15dc009306770024c1b44009306710024c1a4c009305370024c20b4009307bd0024c1a540093068f0024c0774009305510024c057c0093083b0024c1aac009300bd0024c24cc009300490056c0254015b051b0056c265c015b081703cf402ae09da00ab841a802ae0ef2069e8052c15dc014b033d0052c0aa4014b06970052c1a3c014b01dd0052c1a4c014b099b0052c0734014b016d0052c03c4014b00ef0052c03ac014b00e50052c1a44014b05df0052c20b4014b07bd0052c1a54014b02d70052c0c14014b07650052c017c014b07210052c27dc014b015f0052c20ec014b03530052c02f4014b09330052c0124014b00a50055c190c015702bb0055c09ac0157004d0055c22040157082f0055c0bb4015705b70055c0a4c015706210055c0b64015708ab0055c22bc015708a90055c0b34015705bb0055c1c8c015705b3042d402960f7200a58344802960d0a00a58340802960cfa00a582a8802960d2e00a58348802960d2a00a5812580296055200a58349802960d1e00a5816b80296067600a5818280296004200a5803a8029605f600a5836c802960da200a58338802960d5600a583cf80296104a00a5805a80296013600a583d880296154a00a580a0802960f6600a5848980296066e001a804dc0b0c014100498347801260a5a004983de8012600f20049828b801260f860049840480126120e0049801d8245a003f0697000fc1a44003f0695000fc092c003f0019000fc1a34003f02a9000fc1a3c003f01dd000fc1a4c003f099b000fc0734003f016d000fc03b4003f00e5000fc039c003f0537000fc177c003f082d000fc1ef4003f07d7000fc0b5c003f033b000fc28b4003f04e7000fc11dc003f04e5000fc19fc003f069f000fc1a0c003f0835000fc1a1c003f07b9000fc1a24003f0685000fc1a04003f06dd000fc19dc003f06d1000fc007c00930049004dc0cf401370721004dc0194013704e3004dc017c013709f7004dc20ec013700bf004dc02f40137009b0052c025c014b09d10052c0b0c014b01f10052c1c74014b07b30052c20cc014b04dd0052c1794014b02dd0052c1c7c014b00a10052c0084014b06430052c09ac014b06270052c16fc014b082f0052c1774014b02930052c0854115d00a181378028603c20880804dc1a34013704e7004dc13940137069f004dc20d4013707b9004dc1a2401370685004dc1a04013706dd004dc0aa401370697004dc1a44013705df004dc1a54013702d7004dc0c14013704d5004dc025401370075004dc146c01370833004dc190c0137090d004dc242c013703fd004dc09ac01370345004dc0c04013702cd045640196145a0065833f801960d0600658343801960d1a006582738019609ca0065834f80196106a006580ee801960272006580328026e13ee009b80af8026e027e09168032c1a3400cb04e70032c139400cb069f0032c20d400cb07b90032c1a2400cb06850032c1a0400cb06dd0032c19dc00cb04770032c077400cb015d0032c245c00cb09470032c0ccc00cb01470032c053400cb09d10032c0ff400cb01f1038e4007e08ee001f83468007e09ce001f82728007e0d3e001f841a8007e0f72001f83448007e0d0a001f83408007e0dba001f833b8007e0da2001f85168007e0cfe001f83418007e0d0e001f834b8007e0d22001f834a8007e0496001f83478007e03ba001f83498007e1336001f80b68007e01d6001f80728007e01ce001f829b8007e0bbe001f82968007e105a001f819d8007e060a001f81978007e0a92001f83218007e0096001f82718007e00ea001f851c8007e00ca001f804b8007e13a2001f81618007e03e2001f838e8007e0f66001f82858007e11ba001f84aa8007e0602001f800f8026e061a009b826e8026e111a009b83e68026e0ba2073a804bc00341421006583468019609ce00658272801960d3e0065841a801960f7200658344801960d0a00658340801960dba0065833b8019608ee00658348801960ab2006580a980196140a006581fe8019613a200658161829ca0097032f0025c1a34009704e70025c13940097069f0025c20d4009707b90025c1a24009706850025c1a04009706dd0025c19dc009704770025c050c009701390025c2444009703370025c054c009705650025c0ff40097079d0025c179c009701f70025c1c6c009709d10025c07fc0fc5) (ReplayFast.packedGroup 3 0x47804d8011e0ce2004783d88011e0d560047802381e7a007701dd001dc1a5c007707bd001dc1a3c00770691001dc1a4c00770823001dc13b40077099b001dc07340077016d001dc03c4007700ef001dc03ac00770537001dc14b40077082d001dc1a5400770331001dc057c007701a9001dc20ec007707e5001dc02f40077018f001dc24cc0077003b0057c02bc016306130058c17c4016306170058c17dc0163061b0058c292c016306a70058c1ae40d6900af834b802be0d2600af834a802be039a00af8347802be107600af805e802be0a9e00af82a8802be055200af8076802be01ca00af8348802be0bbe00af816b802be067600af8182802be0d3e00af8401802be0e6e00af8343802be0d06))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6130057c17c4015f06170057c17d4015f05f70057c186c015f0a4b0057c1a9c015f06b9035a4011e09da004783ad8011e04960047802f8011e13ee004785298011e0d0e004783dd8011e0d060047834f8011e0cfe004782ab8011e0b02004782d08011e0e9a0047853a8011e0cf60047805d8011e068e0047819c8011e0cee004780108011e0da2) (ReplayFast.packedGroup 1 0x8f04ed0023c1d8c008f06950023c1a4c008f06910023c1a3c008f031b0023c01e4008f0a070023c2094008f08070023c011c015f))))
def a18 : List (Nat × Nat) := [(15,0x4041fc0fc07c83c419e0cd06002b814409f03f818409c04101800b8040011), (29,0xed410107f03e41e20cf06683241800ae051027c0fe064030815c09c04101800bc040011), (35,0x1da838817e09b04b82500fe07c83a01a00cf066832415c0a204f824810007f03501900c205602a013807c03801800bc052011), (36,0xbf01c40bf058026c12e09604a01e20e806682e014407f03281840ae04101800bc040011), (37,0xb004601f80cf06682f81760ae051027c12408003e01840aa04901c00b8040011), (50,0x2c00fc06002e016e0ae04f81fc0f806102a012408203e01800b8040011), (75,0xe046af08c01840b40370148080032011), (77,0x3e41d00d00668324132085), (80,0x3a01b00d00668324132085), (82,0x76a08083e41e20cf06683241800ae051027c0fe065030815009c04101800bc040011), (85,0x1da8e06072), (86,0xa082b80ca05a02b015007c03c01d80e006e03201800bc052011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bd0049c1a3c012706910049c1a4c012708230049c1a540127024b0049c1a340127099b0049c0734012700ef0049c03ac012705370049c14b40127082d0049c0d440127031b0049c01e401270a070049c2094012708070049c011c012706870049c1a0c0127067f0049c19ec012706770049c19d4012700550049c143c012709c30049c1d4c012709530049c0d1c012706bf0049c026c012704c90049c190c004100558381801560e120055841080156000608928023c02ac008f07370023c1da4008f069f03dd400ee0d1a003b82a5800ee0156003b83dc800ee0d12003b8342800ee0d02003b833e800ee0cf2003b82a6800ee01de003b8076800ee01ca003b834b800ee0d26003b829b800ee0d22003b82ef800ee0d1e003b8296800ee105a003b83de800ee0ec6003b834a800ee05ae003b819e800ee0aee003b8369800ee005e003b801d8011e0d0e004783418011e0cfe0047833d8011e012a0047802c8011e0a360816801dc1a340077054b001dc02ac007707b9001dc1a2400770685001dc1a040077067d001dc153400770549001dc0cbc00770697001dc1a4400770695001dc092c007702a9001dc1a4c0077068f001dc0b5c0077033b001dc0c1400770769001dc190c00770721001dc01d400770021001dc1b64007702fb001dc026c007706d1001dc0f1c00770671001dc284400770145001dc1424007706ab001dc0004007708e3001dc1e7c007700b50412400be0b52002f82a6800be01de002f8075800be0a6e002f8296800be0636002f803c800be0a2e002f8412800be100e002f84a9800be120e002f8370800be05fa002f8001800be0a16002f83cf800be0d56002f835f800be0d82002f80f8819aa000b01dd0002c1a5c000b07bd0002c1a3c000b06910002c1a4c000b001f0002c208c000b03110002c0064000b068d0002c266c000b01cd0002c03bc000b05df0002c14b4000b082d0002c1a54000b02d70002c00ec000b00050017c02bc005f002f0023c011c00ab0553002ac06d400ab015d002ac20dc00ab082b002ac02dc00ab0825002ac0154012706870049c1cdc012707650049c1a7c0f75005582aa801561336005580b68015601de00558076801560d0600558515801560cfe0055809c801560cf60055848b80156128e0055802c801560666005580a380156029a005581df8015614e603e88023c0774008f068f0023c1a44008f06930023c1a54008f07bd0023c266c008f0047002ac03cc00ab00ef002ac03b400ab0537002ac20b400ab0a53002ac27dc00ab0687002ac1a0c00ab0a2b002ac19fc00ab0139002ac19ec00ab0095002ac021c00ab0803002ac012400ab069f002ac155c00ab0581002ac168c00ab0059002ac005400ab0055032c401260be2004982fa801260bee0049851a801260d6606c48017c1a3c005f06910017c1a4c005f06950017c1a34005f00470017c0734005f00ef0017c03ac005f00e30017c0c6c005f00790017c281c005f08250017c201c005f00490017c1554005f05530017c20dc005f00b90017c015c005f04a30017c1c04005f07090017c2294005f002f0049c000c13110057809c8015e0022005784ca8015e11d6005782878015e005e072a8024c0c6c009308070024c1a34009300af0024c294c009309f70024c1eec009306870024c1a0c00930a2b0024c19fc009301390024c0044009309950024c19ec009308eb0024c143c009306770024c00bc009306d10024c1e7c009306710024c1aac009305570024c0e7c0d3d004780e68011e02da004782a78011e02be0047841d8011e017a004780058011e0cce004785158011e0d3e004783438011e100607368005c04e40017013f048b400160d1a0005834b800160d1e000580ee800160d26000584cd80016039a000580b68001601e6000580788001601de000580768001601d600058071800160a6e00058416800160f7a0005834a800160d2200058195800160aea000582bb800160156000583dc800160d12000580238001600920005802b800160aaa000580da8001602ba0005841b8001610960005805b80016104a0005802c800160cf60005833f800160d420005809c80016128e000580a6800160ade0005832c80016010e000580498001613220005847580016001600058002802960dca0918802cc14dc00b30677002cc025400b306d1002cc021c00b30997002cc19c400b30933002cc1aac0f3d005782ba8015e0ae2005780888015e01da0057834b8015e0d260057829b8015e0d1e005782968015e105a005783b18015e0d2a005784fb8015e0d0e005783418015e14560057833f8015e0cf60057804a8015e010e0057828d8015e121a0057849b8015e0b16005782c18015e0b120057802c81b82009305770024c1a5c0093068f0024c0774009306930024c266c009300ef0024c03ac009305370024c14b4009307bd0024c1d8c009306910024c0c6c009300790024c145c009300ad0024c2094009308070024c2654009309530024c241c009305550024c06d40093015d0024c0f3c009302fd0024c000c009301f10024c19ac009306eb0024c1004009308a10024c015c0093014d04c54011e03ba004780af8011e00920047833d8011e0cfe004783508011e02720047809f8245a007701dd001dc1a5c007707bd001dc1a3c00770691001dc1a4c00770823001dc13b4007702a9001dc266c007701cd001dc03c4007700ef001dc03ac0077052d001dc20b4007702d7001dc0c14007700a5001dc00ec008f00470058c02bc016300b10059c184c016705f10059c185c016705f50059c17dc0167061b0059c28d401670a4b0059c1a9c016706c50059c1ad4016706b30059c1ae4016701b50415402c6039a00b1834b802c60d2200b182ef802c60d2a00b18349802c60d1e00b1816b802c6067600b1802f802c614a600b184fb802c60d0e00b18341802c60cfe00b1833d802c6147200b1804a802c600ea00b18043802c6067200b18401802c614ea069e8057c13b4015f075b0057c15e40155) (ReplayFast.packedGroup 3 0x32f0049c190c012705a90049c0aa4012703370049c054c012705650049c006c012706e10049c0fcc0127051b0049c0fe4012705e50397400ee03ba003b834b800ee0f7a003b8347800ee0d26003b84cd800ee01de003b80e6800ee003e003b8041800ee000a003b82a6800ee0a96003b82a4800ee0a8e003b8197800ee0d22003b8411800ee0032003b8346800ee09da003b8154800ee105a003b816b800ee0676003b81a4800ee060a003b801d8024e012600b18023802c60d0e00b18341802c60cfe00b1833d802c6147200b18052802c60c2600b1830b802c60bea00b182fb802c60c3600b18513802c60d4e00b1835c81ad2014b0643003a4020e0d1e008380418281a012703290049c1a5c0127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f8349800be1336002f80b6800be01de002f8076800be0a6e002f8296800be105a002f83de800be0ec6002f82bb800be0da6002f8017802d6016600b5833d802d60cfe00b58341802d60d4200b58343802d6016200b583b48024a016705770059c14dc016700950059c01640167051b040b402c6028600b1809c824420127033d0049c1c840127) (ReplayFast.packedGroup 1 0xbe0d1a002f82a5800be0156002f83dc800be0d12002f8342800be0d02002f833e800be0cf2002f82a6800be0d2e002f8348800be0d2a002f8125800be0d1e))))
def a19 : List (Nat × Nat) := [(2,0x4041fc0fc07c83c419e0cd06002b814409f03f81840a804e02080c0040011), (5,0xb002000c205e02b8124040011), (23,0x1f80f1074033c19a0c806002e015c0a204f82000f8065030815409c04101800bc040011), (29,0x4041fc0fc07c83c419e0cd064830015c0a204f81fc0c204e02080c0040011), (35,0xed46af03901a80cc064), (36,0x70207981680ac054), (42,0x9401e00e407003501980c804801800a404c0220090044014004), (43,0x9404400e406a033018409203801800bc052026010004802200a), (44,0x2fc04b82580f107403341760b8051024808203b01b80c005e028011004802200a), (65,0x38817e09703f810007f03380f806002f), (73,0x14107e03c81e20cf06682f81760a204f82480f806503081740aa04e01e00e0064028), (82,0x8083e41e40f1070035019e0cd06483001520a204f824812004e), (87,0x3b51c0c0d4064), (88,0xb002000c205c02a8124040011), (89,0x17e025c12c07883a019a0bb05c028812406502080ec06e03001780a0024011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x181cc8000609b6000182ba800060d1a00018055800060aee000182b9800060ae20001819e80006063e000180e68000601ca0001829680006105a000183de800060fae0001834a800060d220001802f80006010e000184fb80006078e000180af8000603520001841e800060fca0001800380006000200d38377824a2019f07ab0067c08740e3d000d82ba800360d1a000d805580036067a000d80f6800360d2e000d834a800360d22000d81248003605c6000d8154800360d1e000d80ee800360d26000d84cd8003602da000d8075800360a6e000d829680036105a000d83b1800360a2e000d806580036001a00cf81978033e0b5200cf83708033e0a1200cf80178033e067200cf814f8033e053a00cf81428033e050e00cf80648033e0d0e00cf85158033e004200cf813a8033e013600cf81e8817e2019307690064c1efc0193027b0310400360d2e000d8347800360a5a000d80ee800360d26000d84cd8003601d6000d8065800360a2e000d818d800360aea000d8346800360156000d82bb80036067a000d800c8003605c6000d8154800360a6e000d8416800360fae000d83b1800360d2a000d8348800360692000d8064800360d0e000d8341800361456000d833f800360cf6000d833b800361476000d83688003601a2000d8067800360a02000d81cf800360dc2000d8043800360b0a000d81be80036001a09088067c1a5c019f06930067c14dc019f068f0067c0774019f099b0067c03b4019f05170067c205c019f031f0067c0334019d00d1818d803460d1e00d180ee803460d2600d184cd80346039a00d1829b803460d2200d182ef80346105a00d183de80346106e00d1802f80346016e00d183898034612a600d1816181ec2019f05170067c0c6c019f05770067c15d4019f033d0067c03ac019f00e50067c1a5c019f06930067c14dc019f068f0067c14b4019f082d0067c1ef4019f07d70067c1d8c019f06950067c1a44019f00490067c021c019f07b10067c0034019f09510067c254c019f05850067c01fc019f07550370403260d2e00c98347803260a5a00c980ee803260d2600c984cd8032601d600c98065803260a2e00c9818d803260aea00c9834680326015600c982bb803260ae600c982b880326063e00c980e68032601da00c9829b803260f7a00c9834880326019200cf81ce8033e09be00cf840b8033e019a00cf84fb8033e036a00cf80ae8033e106e00cf84258033e016e00cf84948033e100e00cf84838033e000606ee8066c1a5c019b06930066c14dc019b068f0066c0774019b099b0066c03b4019b05170066c205c019b05770066c15cc019b05710066c0734019b00eb0066c14b4019b07bd0066c1a54019b015f0066c06a4019b083b0066c1f94019b00bd0066c24a4019b090d0066c265c019b05830066c1bbc019b000304844032e0a2e00cb80088032e02ea09088064c15d40193068d0064c02ac019307650064c145c0193031b0064c15dc019305730064c15c40193033d0064c0c7c019306970064c1a3c019301dd0064c1a4c0193099b0064c0734019300ed0064c03ac019300e50064c14dc0193052d0064c20b4019307bd0064c1f5c019306950064c1a440193005f0064c27dc019300970064c15440193015f0064c06a40193083b0064c1f94019300bd0064c24a4019300870064c0f2c0193090d0064c265c019308170064c160c019306ef0064c000c1211008780f68021e0492008782ef8021e0136008784ad8021e0042008783218021e0c4e008780268021e0b7e008781168021e0bba0087811a81e9a003302a9000cc0b740f310005834b800160d1e000580ee800160d26000584cd80016039a000580778001601da00058075800160a6e0005829680016105a000583de800160d2a000583488001605ae0005800c800160d1a000580028021e0186008784118021e0062008780418021e0832008781c18021e086e008780338021e0872008780558021e0cee008783dc8021e0cf6008783448021e0cfe008783428021e0d06008783408021e0d0e0087833e8021e008e0087833c8021e067a0087836a8021e0ce2008783558021e00f2008782138021e010e00c98216803260bca072e8043c14dc010f00870064c146c019309970064c24cc0193081703cf4031605ba0032803cc0c6c00f300790062c145c018b08250062c201c018b09070062c000c0f3d00c383468030e039a00c380b68030e01d600c380748030e01ca00c380738030e0d2200c382ef8030e0ec600c3834a8030e0d2600c383478030e086600c385168030e08ee00c382728030e073600c380b18030e13f200c3833f8030e015600c383418030e0f7200c383438030e0d1200c383428030e0d0200c3836e8030e0cee00c383688030e0ce200c383558030e003e00c384fb8030e0f2200c3854f8030e07fa00c381e68030e0b7a00c380178030e007600c3805d8030e09aa00c380608030e09c600c380a182012018306910060c177c0183068f0060c0b0c018301e50060c21f40183022b0060c08bc018308b50060c1764113500bb80b1802ee063600bb805a802ee008e00bb80d9802ee0c7a00bb805c802ee016e00bb8422802ee100e0840805ac0c6c016b0163005ac069c016b0081005ac18f4016b0807005ac02fc016b08410545400ee0b52003b8370800ee0a36003b828b80252005f055f0017c15941225001f83498007e14da0aac8002c0064000b068d0002c1a5c000b068f0002c0774000b06930002c266c000b01cd0002c05b4000b00ef0002c0394000b05370002c1a44000b05df0002c14b4000b07bd0002c1d8c000b06950002c0b5c000b024b0002c007c000b08230002c0014005f054b0017c020c005f003b0017c00bc016b0047005ac1a1c016b0683005ac28ac016b067f005ac050c016b0139005ac02c4016b067b005ac245c016b0153005ac158c016b0565005ac19dc016b0339005ac1e74016b06e1005ac143c016b06d1005ac1ecc016b07b1005ac07dc016b01ff005ac07c40c61) (ReplayFast.packedGroup 3 0x68d0000c0034000300ab0000c136c00030a390000c19ec0003067f0000c1a0c000306870000c0004010f032f0043c190c010f029f0043c0a74010f02850043c0a1c01910001851c800060cf60001833f800060d0600018343800060aea00018346800060156000183dc800060d120001834b800060d1e000180ee800060d26000184cd8000602da000183de800060d22000180008021e0d420087809c8021e000e008784fb8021e02ba008784a38021e122e008780a68021e0666008780a38021e07e60087853980f1a000f015f00054000614720001833d800060cfe00018341800060d0e0001834b800060d260001829b800060d1e000180ee800061336000180768000609a60001828d80006102e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd80d880036141a000d82d380036101a000d841d800360f42000d840080036013a000d82c6800360d12000d8370800360d0a000d8280800360d02000d837d800360cfa000d849480036143e000d840880036016e081c8000c15d40003033d0000c07b4000306970000c1a44000302a90000c0b8c000300cf0000c00640003082d0000c0d240003) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x183478000603ba00018349800061336000180e680006037600018075800060a6e00018296800060f7a000183b1800060692000182b8800060ae6000182ba800060002) (ReplayFast.packedGroup 0 0x60d2e000183488000605520001817180006019e0001800c80006063e))))))
def a20 : List (Nat × Nat) := [(0,0x3f81f80f907883a019e0cd06002bc14409f03f81940c204e02080c0040011), (2,0x10107f03f01f20f106783341800ae05101fc0c204e02080c0040011), (3,0xb002000fe06102b8124040011), (12,0x1e20e8067833415e0ad), (15,0x38817e08f02000fe06102d80f804001f), (23,0x58010006102f0154040015), (29,0x17e02820f107403341760b805102480ca05501e00e0064014), (60,0x55409704a015c06501f00ec07003701800bc052011), (90,0xaa817e094047817608003f819c0c203e01d80e006e030014808003e011), (93,0x1da8d5e5540bf04a023c0bb05b827810007f03901900c203e01d80e006e030014808003e011), (96,0x7101f20e806482a4132094), (97,0x38814107e03e41e20e806682b814409e04902000fe07c03080f807803801800b8040011), (98,0xf106683241760b805682a4144092), (100,0x70235783a81c80da06a033c18e0a2), (101,0x4a00ca04901c00c0052011), (102,0x3f818007f03801940c2057027010406002e01680a4024011), (103,0x3e41e20ee06802dc15e0a9), (104,0x5a60e203e41e20e8067832418009f03f81840b604101800a4048011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85006ec082c0c59000f81e28003e09a2000f85108003e001e00dd84b480376027200dd8368803760f6600dd848b803760672001a8069c0d2c01a7008f038b402060d1e00818348802060d260081834a8020605c6008180f68020600220081800c80206049200818154802060bbe008183eb8020603ba0081819d80206010200d38069803760be200dd830b803760bea00dd8389803760cce00dd819980376112a00dd809c8037603e200dd848b80376046600dd819c80376041600dd832e80a7201a701dd0069c1ef401a7068f0069c1a4c01a701b10069c20ec01a705370069c283401a703110069c1a4401a705df0069c14b401a7082d0069c1a5401a700d10069c189c01a7089b0069c0ccc01a705fb0069c0af401a70a050069c1ec401a700d3006ec145401bb0091006ec035c01bb0687006ec018c01bb00db006ec206401bb0a75006ec055c01bb0339006ec006c074500db834e8036e011a075a806bc1a0c01af0a2b006bc19fc01af0995006bc19ec01af0511006bc19dc0da1008d80ee802360f7a008d8347802361076008d834980236034e008d841b8023201a70a410069c0eac01a703c90069c1b4c01a701390069c245c01a709110069c0ce401a701570069c006c0f59008180ee802060f7a00818347802060d26008180d88020610760081829b80206141a00818154802060d22008182ef80206105a008180268020601a2008181a5802060e260081819980206058600818502802060f360081833b802060cf60081833f802060d06008183438020600c60081804781c5a002302490008c0d3c0023022d0008c08bc0023097f0008c1e9c002303390008c08dc1119000d80008003603da000d834b800360d22000d81548003605c6000d8067800360032000d834a800360492000d818f800360d1e000d80ee800360d26000d84cd80036039a000d8072800360bbe000d8416800360f7a000d834680036010e000d80068004609b60011851c8004609b20011834f8004601a20011833d80046065e0011833f800460d06001183438004600560011826b8004600be0011815d8004604d6001180268004613ee00118417800461102001181168004604f20011817e800460f4e0011841e800460422001181e3800460136062c8006c0aa4001b06970006c1a3c001b01dd0006c1a4c001b099b0006c05b4001b01110006c03ac001b00e50006c1a44001b05df0006c14b4001b082d0006c1f5c001b033b0006c00340023032f0008c0204002300110069c145401a700d10069c17d401a706230069c1c4c01a706670069c225401a709950069c07c401a703190119403460bbe00d1832180346053e00d1814e80346050a00d18143803460bf200d18177803460c0600d1813d80346113600d18312818820023032f0008c1384002304df0008c190c002301430008c04e4002300b10008c004401a3029d0068c158401a30327049240206055200818348802060bbe008184168020600fe008183898020606660081816180206140a03d0803fc190c00ff029f003fc0a7400ff0285003fc09d40bf1000d8346800360622000d834b800360d1e000d80ee800360d26000d84cd80036039a000d80b68003601e6000d80788003601da000d80758003601c6000d829b800360a5a000d83de800360d22000d8006801fe0d0e007f8341801fe0cfe007f833d801fe0cee007f851d801fe0a2a007f840b801fe007a007f8068801fe1456007f809c801fe0022007f84ca801fe11d6007f84a7801fe0a22007f803f80206010200d3805b8034e003a00d384958034e106e00d383738034e0aae00d48068c1a5c01a306930068c14dc01a3068f0068c077401a3099b0068c03b401a305150068c205c01a3068d0068c021c01a303110068c0aa401a301cd0068c03cc01a3082d0068c1ef401a306950068c034401a700490069c034c01af00d5006bc29d401af0339006bc0a7c01af029d006bc008401af0287006bc09dc01af026f006bc02140c4100d5829b80356017a00d580d980356011600d5832c80356126e00d58282803560dea09648069c1a5c01a706930069c14dc01a7082d0069c1ef401a706950069c1a3c01a7057b0069c020401a700af0069c1b4401a709530069c0ce401a707b10069c026c004100d183478034603ba00d1834980346133600d180e680346105a00d183de803460d2200d1802f803460f4600d0805ec021c017b0a53005ec0124017b069f03dd402be0d1e00af8349802be133600af8075802be0a6e00af8296802be0f7a00af80d3802be010200af83f2802be0b1e090e801ec1a4c007b0537001ec1454007b0817001ec1ef4007b0695001ec1a3c007b01dd001ec1544007b054f001ec057c007b083b001ec06cc007b00bd001ec242c007b0997001ec203c007b081b001ec2024007b003d048b400360d1a000d8043800360d1e000d80ee800360d26000d84cd80036039a000d8076800360a6e000d8296800360f7a000d839b800360eca000d8006802be015e00d384fb8034e0aa600d380da8034e02ba00d3841b8034e0d3e00d384a68034e0b2600d380158034e008e00d3826f8034e011600d382cc8034e0a2a090c8057c1a34015f068f0057c0774015f06930057c266c015f01cd0057c05b4015f00eb0057c14dc015f052d0057c1ef4015f054f0057c057c015f01a90057c20ec015f00070057c1a7c015f07e50057c06cc015f04df0057c1eec015f05150057c0204015f058f04874021e0156008782be802ba001b07370006c1a34001b068f0006c0774001b06930006c266c001b01cd0006c05b4001b00f10006c03ac001b00e50006c039c001b05370006c14b4001b082d0006c1ef4001b06950006c1a44001b07650006c017c001b09f70006c025c001b054f0006c057c001b01a90006c20ec001b069f0006c1f94001b01b30006c02fc001b07bb0006c0204001b058f0006c2024001b08930006c20a4001b09170006c14a4001b05150006c00f4001b03cb0006c237c001b02c30006c29cc07f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x18072800060a6e000182ef80006105a000183de8000603da0001800080036001a000f80d88003e141a000f841d8003e0022000f80408003e1472000f833d8003e0cfe000f83418003e0d0e000f80318003e01a6000f80688003e1072000f83138003e009a000f844d8003e0666000f82fe8003e0bf6000f815e8003e001e00dd80488037601ba00df834e8037e00da00df840c8037e067200df80ab8037e003603f0806ec077401bb07bd006ec1a3c01bb0693006ec06c401bb083b006ec14dc01bb0a0d006ec1a5401bb0691006ec092401bb02a9006ec177c01bb082d006ec1f5c01bb0039006ec1d6c01bb08ab006ec0cfc01bb07a9006ec0a1c01bb0289006ec0c2401bb0621006ec08cc01bb) (ReplayFast.packedGroup 2 0x1b06970006c1a3c001b01dd0006c1a4c001b099b0006c0734001b00e90006c1544001b09f90006c033408590001834b800060d22000181548000605c6000180678000600320001834a800060492000183478000603ba00018349800061336000180e6800060376000180b68000601e2000180768000601d6))))
def a21 : List (Nat × Nat) := [(0,0x1fc0fc07c83c41d00cf066830015e0a204f81fc0c204e02080c0040011), (6,0x1fc0fc06002b013c07f03e01c00ca06102b813808203001700a4040011), (8,0x17e07b83b81760b7057827c11c07f03e8104076037), (30,0xe205f82c013609604a00fe064030815c08203001680a4040011), (63,0x3c81dc0d4068033c19a0c904f824811c04e), (67,0x1da8e06064), (70,0xe205f826c12807f01fc0f407203381840a804101800a403c011), (87,0x7101fc0c004001fc0ce05e02080c0052024), (94,0x3b501c80d406603201680ac054), (104,0x1f20f207703a01a80d0067833416e0a204f824811c04e), (105,0x70335785f82c00f907983c417008003f81f40c806102b015007c020), (106,0xed413a09601fc0e406603201680ac05402080f807602d012007802200a), (107,0x6862d384a01900a201c00c0052024), (109,0x1c0c38817e09b04a01fc0f203f81e80e406a03201840a804101800a403c011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1000ec03b4003b00eb000ec03a4003b0349000ec00a4003b0091000ec1454003b0009000ec0074005b01630016c1d44005b001f0016c02bc005b09290016c1c1c005b04ef037d4007603ba001d83de800760d1e001d8349800760362001d841d800760a6e001d8506800760d22001d82ef80076105a001d8033800760cee001d833d800760cfe001d8341800760d0e001d80318007601a600da8004c1454001301dd0004c1a4c001305370004c03b4001301bb0004c024400130a0d0004c0734001300eb0004c0394001300e30004c1a3c0013052d0004c1ef4001307630004c15e40013059f0004c20640013074d0004c29d4001309290004c1b84001301570004c059c001301690004c0c1c00130a050004c263400130009000ec007411b5002980ee800a60f7a00298347800a60d26002980d8800a610760029829b800a6141a00298348800a60bbe00298296800a614760029833d800a60cfe00298341800a60d0e00298031800a601a60029841c800a601be002980b1800a6003e0029853a800a612fe0029805c800a6016e00298422800a60c8e00298403800a60052002d8016803860a0a06fc806fc077401bf07bd006fc1a3c01bf0693006fc06c401bf083b006fc14dc01bf0a0d006fc20b401bf0067006fc10a401bf06db006fc036c01bf067d006fc027c01bf0681006fc1a240d0900bf834b802fe0d1e00bf80ee802fe0d2600bf84cd802fe039a00bf8074802fe0a6e00bf8296802fe105a00bf83de802fe0ec600bf834a802fe0d2200bf8346802fe010e00bf83dc802fe0d1200bf8342802fe0d0200bf833e802fe01be00bf82a6802fe01c200bf8213802fe089e00bf8269802fe0db200bf80b1802fe0da200bf8077802fe0ce200bf828c802fe0d5600bf8420802fe151600bf847c802fe017e00f7805c818f201c3054d0070c0cbc01c301cd0070c05b401c300eb0070c03a401c300e50070c1a4c01c305370070c1a3c01c3052d0070c20b401c307bd0070c1d8c01c306950070c1a4401c301dd0070c038401ef0515007bc03bc01ef0339007bc03d401ef0163007bc02c401ef0439007bc10d401ef00f3007bc0e9c01ef01450502403d60ac600f582b281b8201e7009b0079c192c01e7029f0079c0a7401e702850079c09d40bf100ef80b6803be005e00ef8370803be0ac600ef82ae8244a01c300e70070c1a3401c300870070c1ee401c306890070c1a1401c306810070c19f401c3042d0070c119401c30a3b0070c1b6c01c3067b0070c1b4401c3067f0070c19c401c306830070c1aac01c300bb03434037e0d1a00df80438037e0d1e00df80ee8037e0d2600df84cd8037e039a00df80748037e0f7a00df80078037e01be00e1821380386147200e184fc80386003e00e1833d8038613ee00e1833f803860d0e0682806fc077401bf07bd006fc1a3c01bf0693006fc266c01bf01cd006fc039c01bf068d006fc03ac01bf00e9006fc14b401bf082d006fc038401bd00e7821b8039e02c60a748070c145401c306930070c1a4401c3068f0070c20dc01c3001f0070c02dc01c304390070c265401c300d5021a4037e0d1e00df80ee8037e0d2600df84cd8037e01d600df80768037e01e200df80b68037e039a00df801e8037e0a2a00df80438037e105a00df84fb8037e0d0e00df83418037e0cfe00df833d8037e0cee00df80338037e02c600df80578022a01ab05df006ac0cd401ab0837006ac0d3c01ab00b7006ac013401ab0999006ac17e401ab02fd006ac09d401ab02b7043f4022e0d26008b829b8022e0d1e008b84cd8022e01da008b840b8022e01e6008b83de8022e017a008b806a8022e011600df806e8037e0b32090c8007c10b4001f09f9000740036063e000d834b800360d1e000d80ee800360d26000d84cd80036039a000d80dd800360a6e000d8296800360f7a000d83b1800360ae2000d82b9800360aea000d82bb80036001a00df80d88037e141a00df82d38037e101a00df841d8037e0f4200df84008037e013a00df82c68037e0d1200df83708037e0d0a00df82808037e0d0200df837d8037e0cfa00df84948037e0db600df83368037e02c607ae8006c15d4001b05730006c15c4001b031f0006c1a5c001b068f0006c0774001b06930006c266c001b01cd0006c05b4001b00e90006c14dc001b052d0006c1ef4001b07630006c003401bf0427006fc0e6401bf04d3006fc058c01bf09f9006fc007c01bf051b006fc037401bf0929006fc1bec01bf05a9006fc00bc0dc1000d82ba800360d1a000d8055800360f72000d8344800360d0a000d8340800360cfa000d833c800360aee000d818f800360d2e000d83478003603ba000d8349800361336000d80b68003601da000d8075800360a6e000d829680036105a000d83b1800360a2e000d806580036001a00df82a68037e0b5200df83708037e0a1200df82868037e005e00df819c8037e02c600df82168037e0daa00df821a8037e074e00df840b8037e0ce200df804d8037e0d5600df83258037e0d4600df814480a7a001b000d006fc145c01bf0575006fc1a3401bf00ab006fc15dc01bf0573006fc15c401bf0697006fc1a3c01bf01dd006fc1a4c01bf099b006fc073401bf00ed006fc03ac01bf00e9006fc14dc01bf07bd006fc1a4401bf000f006fc205c01bf0003006fc27dc01bf0687006fc1a0c01bf067f006fc19ec01bf0677006fc1ebc01bf0163006fc037401bf0929006fc1bec01bf0503006fc14140c8d00dd8347803760d2600dd84cd8037601d200dd829b803760a5a00dd83de803760d2a00dd834880376109600dd83f280376017e00dd805c8191a010306950040c1a44010302490040c1a3c0103022d0040c0bb4010307a70040c084c0c41000382bb8000e0ae6000382b88000e0a6e000382968000e03ba000382aa8000e036a000380ae8000e106e000384a68000e016e000384948000e100e000384cc8000e000606ee8007c10b4001f0a3b0007c007c001f067b0007c27dc001f067f0007c1a1c0d05) (ReplayFast.packedGroup 2 0x670016c108c005b06d90016c023c005b067d0016c1d6c005b06810016c069c005b06850016c25fc005b00770344400a6143e0029820f800a60cfa0029800f800a60d020029804e800a60d120684800ec1a5c003b068f000ec0774003b0693000ec266c003b01cd000ec1ef4003b01b1000ec20ec003b0537000ec06ec003b0a0d000ec05b4003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb78048802de005a00b780b1802de0ea200b784bf802de00da00b782c981d6a005b0a390016c19ec005b067f0016c1a0c005b06870016c0774005b01b10016c20ec005b) (ReplayFast.packedGroup 0 0xb7800e802de147200b7833d802de0cfe00b78341802de0d0e00b78031802de0052))))
def a22 : List (Nat × Nat) := [(1,0x17e09402dc15007f03801940c205b027010407c03b01b80c005c02d014808002200a), (4,0x71028207f03e81cc0e0061027010406002e01680a4040011), (6,0x3f81f80f907703a01a00cf066830015e0ac054028813c07f03801940c204e02080c0040011), (7,0x1c0838817e08f03f015809e04001fc0f806102a00f8058020), (14,0xfe07e03e41e20e806002b01500a204f01fc0fa064030813808203001700a4040011), (20,0x7102fc11e05602a013c08003f81840ac05401f00b0050020), (22,0x1c0c2fc16007c83c41700a8051027812407f03e81a80c806102a010407c03b01b80a004001e), (64,0x1c407c83dc1e40ee07202bc14408e), (69,0x1da83880fe06002000fe07203301900bc05a02b01500820300168090040011), (91,0x7102fc17c0b004b023c0fe07e03e41e20e806002e01580a8051027812408003f81f40c806102b015009c04101f00f007603701800b8040011), (95,0x3f81f80f907703a01a00cf066830015e0ac054028813c07f03e01900c204e02080c0040011), (106,0xbf04a01f20f2074034019e0c905b824810007f030816c07c03b01b80c005a029), (110,0x7101fc0c004001fc0dc05e02080c004001f), (115,0x17e07e027810007f03e01cc0c203e), (119,0x28208003081780aa03c01c00c8048020), (121,0x3e41e40ee07403781a80d006783341920af051026412404e), (122,0x5040ba05501e00e0064024)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1458 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1458 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 61, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1458 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<189) : outRef i%2≠0 → outRef i/2<1458 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<189 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<189 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<189 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<189 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<189 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<189 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<189 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<189 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<189 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<189 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<189 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<189 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<189 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<189 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<189 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<189 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<189 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<189 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<189 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<189 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<189 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<189 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 50, newAt (1408+i.val)<189 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1458) : newAt i<189 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7605 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7605 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 61, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<7605 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<189) : outRef i%2=0 → outRef i/2<7605 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2_H1_R2.H2 := by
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
