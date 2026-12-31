import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1c6474c1d0c5a00004593166039b7924e0e09ece0909e5e6932d1e797920d000584cf7057c738799de7709bc91109b490d09a5e6607f1e451cd01561cc873105541e607941e907a02e5078de440e0437b0de814004fc24f0bd02ef0ba42e803280c90320241090023f07b01eb02f8131 else 0x22f88c616c45ab16a85ae16b45a816c05af16a45ac7c1c3720dcc3740ebc3ae0e943a950954227c1830a0c252e60c1d37a7c152e04b593104c19e7b792c0fa03e12e803d52e14b7defb7bcdee97b79eca7ab9ea07a29e6e2dccb832dd4b433e1d0ae3df917d37bc8f32470e15245870d) else (if page < 3 then 0x50f4f8f3e794403e6943c5578f9c50f95787c51e534f44ed23b6d3d63b553d0552d3d53b653d455d9f137b09e977948dd737653693758ddb4dadf087a35e7251894bb7cf8b4c50bd4312d654322d554aa5341f3d28d4a3728f13ce28d94954f28a3b4f354ce4f31f1a7c41e9422fc8c4 else (if page < 4 then 0x5ecdbca6e196fd6de96fc6de5a816989a5b69957ac69817aa69719ec5bc18625e8181a60396815e5579359dd6db4a4d2954a692964a6d2a17d6df0c7a451fe7d41f0b7a9d4df561518e4635199535557b7d51e8279550b442d90bb52b9f4e7ccdf2e7c25ece7a39e7351a946d559cf90 else 0x7559bc07565adb6b75d916a79aa06a8dd7b6a7daa575f5d527545dbd7519d4975c9d45611d40f511d44f5ef9d635eed7ba7579d5d5db976d5db17065c0dd2e4bed2f95aa5d177459ac86b25acd7069a56454d1a246711a56759074421107a430d0c64301b9f5eddbd35ed9bce5ed1bcb))) else (if page < 8 then (if page < 6 then 0x18c8626189062131cc6162bc061418189e418109bb74412d458d55ff57ed5de5765594562157c55bd562554953253d94e453594c652c949e51c53d74dc131948191d13fc4fa33868de03430cc42d6ca3e24888ce1d486f21a485b40ec03110a2021505b00fc72c5c6971bdc006eedbbe else (if page < 7 then 0x27c49e9278c9e227809d927609d5273c9cc27189c527089ba26e49b6265c982260497925c497025b0968257495c2564956255494d253094a24e0937580068d56a0685569068419fd50319f46764ef53b919c13ab19b934c4d246694cf466744e4655414cf581904f4818fc63518d0e88 else 0x34f0d3134bcd2c34a4d1a3464d173458d1331e8c7231c4c69319cc613174c5c3168c563154c533100c3630b0c2b30a4c263078c1d306cc173040c0f3034c0a2bf4aee2bb4aeb2b90ae32b74ad62b4cacc2b2cac82b0cac22afca862a14a8229cca7029bca64298ca5f2970a50293ca4d)) else (if page < 9 then 0x3cf0f373cb4f293c7cf1e3c70f1b3c54f123c44f0f3bd8ef33b94e953a34e863a14e8339ece7a39dce7239c4e6e39a4e683998e653974e59390ce4138f8e32389ce233880d9b3654d943640d8f3634d88361cd8235f0d7b35e0d7435ccd7135c0d6f35acd6a359cd613540d4d3528d3f else (if page < 10 then 0x5040d003380c4186827304e80dc031dfa37e6df9757255a35669599544550754095014fb13eb4fa53dd4ee13b04ebd3aa4ea53a74e893a14e793904e3d3484cf133b4ce53354cd13314ca13244c8d31f44e113744a9119445910c442d051410903240b5028408cf573d38f4d3d1cf46 else 0x2474920534491f533d4cd1d4474e1d3d4a84c4d4a64bb54934bb14911a2067c535067b52bd4a919e9499525149002a80ad02b91c928b8ec845c08b81bc4cc31ba46ed32fd0031bac0ef32ec0ed03b0cb53048c0330086e203786e019185f917945e409b82540924247091023e0568146)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x58ed35976e5e007845b237815dfc77e1dc164dd9a36689a946a5dbf66ecdc6166cd9cf6da99c57345c505a81b5f5a7db5d670968d653193e5a39673526d55057215c4570ce184e2d57755d5317557cd094c5955c55692f15530cc14bc1549551cc7531bcc6e558155d31b554e5529546 else (if page < 13 then 0x56d55b455c9571016410a4d495c157015c273b14187275162717908b58996157e89f9d7e71f967e55f947e49f917e41f8f7e39f8d7e31f8958100424774551234c1886a89d6b64e88ef05b9d84755cda42decb6f238011f75205a66c6965a58fcbab6480cd5479d1e63edc2df3eb99d2 else 0x3ce620da83886c616bc59456993748b803b305c8005cbfd2fecbfa2fe4bf82fdc01517785dd17705cf17385cd175800e00b402c00ac028009c0260090023007801c006c01a00640221b20f673a98da92900c002ffd52751ed4a55070a0154f95545561559550d4cb53293c1178d597)) else (if page < 15 then 0x7e692fe0931661280ca4222edb6c707071c4a4984460f8bb033706a6015d16a285003913357db5031b6e45a4b823e981091694b203ebc6f90cd97e51718ebd5a5d00557b4fa56df459d3ec059c46cd0ad54f4de22f9071821f85b93ef139a30bc34446e84d647a97401be9f982f88106 else (if page < 16 then 0x45d59aa7e7cde906352b80980c9c3da91793ded1b4097d53809d117a01046ea143c9173ae44f5336c0da0160a1114cd16e0d9d0cb58f0f965e5d51d0cdc3502de4b7a64d56523e9d6600d811d35ceca1a71611a60d3037c64841985f78358596493f0a6d5ae5f3c8884f49dac47ed53c else 0x6301760a5019b1a681990a9c6ad0abc17f71e1c7a5ce983466dd7d45ae19d976741a073bd66e625572e5ccd7315e297e66f198965fc9c857205c83535da5808a183360f5b6f0b5d7396bbdc8258dd88360c572c6d39d6e5fa17e76f991d947681435abcb9b070818b01c41b742acc82))) else (if page < 20 then (if page < 18 then 0x1aac50606a417b2de019d133c9642da487c14508a745cc6a914a869746b4fb21aa0ba5052ca2d09d82645cf4ed45b441da398c102362cd653c9cad04f641db076132f539d1eb47a51bc46d49d426f835b0138ba92eb0ba732682cc07241c50b442e205dd1e2478c3313ef4fb93ee8362 else (if page < 19 then 0x1388f4a3cc48f51a9d15156bc32141c0c804c74c4f01f97d55ac83341bdcec628e08d4069d1853688fa44655086036c0d521f409f33ac8fe04a80b72e8c6b74609bb769655375bed78c0118c21464d7305cc9843069421d449c11908801184100223047011a6e81c5b774d66267c9459 else 0x13503226a2518100c417e621c88a0b288852234a17622119047940d605219b106041d31d18262096c195068c88906cc258139c88e3ef96b351e858e2d7d4f976b4dac4f093c33aa0dab507948f458508a3da535451f0d224e601b906e116814204da2c986a42231478528547d1a506f5)) else (if page < 21 then 0x1c9bb1509c1960c7016d0a6993105c19b05ac151727d5a9d4d2cc84097415001280d31a4d5d0053dfa02f9dbfd2f98b746424ab8137059729e91dc45903195a98b98596108046b894054d0ca060ed4753db15352df14793add4123cc93d82c49c772dc1402478030650b4ba150a5188 else (if page < 22 then 0xd48a26461988d60a58396a11a875f180746a58d9e3d753bc04f02a23d651d70214f2100bc2a054ec6454f982da0b4931e64a944602004fc14e0c0522a0b76142c89f01f44c70e145221394b7727ec9c813851df141c50d15644cc13f48a2132c4ca50ec07f6461a7f00d003235f4570 else 0x7e9c4c2130c1bb172850122904f213e8e2a28fd16b227889c14019d361548a038784ff15384fe13e05b513dc1bf645969b)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0xb02031c32d81b9007e015459880c9018a02ec0ec804301ee02840e980ad043a03ac04c8203000600240088007004a00040ea801b01aa014c018895d009e01a400a80490246017c10d8057026e13e408381d101c600bc13b807d0fbe00ec07f813300a202bc117870d006e0444160800b017201fc0d18005 else (if page < 2 then 0xb12073c0c180390c3e035c19f82070342033c1d7818509a600ac08e80bf03d203340168459042e039c00b81eb0286022401a801d02d601dc074809b01ba016c0c08073018601040bf8047021204142ba83fd035e0fc401e812101c20534212806b006602f405980b10296003c092811500ea049c1ba8117 else 0xb2018c014808b0bde01c4026806f))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x80100220088018804301700820200088013001e0220088021808800680880178087006003a008800b007c081022001c016008800d005a00ec051003807c001c065012c021004806d01c8085022002702200880220064009008801a401d02200290118088001002a00a000000ac026 else 0x34088022008800cc0880220088022008800b806101a8088004c04f022005f022008801e8023022008801d806e022003800f8037016c08801c004a00d80030220088012404800280300220088022008802200320220088018002d022008802200880220088021006602200880220088) else (if page < 3 then 0x1640880220088022008802200880220088018c088022008802200880220088022008802200880220088022004e011c0880220088019c08802200880220088005c0880030088022008802200880108045006c05002200710220088010004402200060220088022005700540560220088 else (if page < 4 then 0x220088022008802200880220088022008801a006f0220088022008802200880220035022002500c401401f80880220088022008802200880220088022003c02200880220088014c088022008802200880004077022008802200880220088022008802200880220088022007401f405d else 0x22008802200880044088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880024088022008802200880220088022002f006408801ac08802200880220088022008801e008800b0088))) else (if page < 8 then (if page < 6 then 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200050220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else (if page < 7 then 0x22008802200880220041022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008801e4088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else 0x220054022008802200880220052022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008801d408802200880220088022008802200880220088022008802200880220088022008802200880220088)) else (if page < 9 then 0x22008802200880220088022008802200880220088022008802200880220088022006c022008802200880220088022008802200880220088022008802200880220088022008802200880220088022004d022008802200880220088022008802200880220088022008802200880220088 else (if page < 10 then 0x220088022001602200880220088022008802200880220088022008802200880220088022008801cc08802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else 0x2200880220088022005502200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x220088022008802200880220088020c088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022007f0220088022003f else (if page < 13 then 0x2200880220088022008802200880220088022008802200880220088022008800f40880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008801ec0880220088022008802200880220088022008802200880220088 else 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088)) else (if page < 15 then 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220008022008802200880220088 else (if page < 16 then 0x2200880220088022008802200880220088022008802200880220088003c08802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088))) else (if page < 20 then (if page < 18 then 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else (if page < 19 then 0x2200880220088022008802200880220088022008802200880220088022002002200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088)) else (if page < 21 then 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else (if page < 22 then 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else 0x2200880220039022008802200880220088022008802200880220088022008802200880220088022008802200880220088)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4d816c07601f00e006e03200b5b81dc06e017b701b809c02fc4082031008c101880a40230406202d008c101880bc023bc05e02b007cac21bac07602f015f602f015802f580ec05a02bec05a02b005ca4223a4052027012c9c22f27086e701b80bc04fb80bc04e007ce037014809f7014809c00f7c03e01b00bc742231b08bdb01d806c0176c07601f00ddb00f806c0176c07601d00dfc03a01b005c6422364032017004c5c21b5c06e01900bee01900b801eb807c032017dc03e01900bfc032017003d100880340138804401a009a201100780271008803c0138804401e00d8803c01a009878436780bc02200f9e01f008803ef00f804401f3c02200f003de011007801e7804401e00ba204d0088036680b402200d9a01d0088036d00e804401b3402200d002da0110068017a01100680166804401a00bb402200d005f402200d005c900c804401348064022009c8044012005c8044012007,0xac30a5f0a300a0109d309a509770949091b090508d708aa087c084f0839080b07f507df07b107840756072906fb06e506cf06a106730645061705eb05d505a7059105630536050804db04af04810454042603f903cc03a0038a035c032e030102d302a60278024a021c01ee01c101930166013a010c00df00b300850058002c0000) else (0x1640ae04900ce102c815c033c40c2051008f10288124023840a2049008f10288134023840a204d008d10268124023c40a204f008e1028813c0234409e049008d102781340234f0a0d380dc05e028013c09404600753819c05e028013c09404600753819c06e028013c0940460076781bc09e00fcf02f813c01f9e04f023803f3c09e04b007e781bc0a204fcf02f814409f4d0a0ed026811401b7409a045006ed028813408b34096045006db0278134097490a0e902c812408b64092047022e702b813c08f5c09e049023d1422f45086e2815408a005c5026811400b8a055026811714092045002e28194092045c502a812408b4109dd0426f41097d0425b41094d0423f4108ed0423341088d0018004101f00f007003001050018008002080f807803801050018008002080f00700300107f02080fc03ffc08203f017ff02080fc06f0407e037017ff02080fc0773a05d01e807c03c01d80c80553a05d01e807c03c01d80c80357607b01d806eec0f603b015dd80ec05601b9b01d807c03801b80c804c016,0xc250bf70bc90b9b0b6d0b3f0b110ae30ab50a870a590a2b09fd09e70983091f08bb088c085d082e07ff07d007a1078b075d072f070106d306a5068f06610633060505d705c105ab057c054d051e04ef04c00491047b0465044f04390423040d03f703e103cb03670303029f02710243021501e701b9015500f100c2009300640000)) else (if page < 3 then (0xfe06f033813f881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04ffe071037819f881bc0d602fe206f035813ff81c40de06bb68516da10dfa06d0328137881b409a02dfa07103680b7e81c40da04de206d03280b7881b40ca04dfa0710368197e81b40d604de206d03580b7881b40d604dfa07103681aed2145b4849ed211bb48437881a4092029e206903280a7881a40ca049d206702480a7881a40ce029e20690338126c2141b08466c2111c205d02c81470817c0ba059af8567f817c09e01ffe05f02b813ff817c0b604ffe06102f807ff81840be04fc205f02b807ff81840be057fe06102f816eba159fa05d0268077e81740aa01dfa06102e8077e81840ba04dc205d02a8077e81840ba055c205d02a8137e81740b601dfa05d02d8137e81840ba05bc205d02d8136b2147ac8516b211bc20590248067081640aa019,0xa300a0209d409a60978094a091c08ee08c008920864084e0838080a07dc07ae07800752072406f606c8069a066c063e0628061205fc05e605b8058a055c052e050004d204bc04a6049004620434041e03f003c2039403660338030a02dc02ae0298026a023c020e01e001b201840156012800fa00cc009e00880072005c002e0000) else (if page < 4 then (0xaf05682ac117760af05682af9c16e0af053db82a414e087e705782a414f5e0a9053821edc15e0a9053f0828413e09dbf050827c1374209f04e826f6c17609f04ddd827c13608bdb05d82741377609d04d822eec13e09d04deb82dc13e097b704f825c10f9e0af04f823f3c15e08f045f6833415a08dcd056827411b9a09d04682173415a08d045e6827411a08bc9054822410b920a9044821e040e2061020c081f40c20418103e81c40830207f0308106040fe071020c081fc0fa041bf85c6fe141bf8467f81ec0be03fbe8586fa141be8477e81ec0da05dfa07b03a81b7f81ec0b603bfa07b02d80eff81f40f603bfe07d03d816ff81f40f606bbb85a6ee117bb8437b819c0ae037fe07702b80dff81dc0ce037fe077033815ee2161b8853ee214db88506e2129b88466e2111e206d0348147881bc0da051e206f03681a7f81bc09e02f,0xa2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440042a041403fe03d003ba03a4038e03600332030402d602a8027a024c02360220020a01dc01ae01800152013c0126011000fa00e400ce00b8008a005c002e0000) else (0xf90748394193f20e907382a7e41d20e7064f0837c19e09fe106f835c13fc20df06d833f741aa0cd04ef0837419a09de106e835413bc20dd06a8337741b60cd04ef083741b609de106e836c19bf20e106c8327e41b20d7064fc83841b20d7e10688334193c20d10678327841a20cf066e8833c19a0c9ee06f034019e0ca063023bb81bc0d0067832811c04ecf063823c09f9e0cb063813fac19e0cb045f5836c19e0cbdb066832c1179e0cd065822fac19e0cd065ed833c19a0cbd90648314113a20c906282272418e0c5044eb833c18e087cf064831c10fae0cf064831f5419a0c5022ea832418a045cd064831410bca0cd06483175419a0c9062df82dc15e09fbf05d82bc13f7e0bb05b827efc1760b7057fd02f81780bb05902a81357c0bc05d82c815409a01d7d82ec15603bbb055826c077f60bf05d80efd817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbdc16e09701bfb82dc14e037b7053825c06f620af05682a7ac15e0ab045f582ec15e0abbb05782ac117d60bb05682aeec15a0ab045f582bc15a0ab,0xcf80cc90c9a0c6b0c3c0c0d0bde0baf0b800b510b220af30ac40a950a660a370a0809d909aa097b094c08f608a008710842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f404c504960467041103bb038c035d032e02d80282022c01d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x3c0158070016004ff015007c014004fc0150070014004f3015004c014004fc0126070011fe02780f801e009f8027812607000f7802780e001e009fe02700f801c009f8027012607000e7802700e001c009e4027012604800e714189c5022404103f607bf903cfb81dfd40ebde06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e68137240938e047bf01fde80f6c40635e02fab015d480a69c04f4a0259f00fce80766c037320199700bca80564c027220118f007c680362c0171200987003c28017ec1d60db05dfc83dc1ae0b7f907b839c16fda0eb06682b7e41d20c9054fc83a41ca0a9,0x7a6076a072e06f206b60687064b060f05d30597055b051f04e304cd04b704a1048c04770462044d04380423040e03f903e403cf03ba03a50390037b03660351033c0327031202fd02e802d302be02a90294027f026a02550240022b0216020101ec01d701c201ad01980183016e01590144012f011a00eb00bc008d005e002f0000) else (if page < 7 then (0x1fc0fc04e01f80f801cfe04e01f80e601cfe07802700fc07000e7e03c013807c0380073c01380730380073f81c009c03f0180039f80e004e01f00c001cf007002700e006000e7e033813807c0270073c019c09c0380138039fc0cc04e01f809801cfc06602700f804c00e7803301380700260073f819009c03f0120039f80c804e01f009001cf006402700e004800e6402e813804801d0073f815c09c03f00b8039f80ae04e01f005c01cc8057027009002e00e7f02b013807e0160073f015809c03e00b0039e00ac04e01c005801cc8056027009002c00e7f02a013807e0140073f015009c03e00a0039e00a804e01c005001ccc054027009802800e6402a01380480140073f813807e0118073f013807c0118073c01380700118073f813c09c03f0078039f809e04e01f003c01cfe07e024c0fc07cfe07e01f80f8013fe078024c0fc070fe07801f80e0013fc078024c0f8070fc07801f00e0013fc07001f00c0013f0070024c0e0060f007001c00c0013fc06701f009c013fe066024c0fc04cfc066024c0f804cfc06601f0098013f0066024c0e004cf006601c0098013fe064024c0fc048fc064024c0f8048fc06401f0090013f0064024c0e0048f006401c0090013f005d024c0e003af005d01c0074013f005b024c0e0036fc057024c0f802efc05701f005c013f0057024c0e002ef005701c005c013fe05601f8058013fc05601f0058013f0056024c0e002c,0x107910300ff40fab0f620f260edd0e940e4b0e020db90d700d270cde0c950c4c0c030bba0b710b280adf0a960a4d0a0409bb0972092908e00897084e081207d6079a0751070806cc06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0xf005b02a00e00360147f02b815007e01700a3f015c0a803e00b8051e00ae05401c005c028cc05702a009802e0147f02b015007e01600a3f01580a803e00b0051580a803980b0051e00ac05401c0058028cc05602a009802c0147f03f00fc07c011ff03c00fc070011fe03c00f8070011fe03800f8060011f803800e0060011f803380e004e011ff03300fc04c011fe03300f804c011f803300e004c011ff03200fc048011fe03200f8048011f803200e0048011f802e80e003a011f802d80e0036011ff02b80fc02e011fe02b80f802e011f802b80e002e011e602b809802e011ff02b00fc02c011fe02b00f802c011f802b00e002c011e402b009002c011ff02a00fc028011fe02a00f8028011f802a00e0028011e602a0098028011ff03f013c07e03e007bf81e009e03f01c003df80f004f01f00e001ef004f01cc0e001efe07002780fc06000f7e038013c07c030007bc01c009e038018003df80ce04f01f009c01ef006702780e004e00f7f033013c07e026007bf019809e03e013003de00cc04f01c009801efe06402780fc04800f7e032013c07c024007bc019009e038012003dfc0ae04f01f805c01efc05702780f802e00f7802b813c070017007bf815809e03f00b003d5809e03980b003de00ac04f01c005801efe05402780fc02800f7e02a013c07c014007bc015009e03800a003d980a804f013005001efe04f01f804601efc04f01f004601ef004f01c004601e,0x10a01057100e0fc50f7c0f330eea0ea10e650e1c0dd30d970d5b0d1f0ce30ca70c6b0c2f0bf30bb70b7b0b3f0b030ac70a8b0a4f0a1309d7099b095f092308e708ab086f083307f707bb0772072906e006a4065b061205c90580053704ee04a5045c041303ca0381033802ef02a6025d022101d8018f014600fd00b40078003c0000))) else (if page < 9 then (0xfc07002b80f806001778038015c07003000bbf819c0ae03f013805de00ce05701c009c02efe06602b80fc04c0177e033015c07c02600bb3015c07302600bbc01980ae038013005df80c805701f009002ef006402b80e004801770032015c06002400bb301900ae026012005de00ba05701c007402ecc05d02b809803a0177802d815c07001b00bbf81f80ac03f01f0059fc0ac03f01cc059fc0f005601f80e002cfc07802b00f80700167802b00e60700167f038015807e03000b3f01c00ac03e0180059e00e005601c00c002cfe06702b00fc04e0167e033815807c02700b3c019c0ac0380138059fc0cc05601f809802cfc06602b00f804c0166602b00e604c01678033015807002600b3f81900ac03f0120059e00c805601c009002cfc05d02b00f803a0167802e815807001d00b3301740ac02600e8059e00b605601c006c02cfe05702b00fc02e0167802b815807001700b33015c0ac02600b8059fc0fc05401f80f8028fe05401f80e6028fc05401f00e6028fe07802a00fc0700147e03c015007c03800a3c015007303800a3f81c00a803f0180051f80e005401f00c0028f007002a00e00600147f033815007e02700a3f019c0a803e0138051e00ce05401c009c028fe06602a00fc04c0147e033015007c02600a33015007302600a3c01980a80380130051c00cc0540180098028fe06402a00fc0480147e032015007c02400a3c01900a80380120051980c80540130090028fc05d02a00f803a0147802e815007001d00a3301740a802600e8051f80b605401f006c028,0x11d8118f114610fd10b4106b10220fe60f9d0f540f0b0ec20e790e300de70d9e0d550d190cd00c870c4b0c020bb90b700b270ade0a950a4c0a0309c7097e093508ec08a3085a081107c8077f073606ed06a40668062c05e3059a055e051504cc0483043a03f103a8035f031602da0291024801ff01b6016d012400db009200490000) else (if page < 10 then (0x2e00f003c5006801650068016500480163009c600bb003cc00b6005e8072ddd86d9d846affe07e01f80f8073fe07e03c00fc07c0387f03c00fc0730387e03c00f80730387f03f01c007e03e0183f01c007c0398183f81e00e003f01c00c1f80f007001f00e0060fe07803380fc0700277e03c019c07c038013bc019c073038013bc01c00ce038018009dfc0fc06601f80f804cfe06601f80e604cfc06601f00e604cfe07803300fc0700267e03c019807c0380133c01980730380133f81c00cc03f0180099f80e006601f00c004cf007003300e00600266703300e604e0267803381980700270133f81f80c803f01f0091fc0f006401f80e0048fc07803200f80700247803200e60700247f038019007e0300123f01c00c803e0180091e00e006401c00c0048f006703200e004e0247f033019007e0260123f01980c803e0130091e00cc06401c0098048fe07802e80fc07001d7e03c017407c03800ebc01c00ba0380180075f80cc05d01f009803af006602e80e004c01d78032017407002400eb801900ba0300120075f80f005b01f00e0036f007002d80e006001b7f033016c07e02600dbc01980b6038013006dfc0c805b01f8090036f006402d80e004801b7f03f015c07e03e00bbf815c07e03980bbf015c07c03980bbf81e00ae03f01c005df80f005701f00e002e,0xf5a0f3b0f1a0efa0eda0ec70eb40ea30e910e800e680e500e380dfc0db30d770d3b0cf20cb60c6d0c240bdb0b920b560b0d0ac40a880a4c0a0309ba097e093508ec08a30867081e07d5078c0743070706be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01e5019c0153010a00ce009200490000) else (0x5b025806ef816c037ec0be05bba05b00dfb02e816ef81740b7dc0ae017ae04700bd902b805fb81640af640ae047be05902bdd02a8117a81640ab640aa045ba05902af3009db009f302dd7009f302bdb02bd5009f302adb02ad702ad100c8054026012008a004a203100c805402401140094406201900a804c0228013e810407b0407a01d8203d016c101e80ee080e4033d402bd404b28057d00afa025ea033cc02b9404a005ca02d012da025002d2025002da029012d60239c0472808ea806402b900a8017a01900ae6013d804ee013a804eb00d802eb007802e5803401758034017b006802fc01a00b9c02e0079c01e007,0x78b076a07490728070706e606c506a4068306620641062005ff05de05bd059c057b05670553053f052b0517050304ef04db04c704b3045c040503ae038d036c034b032a030902f502e102ce02bb02a8029402810260023f021f01ff01df01cc01b901a601850166014701340122011000fe00de00be009d007d005e004000200000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x1440920450218109c50268127e41ea0d5f907a8397bc1da0ebf207503981c80a2eb073f583979c1cbee0df06bf903681ac0d40496d824f5c1277a0ad04ede82ec13b7a0bb056fc82e4153f20b905bfa02f01700b20520253d412bea0a5a504afa82f6ec16e0b3ad0528217941520a5a90528216b41520a5d504e82567412a0859b049cb824f1412a085950448217e81d40abf40ea065f6073ee073ea073de06b015ef035812fd81b40d7bc0da06bde067023f7037819f4819c04fa40ce047ee069033ef034819f6819408bd40da065d2065012e90328117a81a40cbb40d2065e6023d6023ce023e6067d6067ca023e6065d6065ce065,0x7ad0771074e072c070a06e806ac06970682066d064b060f05fa05e505c305a1057f055d053b04f204dd04c804b3049e047c045a0438041603f403d203b0039b0386036403420321030002ec02d802c402a3028202610240021f01fe01dd01bc019b017a01590138011700f600d500b400a0008c007800640050003c002800140000) else (if page < 13 then (0x1d58e820f003872f07801c3a01c5c1d406ae7c71507501aaaa022810800a0025540450218014006d1065d0640123b51d041e4072ed073f07901cbab83c80e5c506703038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9cf8e2fc50ddbc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698affda41fc0fc03f01f2aa02181080060025f810007f03d01d809e03ea002000e204101f00f0070020008df023807f03e818407602000e806a2007103080a40400110070022000e106f036c1b00d004ec001f80e106f03681b00d40680333e41e40e106d03641253a03d00f807803b015006a20090028008003a011007002c011c507283378a0e5064d4024c05140060020008203e0180082800c0040010407803801780823c05902b80f804001f00d5180cc056024011c00dc506683270010007103601a009a04101f00f0070011f2077839019e0af0516782bc1440920478212ec14409f04d82181096004001840bc05c0280083c81be0d4067827c1252e03700f806002f015009afc07f03d01d80e206e03080fafc08003f81e80ec05e01f5c010007103601a00a0030a601b00a004d02501100197004001c40dc06c0278134061bc0be050027c134096,0xe790e470e220df00dbe0d7f0d400d0e0cdc0caa0c850c620c3f0c290c130bfd0be70bc20b9d0b850b6d0b550b3d0b250b0d0af50add0ac50aad0a950a7d0a650a4d0a0e09cf097809070896083207db076a072106ca06590636061305f1059a053604df0495047203e8039f0356030d02b6026d021601b2015b010400ad00490000) else (0x3901c40d4069014808802400a0030012d807003681a80c804c0164b815c07103580f8076030017803afc0b704001fc0f403e01b807c02e00ff2076839819a0ad0516682b4144092046821bb817c0af05682a414409204702137019a0bc04e826810b7007802000e206e0280124082029a0030010007f02080f006e020b803c010007d03881a00a0041016f203501980c805a02b0150044012e406a033019004401200500180097703901a80cc0640115b40e406a03301900456903901a80cc06401157c0e406a03301900455d03901a80cc0640115640e406a0330190045c80b405602a008802400a0030012da07202d01580a8012b481c80b405602a004abe07202d01580a80128b81c80b405602a004a1e07202d01580a80128681c80b405602a004a8a07202d01580a8012a403200b005002501100480140060025ec04401200500180097701100480140060025bc04401200500180095f0110048014006002574044012005001800959011004801400600252c044012005001800947011004801400600249c04401200500180091b011004801400600245c04401200500180090f011004801400600243404401200500180094501100480140060025040e803c01c00c8048014c6c5f905700bafd174415802cbf45d105400a2e9169c14409e011007ae916a4144022ba05a7051008b811bb41c0060db46af06b03500ac054db06c306b015b581a1c19c04eb5057f04e0073971c0c1cc0e40330193a01c541d40e6035019b9f1c541cc066e58717073019b8b1bb41c8064e046d906d016b761b0c1b405ad606870660132bf1554124012ed473f07903c00e4070,0x12de1262120b119a111c10d3108a101a0fd10f600efc0e8b0e1c0dad0d630d190ccf0c850c3b0bf10b820b380aee0aa40a5a0a1009c6097c08ff08b5086b082107d7078d074306f906af0665061b05d10587053d04f3049c046a0438040603ba03880356032402d802a60274024201f601aa01780146011400e200b0007e004c0000))) else (if page < 15 then (0x3811ac7880c5022f1023c03e010007c03200e005f903901bc0d0067832818c0af051024810969813801cba00a204f008803dc00c004001840bc05c028010407c03c00cf683941700b0054829b3817e0b7057f102fc13607f02000fe07a033810402dc40bf03f80fe07d02c815c083dc0be05802bc15408eee05f02bc1540a60477003781800be04f827013409804b00838813602f815c0820268c02600b005701c00dc04001900a7202d015006e02200c805c014004be03f010007d03a01840b603c01ddf023809c04001f40b603c01d808003b5500140060024600c204901c0064028011dc05e028013a09a04677037819e0cd063023809d9e0be05802bc1540a6be03f010007d03601840b603c01dd0018007102080f807803801078030010007103701b00a004101f00f0070030aa8085005001a800c005d820008203e01d80e00237e08f03f81760b704001fc0e204f01d80dc04001fb802000fe071036013c09a030be046013008003e81e80aa03c01c00800320168f02780bc04101b808003e0190075e02c015a0aa0520232fc0fe04001fc0fa07203701900bc05401f00dc044012b802000e206e027813406002ddc05e028013a09a042f10067fc0f907b03c01d00e006c030017008003c50018008002080f80760380187903a81c80b7054829ee008003881b80d604d0180046e008003881b80d004d0185c0100071034019409a030008df010007d03a01b00b803cbf02000fe07a038819c07c037eac70303501980c92c038819407803001680abf01c80de06a033019009c02e0114d80de06701f00e006e03200b71023c05e020807c034019e406002e81680ac05402600700257004001d40e206e03280c2b807c03001740b40540264b80dc03e01800bc047c40a082b80f6030017808003e00ebe02000fa07a03881940792808c02a013003801800a404c02000c80580237e04001fc0e606e01f6482a41440920450226300f907b03a017009803c01d407002000c805b761abfc01c80d406903301900900280117203501980520250110048014006,0x17a2178a17671703167916541615158b154215131495143113e8139f132212d8126711f81187110910d7108010370fe10f980f270ec30e2c0dfa0d890ce40c800be80b770b2e0a7c0a1809cf09b9092f08cb0882081e07c70763070c06a80669061205a3053f04e80479042203cb0381031002b9022101d7018e00f600de006f0000) else (if page < 16 then (0x2fc08003f81d80c205b01f00ef58824fa01c0e5c0ae038819c07c03701800bc0551004801c40c2030010004401c008e2024c0832e05700f8076030017809802200b9601c40d603c01d80c005a024fe05b82000fe06b02080f807603701800befc0fe04001fc0ec06e03580f80777e04001fc0fa06701f00ec06e02fbe02000fa07302e00f25803c01d80c005a024008802ff812607e03501980c93a09601e807c03c01d80c005a024005df81fc08003f81f40ec06e01f00ee5807d03c01c80d2066032012007803b01800b404802200900180094105d82000fa07102080ec05a015c004001b008203e01e00e005a02000e80680237c09602ec10007d03880f0076030016806f8814104001f40ca03c01800b63009802c015c06e0290100064023c409b01640ae0410134a015003801800a404c011002f102fc13607f02000fe07a03381680a804100c80280097c08e03f017609c04001f40b803c01d809404001db002000fe06102c012404001f008df01f808003f81f40e806c01e00ee820fe05d82dc15c08003f81b807c03b01b80c005e00ee282dc06f5f812408a0430213a01bb40e206f03200bf281760ad04e82381170007c83c81c20de068033414009203047813c05702780f804001f00c803b0015c08003881b80ce05002080f805e0200077f03000fe071037019c0bc05002080f8060020fe07803000fe07103701ac0bc05002080f8060020f2070837c1a80cf0497903b81c80be05802bc1520a20490238109fc0c004001fc0ec06e02f010407c03c01c00c3c81a80cf05f028814009f04e8248109800ae04001b808203e01e00e006002f015003a000fe07d03701b00bc05b02680fbe41d00e1067832418c088b003800fa07103081600a002000ef10167c505d80ef0008203e01e00e006002f015009804000eaa8110048014009e045018008002200ff2070837c1a809f049554088024010805002781140600200088023d41b80a004e82330015c080037010407c03c01c00c005e02600767828813e0920478213801b80c005d8274130094048023004001cc0048014008203e01e00e005202000c8044019c507803301900930387e033017809d0498233000e804101f00f0070032018009003a019e2819409bc08d5e0da06b03538804101ff4037681a80cc064,0x1a3e19da19c219aa193918c818a5183417d0174616d51664161a15b6156d14ef147e13a51334129d121211ae113d10f3108f0fdd0f380ec70e560da40d810d420cf60cad0c2f0bbe0b270a9009ec09a3091908820805076e06fe06a80637062105fe057404f404ab041e03e2034b0302027801e10197014e00c400a10062003f0000) else (0x11002800c0040011007002220030010004401c00c0044400a0030010004401c00c8c016007002000c80500111802c00e004001900b005230038010006402c01400447007802000e806802800c8e017007802000e80680291c02e00f004001d00a003220050018008002200c0047c83d81ca0d806482e2000f907b03d01920b8e806c03341920c60447082f813e09a04b023bd01b80d806a8310129b80bc04e826812808cce057024011e08a0437b03781b00d7063025a000e106f03701b00d08c016004001900b0022020fe07e03c01c00c0c40520250118088042f803001620ae0540243a01700a90530290111d00b805802a414c088e805c02c01520a40446502a813408e046022fb01600ad0550290119f40ee07603ac1940aaf006002c415c0ac0487603701a00cd0650232000f907b03d01b00b8f907b03d01d00d805c4001f20f607403601717c04001f40f406c02e7d03781b80db065026a9406a02d013009600ade05f027c1340960477702c015e0aa053023bb817c0b005782a814d2c03600c005a02a0067403601a00c90620223841bc0dc06c03401410007c83d01d00d805c64026012008904302130014209e04e0260121bc0a004f826812c08eb805802a414c0a40447402e01600a90530293f01e00ed0750390199d80bc05802b414808cec05e02b41540a40467e03c01da0e406602b3ab1c0c2fc0fe04001fc0fa069032017809e03ebf03f810007f03e81ac0bc04f01f460130025010006401e007e2832410bc404001fc0f406e02f01040411803a8160040019004440120050016808002200e00455400f804401e0048c01840ae03701000640117e04001fc0f406102b80f806fc0c1e4023,0x1369131212bb1264120d11b6115f110810b1105a10030fba0f700f270ede0e950e4c0e030dba0d700d260cdc0c930c4a0c010bb80b6f0b260add0a940a4b0a0209b8096f092508db0892084807ff07b6076d072306da0691064705fe05b5056c052304da0491044803ff03b6031c02ab0254023101cd0183011f00e0008900250000)))) else (if page < 20 then (if page < 18 then (0x2000fe05c02080e006e0300100074034014c0054010407c03c01800a404c02400c80465011805b82a00d003701800a404001900460014008203e01e00e006002000880300118008003081780b805002080f8060020c004c010407c030010007403201600440010407c03c01c00b403a01a00a0047b01b80bb05802b413a08c01d80b00397408003d010407803b01b80c00540208f017807c037010007c0340198f01fc09e03e010007c034011b002000c205e0278124040019bf01fc0ec06e02d813c07c03b8c01a409204501c008003201496010405a02a01200740231802480e004001900b0052f808003e81e80aa04501e5c010007103601a009e0308c01840ae03701000640296004001840b80570280082300370100064028011003df010007d03a016c07601d9701b807c03001780980171c02e00f004001d00a002fe41ce0d8068033c192088be01f40f4074038818405b9e0c9053025811c088043d200d00580280124088008b601f00da06a03201300590e02700b803c00f005001ad007803801a40cc0640145a00f00690330190090028b701f80de06a033013805d5e030017c0b4056027007abc07e030017c0b40560275200d0058028012408c008a401a00a004902301100115803c01800b205602a0122fc08003f81e80ec06e02f5f810007f03d01d80dc03ebf02000fe07a034819c07d7c04001f40f407403600f2f808003e81e80e805c01e5700f806002e81680a801cae01800ba05a02a01300392e03700f806002f013003a1804c016007001a00a00258010006102f01600a0020b002000c205e02e01600416004001840b805802800825806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112801c00c005202601200225806c01e00c005a0240065300d805c028013409400c88014004001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc05400e,0x178a1700167615eb156114e4146713ea136d12f0128c122811c4116010fc10a5104e0ff70fa00f490ef20e9b0e440ded0d960d400ce90c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 19 then (0xe2030008203e018007c03a019008f4107903c015c0700176b006702b809c02ee284e80f403e01e00ec06e01a8c02600be05701c00dc04001900a5d82dc15e0ad04980ead383c012607088024009e04902080a40400110075f02dc15e0a904980dabf0248047c507801c00d40660320130091c507801c0098048011d5408f00f806e01f00d0064022004e105e027413409404671419a085e2047808202000f806803200e8c02600b004100e806402d7c04001f40f406501e00b6f80fc04001f40f405500ec700fa05501e008003a01a8c016006e02000f80640117c04001f40d805b02680efe41920a90530290110028a0030010004101d80dc0617c04001f40e807103580efd81ce0be05b82c81520369600f006002d015004400b1c01e008003a01a00880163c04f02080dc03e01a00cd140c802c0140094044004b881d80dc068033811804d4103d01780b805b025006a82046013005801c008003d0408802400a0030010005b001fc0e206102c013c0411c03e816c07602000e8052fc07f03e81d80bc04101dc001f20f406c0324153f40e106d833c19a09afc04981f00d40660327402e01600a9052021ef015e0ad054823011755009e01100780240092c03600f006002d011df00fe07d0388194077ce0b805802a4148088e706482dc1520a40447702f815e0aa054823a3005802080740320088d00e803c01c00d802af407c03d81a80b403a9300d805c028013801a3405a01d007803600a8b015806c01e00b801aec07803b81980ac0369501a805c02c015802a4c06601b00b804e00693019805c028013801bb01760af05682a7f81ee0e606b02dbf81f80fb075036b5013809804a82132018e0a704bf1019e04f,0x138c131b12cf1290122c11bb1172114010cf108610610ffd0fb30f400ef70ed40e700e190dc20d6b0d140cbd0c660c100bb90b620b0c0ab50a5e0a0709b00959090208ab085407fd07a6074f070506bc0673062a05e10595054b050104b8046f042603dc0392034802fe02b4026a022001d6018c0142010600ca008e005200230000) else (0x11c03e813407802000e80500234104001c40dc0500248114060020008803bf81f80f0070837819e0cd060028013b7e04001fc0fa06e02f01040775806c02200f005c01400600244009e03001000440180088003841bc0d8067832418009e04c02438817c08e027010007d036018408201d00cf1028208003e818404001d00647013806102d80ec04001d00cc600c205501b808003e019e203f018009c04001f40aa0410100076000e106f03601a00c004f02601217c04001fc0fa06c02e00eefc08003f81cc0bc03ec0028012408203e01e00e006002000e804400bc409b01d8082029007801f841b60bb05002741291c070830017c09f04c023808203e01e00c004001d00c803001128038819407003001480238814104001fc0dc030017805f8814107f02b810007f03880f806002f008802e3803c01d808003a019008802f8811e08c04401c209d02080c005e01f00c8044011c0838817e09704701800ae04c02000fe07603881580a8041018008003a0190045f823807f03b01c40b604101f00ec03a019e2050415006801800a404001900447007802000e8068028011005f102fc12808f046015009804001fc0f006002c8120060029011008003e019008f1023c07f02d808003e019d5c170067032015c08003881a0061ab838a085dd805a02b0152fc03b01780ad046010406202c008e3406002b815806c02080ec07002401074007001a80cc0640306ec06d03581a97e01d00e705c02dc1600ad01468906601335703300997e015802cbf00a80146ae067013b6103500a997017403ac680b601b63405700bb430320091ac41ac0d402b0152fd02b015002c0146b0067033009c04cdd8118030816806e02000c8023811abc23006102d00dc0400190045f010007f03e81840aa03c01df1025011802c0104052019008f101000580248104032016008f102fc11e04001fc0ae02000fe002000b004101e00dc03e01900a4600b005501b808003e019e046af02d01580a9c08d860d502d015b811abc1ae05a02a6ec009c600b00370100074032016,0x178517211696161915b5155314fc147e13f3138f132b12d4125611e5118e114410ad1056100d0f410eea0e860dee0d8a0ce50be30b580ae70a830983092c08b90894086207ef076f072306f1068b06660641061c05f705d205ad05880563053e051904da049b045c03f60383031f02bb025701f30183012c00ed00ae006f00570000))) else (if page < 21 then (0xaa802f008803c009f20ee074039c19e0c905b82a75783800fe06002f815009f55038812c08c0160078030016808003201100444009e049018008003201100755408c01600700370100064014008b004f01800a404001900a00440190007c83c81d00e106f03601a80d006682dc1254009e03b01000740280110058023341760a004f8274129e80dc06c035419a085aaa0fe070028812407e0305a82aa83f813809203f0073e41aa0cd0648276aa83f81900a204901f8091da8d5e02388014009e030016808002200b88013c092030010004400f5502580e805c02a407803b01800b404e011004801220050018008002200e002f02357804f811abc0e710028013c060029010004400fda8e07ac0aaa0fe067028812407e027008be41d80e807283341920adaaa0fe064028812407e024008a800c003f81040780380180083e41e40e106f03681a80c605b8258125fc0cf06002bc14408f042010403d1e02f013c07c02000f8058023c40a083f815c08003f813c07c03001780472f03e41e40eb06a02f815c0ad0510248074036017007afc08003f81cc09e03ebe03f010007f03e819408a03c01de00260120058028012408203e01800800320110077603141780ad0550216fc16008003e41d00b804001fc0f406102f014007c020af051027c12408f0427c835c17c0bb05b827c06dc0c2f80f2077039019e0cd05d82bc10007f03e81d00b804501e65c07f03f01e40d406782f815e0a204f821007403601100738183900e406a03301928205d02a80f00700320127101f20f707903b81c80af051023bb501c80d406603201680ac054e205f825c0fe04001fc0ce03e01800bfb51abc0e406a0330193a01bb43880c003f81900c205b0280104060020d6205a02b0152f812c04001f40d603c01d80c005bdc0de06e034019e0cd05f02ec14409f04e824809d5c0a204f02480fe06102f815005dabc1f20ee074034019e0cd06483001520a204f824812007f030817c0ac0540275d0051027812401ef907b03a01aa0c905c75735785f80fe07a03701840ac05402080f80780380180083b81bc0d006783341920be05d828813e092042013b811abc2fc08003f81f40dc05e02c815007d7c04001f40e804d02280f001bc08d5e07f02f815009f6004001fc0fa061028013c09a020e046af030817c0a804fbe03f010007f03e81d009a03b,0x1aec1aad1a4a19f1195718f3188018111779170a16c11678161f15c6158a1531150c14a8145113aa1353132e130912a5128d121a11c4115e10fa107d100d0fa90f1e0e6a0e200daf0d0b0cc20c100bc70b710aa309e20996093f08ce086807ea079e070406d2066105bd054d044b040c03c30302025e01d1016d012100b000640000) else (if page < 22 then (0x1c08d5e11104001b80c205e02a014009e04d022808001dabc3880f203f81f40c205a02b00e004601dbe01fc0fa06c0308134077c20de06e033017c0bc056027c13a09a0487903841a80be05d827c13a09204770837817c09f04e826811dc20cf05f02ec15e09f04ec001c20d8068033c13e09de105d82bc14409f04e824811e08caa804f008803c0090007c83a01c20d505c0276aa83f81500a203f00a2aa83f815c0a203f00baaa83f81980a204901f8099100278134060020008803000f55022005002781140600200088032aa83f015c0a203e00bafc08003f819c0bc05702780fb3c18007f03e81e00e0064030015009e04d024010405a0200088012aa833015c0a202600bb500e805c02b009002800c004bf03f819e0c003f81f409e04101f00ec0700300100044019da8d5e06a0330193b5071026c07f035019007c038017804ff019c07c03501980c804ee203f018007f03e81340820300168033880c003f81f409a04101800b404800ccc06401a80cc0640260123b819e0c505d82dc1600af05682881259e0c906382ec15a0a204e824810804faa8110027813408a0300100064022004c0040013c09204101e00c005e02000c8047000fe0610278114082030016007c023d80c8056812007402e014008f811abc2c008003081780a805002680800338007f03e81840a004f02681040700300106001fc0c204f0248104060019008fe03301900c003f81840bc05002601200820300100066fc17c097044010007f03e81900a804f026811407c030017808804001200880138a17e0be04d82200fe06781fc0fa04f026810407c0370180088040012008df81fc0cf04001fc0fa06402a013c07c037011004801fc40a082000fa04d01e008003a0118e01f409a03c0100074032011c003f81840b6050026810407c0300105d0051027012401cba00cc051027009801ce205f825011807e02a014409c04001fc0f80610180080038019008eb10e205f82f80fc04001fc0fa06102b015007dc406002a00fe07d03081640820300148064023c40bf05f02c012808c03f01980a803f81840b004100c8046c008003e81840b004d01000463005802480e004001900a0046aa071018004d024810406002f01000640231807c83a016e09803b81d40700370100066aa071018004d024810406002000c8050023c406002a0082030014809004001900a0047a01bb40fe06f032013eaa0440108050027811406002d0100064022004e203c819a0af051028013e09d0496a83341760a004f82775783c80e406a033019004400a0030012d008803c01c00d802800c004e204041f20ee07583a01a00cf06683241560a9053028812404e0145540e202b807c03001780b4052011,0x1eed1e391dac1d551ccb1c5b1c051baf1b581ae81aa91a521a0619ba196118fd188a183e17da170216b616541595155614d6148014021384132e12b1123411b4112a10ad104a0fbd0f330ec30e120d120c1f0b6d0afc0a980a1b09dc099008b7081d078506c6066205fe057104e6045903ce038202e80277022e01ae014c00730000) else (0x39f07101800a804001f40f007203801800ac054026012008203e01e00ec0700290100064024011e7c1c406002a014404902080a404402000c8048023cf825011803c01c80c005a02c81580a803801b80c005202000c8048023c40be04702300fe07903c01c209204001f80fa07002c81540780380100064011e00e406002d01640ac054024004b880fe07e03e41e40cd06002880fe07d0300104040019008f400e205f82f813a09b04782380fe07803801520a204902000fe07d03b01c00c005f02d813807c03c01c0080033c407f03f01e00c005401fc0fa078030013809804101800a4040019008f101f80f206002a40fe07d03c01d80e807103501800b405602701300900410170080032011c680ec05d82a405c02cd6017c08e03f81f80f9078038419a0c8060028812408003e81e80b604e02400f007602000f5d00be03e41c20de068028813e09204001f40f407402d80f0077c40be05c02300f904001fc0fa07703881ac07003001000678817e0be04e823c11c08c03f81e40f007082c01520a204902000fe07d03b01c00be05b027012407c03c01c00b00400198c01540920380100064023c4070837813e09d04b7603701a00cf06682f015e0ad055028812408fe046af0af057023006002f817409c04c01c00dc040019f006683201760b005481c009002e0167560e203f81f80f0064030015207f03e818009e04c02080c0040019008f560e205041f80f006402a40fe07d02a013c0900410180080023c407f03f01e40f0064030015007f03e81e00c004f026010406002000c80478814103b810405202000c8047f81f80f90788300144011e283000fe07d02c013408202901000640234107e02000fe07d02c013407602000c8023880f206782b41440a004f8274125760ad050027c13a085,0x148a135412ad11c510c510560f970e2d0d470c200bd40aab09dd091e079c074506fb066405b00533044b037d028a022601d0014500ba00490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1436 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8103 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank) i else 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001000001000000000121050001005011025900020102060000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8104 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8104 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8104 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8104 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8104 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8104 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8104 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8104 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8104 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8104 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8104 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8104 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8104 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8104 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8104 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8104 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8104 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8104 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8104 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8104 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8104 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8104 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 28, refAt (1408+i.val)<8104 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1436) : refAt i<8104 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8104, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1436) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8104, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1436
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2778330809de05c202778043809de033a027781a7809de04e202778532809de0306027782f5809de071a027780f3809de128e027784998107a033b009f00cec0284033b051900cec274c033b094900cec235c0eb1006b84d6801ae0c8e006b8325801ae0c9e006b8329801ae0cbe006b8528801ae0efe006b832a801ae0ca2006b8326801ae0c92006b8387801ae115a006b8455801ae1442006b816b801ae02c6006b8164801ae033a006b838e801ae133a006b8040801ae0bc2006b8155801ae0b4a006b802e801ae110a006b81fe801ae01de006b8113801ae03fa006b820f801ae162e006b83b3801ae0c2e0063813f8293200af0783002bc071c00af0665002bc14fc00af053d002bc18e400af01b5002bc029400af009f002bc027400af0079002bc198400af02a1002bc0a6400af0005002bc272c00af095d002bc1c3400af09d9002bc21d400af08f5002bc050400af094f002bc148400af00570031c146c00c706e70031c1b7400c708a70031c1c9c00c701870031c1e3c00c70505043f4013e0f06004f85848013e165a004f802c8013e038e004f83328013e0a7e004f829e8013e0c72004f80da8013e0146004f804f8013e0142004f832f8013e0fea004f839a8013e0cce004f83308013e05be004f80318013e15d2004f8027801ae0582006b82dd801ae0a3a006b858d801ae0d56006b8207801ae04ca006b812f801ae00d602778043809de12b2027781a7809de04e2027780c1809de071a0277801c809de12ce0277827c821d20307079b00c1c07c41055006b8160801ae0cbe006b8528801ae0efe006b832a801ae0ca2006b8326801ae0c92006b8352801ae0cc2006b8150801ae12b6006b83a0801ae069e006b814f801ae0072006b8509801ae0f360b188027c26b4009f06470027c192c009f064f0027c194c009f065f0027c2944009f077f0027c1954009f06510027c1934009f06490027c1a94009f07830027c071c009f06650027c14fc009f053d0027c18e4009f01b50027c02b4009f00a70027c028c009f009f0027c0274009f00a10027c01e4009f07f50027c199c009f06630027c1984009f02990027c2624009f004f0035c103c00d700070035c03e400d7086d0035c21fc00d702950035c0a5c00d7006b00c1c14ec0307093900c1c23840307034f00c1c0a7c0307003900c1c284c0307022900c1c078c10c9006b8332801ae0356006b832f801ae14a2006b83bf801ae0caa006b8328801ae0c9a006b8324801ae0d4a006b80e3801ae0a7e006b83fa801ae0cce006b846a801ae115a006b8455801ae069e006b816b801ae02c6006b8164801ae0aea006b82bc801ae133a006b838d801ae11e2006b8509801ae10a6006b80f882a2a009f07f50027c197c009f0a510027c26b4009f06470027c192c009f064f0027c194c009f09890027c0b1c009f062f0027c1994009f01ab0027c1dfc009f06550027c1944009f064d0027c1924009f06a50027c2ba4009f07830027c1984009f053d0027c097c009f01830027c14ec009f05390027c235c009f09390027c0d3c009f02710027c2994009f02770027c013c00d707590035c000c00d708750035c0a7c00d700390035c284c00d7079b058c4013e0cbe004f85288013e0efe004f832a8013e0ca2004f83268013e0c92004f83528013e0cca004f829f8013e0f06004f83fa8013e0cce004f83318013e009e006b83f1801ae0c5a006b838d801ae133a006b803581c061426070180eb81c0607fa0701811481c0615de0af6813bc0b2c04ef057d013bc20ac04ef01f1013bc0e3404ef0039013bc259c04ef0003043a4060e04be018383328060e0cbe018385288060e135a018383238060e0c96018383278060e0ca6018384c48060e0356018383bf8060e0caa018383288060e0c9a018383248060e0d4a0183832b8060e0a7e018383fa8060e11aa018384558060e069e018382ba8060e0af2018385328060e0e360183834d8060e14260183813b82c8200c707830031c071c00c706650031c14fc00c7053d0031c18e400c701b50031c02b400c700a90031c029400c7009f0031c028400c700790031c1fd400c706670031c198c00c706610031c001400c709cb0031c264c00c709d90031c052400c701410031c1f7c00c7095d0031c253c00c70a210031c194c00c70b310031c193c00c702c10031c147400c705610031c192c00c708d70031c2a4400c708750031c1c9c00c706470031c147c00c705250031c018c0307070100c1c00e403070183059bc190c166f09af059bc274c166f08d3059bc284c166f0aa7059bc075c166f09a3059bc08a4166f0aef057b42cc6116a0b31859782cc603560b31845582cc60db60b3182bc82cc60a46062c84aec14ec12bb0539054841f7e0a2607df8288821d200b3065f002cc199400b3053f002cc198c00b305dd002cc1e0c00b307f5002cc198400b3053d002cc0fa400b30335002cc136c00b3042b002cc138c00b30681002cc01dc00b30005002cc026c00b3009f002cc028c00b300a5002cc272c00b30993002cc0b4c00b302c5002cc2cd400b304b7002cc097c00b3005903efc0b8c0fbf083d03efc20a40fbf028903efc17ec0fbf05eb03efc29c40fbf02cb03efc1e6c0fbf027503efc0ed40fbf04d703efc00e414850059825b801660856005983c1801660a7a00598332801660a7e0059803b8016601360059804f80166014a005984c980166000a005984e580166036a0059805580166014e0059805180166014200598271801660cbe005983408016609b60059819a8016607d2005983fa801660cce0059833080166057a005981508016605be0059859880166166e00598161801660fa6005982b480166007e0059802b8016600b207df803181f7e10ea07df847a81f7e053a07df828d81f7e06f607df82f181f7e14ca07df82f581f7e13ba07df80f381f7e03e207df84b281f7e076a07df80eb81f7e11da07df822e81f7e010e07df84ae81f7a166f0783059bc14f4166f0665059bc14fc166d) (ReplayFast.packedGroup 3 0x6bc8027c2c24009f0b2d0027c0164009f01c70027c1984009f02bd0027c013c00af054d002bc156400af0555002bc00fc00af00570035c01ac04ef040f013bc03fc1321006b8574801ae0cc2006b801f801ae0586006b83c1801ae038e006b8332801ae0a7e006b829e801ae0c72006b80da801ae031e006b8055801ae0146006b804f801ae0142006b803c801ae0fea006b839a801ae0cce006b8331801ae0542006b8132801ae04be006b813b801ae00d6038d829d80e3611ae038d84bb80e3610ea038d800180e360eb2038d84e980e36069e038d813880e3614ca038d80c180e36071a03fd840381cfa00d7094f0035409de04be02778132809de014602778332809de0a7e027783fa809de0cce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x57831c8015e036a005780558015e014a0057804f8015e013a0057803c8015e0532005782a88015e0abe005782c88015e0aae005782ad8015e0b66005782da8015e0b6e005782178015e0fd2005784568015e000a005784e58015e1326005780a48015e030e0057845a8015e0f1e0057843f8015e0242005784ef8015e0a0a005784538015e001e) (ReplayFast.packedGroup 0 0x15e0f06005780e38015e0cca0057829f8015e0a7a))))
def a0 : List (Nat × Nat) := [(39,0x1c407f03f01f20f207083341800a805101f40e40600208080032011), (43,0x7101fc0c005401f80fa07803981c40c004c0208080032011), (44,0x1c407f03e41e40f006683001500a203f01f40e00600208080032011), (49,0x1f20ec07283341920ad), (193,0xf207083701b00d4068027c13a092), (206,0xaa814101e00ec06e02000e8068032011), (1007,0x2300380100064026008), (1198,0x3880c005401d40820300148080032011), (1432,0x5f027408003e81e00e807203501980c806002c81580a804801f00f0076012)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29f032dc00e40cb70a13032dc08a40cb701e30432417ce038e05f38333817ce0cca05f3828d817ce0fba08a282f8c1fd40be3064f02f8c192c0be3064702f8c190c0be30aa702f8c09c40be3066502f8c14fc0be3078302f8c19840be302bd02f8c0b7c0be309a102f8c09940be3025f02f8c29940be3018302f8c284c0be305f102f9c1a0c0be704f902f9c09dc0be707e902f9c255c0be708a702f9c0484116905f18332817c60a7e05f183c1817c60cc205f18288817c60a2a05f184c6817c611da05f184a3817c6116a05f18099822ea09f30661027cc00e409f30683027cc2cbc09f30277042c401ae0cbe006b8528801ae1312006b8329801ae0c9e006b8325801ae0c8e006b8321801ae07fa006b834f801ae0c82006b83c1801ae038e006b8332801ae0a7e006b829e801ae0c72006b804f801ae0142006b803c801ae0fea006b8330801ae0a32006b84e9801ae00d604f9846b813e6000e04f9807c813e60fbe04f984f0813e60d06075881fec161c07fb058d01fec163c07fb05910512401ae0cce006b8331801ae0fea006b832f801ae14a2006b84c4801ae0ca6006b8327801ae0c96006b8323801ae0c86006b83c1801ae00f2006b84bf801ae1426006b8114801ae0cc2006b80e3801ae0cca006b829f801ae0a7a006b831c801ae013e006b828c801ae11ae006b8050801ae13a6006b80da801ae013a006b8156801ae0e6a006b8150801ae05be006b84d0801ae04ca006b812f801ae00d603fd828980ff600ae03fd82c280ff60b2203fd82d980ff60b6e03fd845680ff60d5603fd80b180ff6055203fd836480ff6001e03fd827c80ff613b603fd814b821f200af09bf002bc19c400af0b2f002bc015c07fb058701fec163407fb058f03c0401ae0cbe006b8528801ae1312006b8329801ae1342006b8141801ae0cc2006b828c801ae11ae006b8332801ae0a7e006b84e9801ae0a7a006b816f801ae10ea006b843b801ae0522006b8001801ae116a006b8416801ae0462006b803580ff6165e03fd82c881af200d702ad0035c199400d7053f0035c1e0c00d706670035c198c00d705150035c23cc00d708730035c0c1400d702950035c178400d705c90035c254c00d709230035c1cbc00d706f70035c08141031004d802780136165a004d832f801360cca004d829f801360f06004d83fa801360cce004d8331801360cc2004d829e801361612004d81f480136066a004d826d8013609c6004d83408013600b2004d8382801360ca6004d8327801360c96004d8323801360c86004d834f801360c82004d83418013600d6004d81718013603b2004d804d80136013e004d80518013607fa004d8026817c6137e05f18160817c6163605f1825b817c604ca05f1812f817c6050605f18538817c6059605f183cd817c60f6605f181da817c609ae05f1801c8290a03b302b300ecc01cc03b3007500ecc120c03b3045d00ecc2c9403b301fd00ecc178403b305c900ecc07640e79004d8163801360c5e004d8333801360cca004d8331801360cc2004d805080136013e004d8051801360b02004d81bd801360b12004d825b80136009a05f18470817c6053e05f1801c817c6076a05f180f8817c6163205f1854481e6a009b029d0026c146c009b05ef0026c0ed4009b004d04b3417be03e20a6c82c4c17740b13028302c4c29940b13083d02c4c0a240bd50581828c824e200d707f50035c2cb400d70b090035c0cd400d703e90035c138c00d7065f0035c1a0400d700590035c1c1400d706530035c193c00d7064b0035c191c00d706430035c1a7c00d706410035c1a0c00d704db0035c013c00d707830035c199c00d706650035c198400d7053d0035c1d1c00d700a10035c027c00d700a30035c06d400d7006b02c0c0ff40b0309bf02c0c0b040b03051d02c0c2c6c0b0304b702c0c09940b03025f02c0c10940b03037b02c0c09c40b03018302c0c0ed40b03003902c0c09dc10e904258152827a207fb07f501fec0cd407fb03e901fec138c07fb065f01fec1a0407fb005901fec1c1407fb065301fec193c07fb064b01fec191c07fb064301fec1a7c07fb064101fec1a0c07fb066501fec14fc07fb066701fec198c07fb066101fec14f407fb029901fec00fc07fb018701fec0dec07fb027101fec178c07fb038d01fec08a407fb01f101fec078c07fb0a8b01fec2a2407fb073701fec1d5407fb07ad01fec2bdc07fb079b01fec074407fb085f01fec077c1631038d833080e36007e038d805180e36013e038d83c180e360a7a038d81da80e3604ee038d843a80e3610b2038d828d80e360ad2038d840381cfa04ef0001013bc000c04ef0759013bc201c0ef50187804f8061e01420187828c8061e13a60187846b8061e10ea0187800181d6200d704e30035c197c00d706810035c016400d707f50035c199c00d706650035c198c00d706610035c14f400d702c70035c18bc00d7006b00c3c14ec030f02db00c3c24e4030f037b00c3c061c04ef04b7013bc238404ef029f013bc00e404ef03b5013bc07c404ef0b19013bc2a240f35018782ee8061e0506018785328061e107e01878144826da00d706650035c06ac00d702c70035c138c00d7065f0035c1a0400d700590035c14fc00d707f50035c199c00d706630035c22ac00d708d50035c15d400d705790035c0dec00d7071b0035c0ed400d701f10035c2a2400d709b70035c1e6c00d701e1058c401660cb60059832c8016600b2006b833c801ae0b06006b82c4801ae0d16006b82f781a3a00b30659002cc196c00b305f1002cc17cc00b3068b002cc16040d1d0057804f8015e0142005783328015e0a7e005783308015e0a32005784e98015e123e0057846b8015e000606d88027c2cb4009f065f0027c1994009f053f0027c1e0c009f02bd0027c14f4009f0b090027c0b7c009f00590027c071c009f00790027c18e4009f00a50027c06d4009f00570027c19c4009f004f0035c109400d700050035c272c00d7095d0035c276400d701410035c253c1371) (ReplayFast.packedGroup 3 0x65102f8c19340be3064902f8c1fd40be3066702f8c0a840be3018702f8c257c0be308f502f8c298c0be3068302f8c1f4c0be3029102f8c19040be302ab02f8c14840be3095302f8c1a7c0be305c902f8c1a9c0be3016302f8c1f640fb5006b83c1801ae038e006b8332801ae0a7e006b829e801ae0c72006b80da801ae0146006b804f801ae013a006b803c801ae0cbe006b8528801ae0fea006b8333801ae0cc6006b8330801ae1312006b8329801ae0c9e006b8325801ae0c8e006b8321801ae07fa006b834f801ae0c82006b8035817c6154e05f182f8819e6000e0679807c819e60fbe0679843f819e60d060679814b819e60cb606798470819e6053a0679828d819e60bde067984038284a0cb7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6798290819e60d4206798155819e6052206798156819e6154e067981b2819e614ce06798141819e612a60679852d819e60b9206a682f8c19840be3003f02f8c15640be3078302f8c071c0be3066502f8c14fc0be3053d02f8c18e40be301b502f8c02ac0be300a702f8c027c0be3007902f8c0ab40be3065f02f8c29440be3077f02f8c19540be3) (ReplayFast.packedGroup 0 0x679832f819e614a2067983bf819e60caa06798328819e60c9a06798324819e60c8a))))
def a1 : List (Nat × Nat) := [(38,0x7101fc0fc07c83c819a0c005101f40e00600208080032011), (39,0x7101fc0fc07c83c819a0c005402880fa0600208080032011), (43,0x76a0e205041e407803901800b405602a012008202000e8064024011), (44,0xe7c6ed), (53,0xe203f81f20f207083341800a905101f80fa07103001680ac0540208080032011), (195,0x155028203c01d80e006e02000e806402c011), (236,0x18d01fc0f006682ec15207e0380104062011), (315,0x5540e2047807c02000f8064022009), (454,0x5540e205041fc0f004f01f80e00570208080032011), (510,0x76a02d01580a8023), (530,0x1c407e030010007d02a810404001d), (636,0xafc1c408f046012407803901800b405602a012007c02000f8064024011), (704,0x4700fa05b01d808003a019), (708,0x4001f20f206d036019a0c905b82a413a092), (759,0x1c20cd05d827c13a094), (760,0xe203f81f20c005482880fc07d038815c0900410100074032011), (761,0xe2050421807d038813008201c00c805401a00a), (813,0x17401c20bb05b828813a09204700dc032017), (828,0x2580fe07c82e01520a204e02480fc04801e00ec06002700e0044012004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb81a28002e0d42000b85338002e06ca000b800580ebe0eb203af814981c2200d7065f0035c294400d7077f0035c195400d706510035c193400d706490035c191400d703450035c1a8400d702910035c000400d7000300054016e0f06005b80268016e038e005b83328016e0a7e005b829e8016e0c72005b80da8016e014e005b804f8016e00f2005b80278016e165a005b832f8016e14a2005b83318016e0bba005b83fa8016e0f46005b839a8016e0cce005b83308016e1612005b816f8016e00b6006b842b801ae14d2006b834e801ae0be2006b84df801ae0b76006b828e801ae1636006b8212801ae0d56006b8258801ae06ea006b8154801ae0506006b82f1801ae00d603af843a80ebe10f203af801c80ebe058a03af82b080ebe075e06c9839981b26126a06c9845581b260e4e06c9811481b2603c606c9814381b260bf206c9817081b2602c606c982fa81b26044a06c981028115a00d702910035c01ac0d9305c50364c07540d930233042a417c6038e05f18330817c6007e05f182f881b26096206c9807f826420be3066702f8c14f40be3066102f8c19940be3053f02f8c1e0c0be301c702f8c18e40be3003f02f8c061c0be3037502f8c178c0be302c302f8c197c0be30a5102f8c1a740be300a702f8c027c0be3007902f8c198c0be30a6502f8c26dc0be3026b02f8c079c0be306f102f8c01ac0be3087502f8c0a740be307dd02f8c21840be301d7022b401ae055a006b8148801ae0002006b8001801ae0c7a006b83ac801ae03f2006b84a9801ae0552006b82e4801ae0fce0456802dc1e0c00b7004d002dc071c00b70665002dc14fc00b7053d002dc18e400b701b5002dc02a400b7009f002dc01e400b7004f002dc2cb400b7065f002dc1fd400b70667002dc198400b70b09002dc016c00d7006b02f8c0b040be3055102f8c16ec0be3051d02f8c10940be3094f02f8c17c40d9308750364c21e40d93029f0364c00e40d9305610364c22ac0d9307270364c02140d9302d70364c058c0d93015b0364c18040d93061f0364c284c0d9303930364c190c0d93090b0364c191c0d9303990364c1fe40d93064b0364c28840d93065303274187e0f360b188300c197c0c030aa70300c0d5c0c0306430300c242c0c0306470300c0d740c0307f90300c192c0c030a210300c194c0c9d05f1832f817c614a205f183bf817c60caa05f18328817c60c9a05f18324817c60c8a05f1828e817c60e6a05f182dd817c60d5605f1828f817c60d4205f18154817c60cc205f1804f817c611ae05f1858d817c6058205f18054817c6014e05f18051817c6055a05f18331817c60bba05f18332817c6053205f18148817c6000605f18005817c60be20601813b818060eb20601810781806073e060184a9818060556060180f9818060fe603988107c199c041f06630107c1984041f02290107c1a3c041f01f10107c078c041f079b0107c083c0c0105f18138817c60a3a05f1839a817c60b7605f18355817c60a3e05f18154817c6013e05f1858d817c60aa605f18160817c6036a05f18156817c60cbe05f18528817c60efe05f1832a817c60ca205f18326817c60c9205f18322817c60cc605f18330817c6054205f18531817c60d0605f18132817c604be05f184a9817c60c8205f180c1817c603e605f18351817c615ce05f1801c817c6004605f1838881d0200170a670005c1b24001707590005c058c001700670005c002c105d005b80e38016e0cc2005b801f8016e00b605f1807f8264200b70661002dc00fc00b702c3002dc1e0c00b701c7002dc199400b7053f002dc14f400b70639002dc02ac00b700a3002dc027c00b7065f002dc294400b7077f002dc195400b70651002dc193400b70649002dc191400b70663002dc177400b707f5002dc199c00b705f1002dc187c00b70875002dc216400b7029d002dc146c00b707dd002dc1f4c00b70569002dc148400b706a1002dc016c0e0302710380c178c0e0305ef0380c1c040e3b070d038ec0e7c0e3b0393038ec29940e3b01d7038ec17ac0e3b01e7043041c36100e073e802dc0aac00b702ad002dc0d9400b70357002dc299c00b70283002dc172400b7081f002dc254c00b7020d002dc073c00b701cd002dc0d7400b7005b031e4187e0be2061f81618187e0f06061f80e38187e0cca061f829f8187e0a7a061f831c8187e0146061f804f8187e0fea061f83338187e0cc6061f83308187e0542061f81488187e0002061f80018187e0c3e070d83b081c36053a070d83ee81c360d92070d813881c360bc6070d82f781c360e02070d813b81c36073e070d81c981c3614ca070d80eb81c360bd6070d80f3821820e0305e30380c0b0c0e0305590380c197c0e030a510380c1dfc0e0306550380c19440e03064d0380c19240e030a630380c1a0c0e030a650380c19040e0305eb0380c079c0e0309650380c075c0e0303c70380c1a9c0d3d06c9815681b260cbe06c9852881b260efe06c9832a81b260ca206c9832681b260c9206c9832281b26068a06c981b281b2606ae06c9835081b2604ca06c9812f81b26050606c982e481b2614ce06c9841681b2612a606c9811981b2603f2063c830fc000c0c3f0291030fc17c40c3f0783030fc071c0c3f0665030fc14fc0c3f053d030fc18e40c3f01b5030fc02ac0c3f00a7030fc028c0c3f0079030fc0ab40c3f065f030fc29440c3f077f030fc19540c3f0651030fc19340c3f0649030fc198c0c3f05dd030fc1fd40c3f0667030fc0a640c3f07d3030fc0aac0c3f0521030fc19e40c3f068f030fc187c0d9302770364c0e7c0d930a130364c0a0c0d9309530364c296c0d9305c903534187e0ab2061f81568187e0cbe061f85288187e0efe061f832a8187e0ca2061f83268187e0c92061f83228187e14c6061f83418187e12a6061f83208187e0b92061f83518187e0d3e061f830f81b260fb206a68347c199c0d1f05e30347c09c40d1f01f10347c078c0d1f05ef0347c2a2c0d1f07550347c17540d1f01d70347c21141041) (ReplayFast.packedGroup 3 0x28581ab80a1605ae0285814780a160bc2028582e480a160c020285837a80a16055e08188035c01ac050b065f0142c2944050b077f0142c1954050b06510142c1934050b06490142c1914050b03450142c1a84050b06950142c0d94050b08d70142c21d4050b00390142c0cfc050b000b0142c0a34050b02250142c0d5c050b01630142c14a4050b00110449408960452022582f0808960b92022581d780896039a02258384808960dea022583098089604060225840c80896044a028581428241a075f05c901d7c1784075f02ad01d7c254c075f092301d7c07e4075f06f701d7c1bd4075f07c301d7c080c1031000b832f8002e14a2000b83bf8002e0caa000b83288002e0c9a000b83248002e0c8a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6b8054801ae014e006b804f801ae00f2006b83fa801ae0f46006b8333801ae0cc6006b8330801ae00d60285829d80a160a36028583ee80a16129e0285845680a160016) (ReplayFast.packedGroup 0 0x6b80e3801ae0f06006b8332801ae0a7e006b829e801ae0c72006b80da801ae0e1e))))
def a2 : List (Nat × Nat) := [(5,0x9603f81f20e106682dc1520a204e02480fc07d038812007603000e004400c004), (45,0x7101fc0fc07c83c819a0c005101f40c005a0208080032011), (53,0x3880fe07e03e41e40e106d03341520a204e01f80fa07a03901c40900410100070032011), (263,0x7101e40f0070835019a0c005c02a414409f04e8248120088), (274,0x57e07f03f01f20f206d03341920bb05b82c815a0a9051027c124084), (471,0x57e07c83c819a0c905d82dc15a0a90510248110084), (768,0x4b81fc0ec05d82a414409c04901f80e4071035019007c03701800b005401c), (783,0xe203c81c20d404f827412c092), (839,0x7101e40f007083341800b8054829814409f04e8248120088), (902,0x155023c09e02f010406e02000f8064022004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37780d480dde1006037780da80dde0a7e037784ca80dde0fea0377821380dde154e037781bb8115e0c86045783368115e0c8e0457833f8115e0c96045783fd8115e0c9e045784c48194a084f01c90213c1e0c084f06610213c06f4084f06650213c06a4084f08030213c06d4084f053f0213c2654084f00a10213c046c084f09ef0213c18dc084f09f10213c01ac084f07e90213c0054084f05150213c161c084f058f0213c1b5c0df903f1809180fc6021a03f183ae80fc60ffe03f1844f80fc605b603f1816e80fc6058a08408027c0134009f004f01f8c26b407e3064701f8c192c07e3064f01f8c194c07e301c901f8c1e0c07e3066101f8c199407e3066701f8c14f407e3074701f8c06f407e301a901f8c200c07e301b501f8c14fc07e3099501f8c2a8407e3065501f8c194407e3064d01f8c192407e306a501f8c063c07e3009f01f8c0b3407e307f501f8c0a8407e30b0901f8c0a6407e3098901f8c1fec07e3080101f8c016c07e3007901f8c249c07e3072501f8c01ac07e30aa701f8c178c07e3037501f8c1c8c07e3066d01f8c283c07e305b301f8c1fa407e3017b01f8c233407e307c901f8c0b2407e306a901f8c0fc4084f02d70213c07f4084f01d70213c2064084f05d503c840dd60cca037580b680dd6163e07ec8035c199400d701b50035c265400d7009f0035c028400d706610035c046c00d709ef0035c18dc00d705190035c274c00d707e90035c003c00d705150035c235c0db1005b82138016e0cda067e8027c1994009f06670027c14f4009f07830027c0724009f07470027c0294009f009f0027c01dc009f0a9f04c9401360cca004d829f801360f06004d83fa801360f46004d839a801360cce004d8331801360cc2004d829e801360542004d8584801360532004d859680136009e004d80268016e038e005b803c8016e0c72005b80508016e013a005b804f8016e036a005b802d801ae058e006b80d5801ae0b02006b803580dd610ae0375853480dd606ea045782f18115e00de045782588115e000e0457807c8115e10da0457843f8115e052a045782828115e14ea045781628115e08ae0575829d815d6053a05758455815d605920790822bc197c08af0a51022bc1a7408af009f022bc177408af08d7022bc1d6408af04fb022bc004408af06ab022bc115c0aeb02db02bac17240aeb084102bac176c0aeb028902bac171c136d006f8532801be0b12006f8131817aa00d70b2d0035c197c00d7005b0035c156c00d706710035c13b400d7004d0035c071c00d707830035c199400d7053f0035c14f400d706390035c06d400d701ab0035c1c3c00d700a10035c160400d702c70035c157400d700a30035c027400d700790035c013c00d707f50035c199c00d706610035c01ac00df00070037c03e400df086d0037c0a5400df006f02bac178c0aeb03d902bac14ec0aeb029d02bac1f740aeb08ad02bac22ac0aeb05ef02bac25940aeb02d702bac15d40b53057902d4c087c0b5308ed02d4c0e4c0b5305c9040c40f660cce03d982f180f66013a03d9800380f6601f203d9843680f6610fe03d9828280f66052e03d9831780f66031e03d9806380f66013e03d9852880f660efe03d9832a80f660ca203d9832680f660c9203d9832280f660cc603d982ee80f660f4603d9839a80f660cc203d9846b80f6611c203d9814f80f66007203d9832d80f660c8603d9832380f660c9603d9832780f660ca603d9838280f6614c203d9819f80f660d4603d9832080f660d0603d983ac80f6609f603d9827e80f66002203d9835580f660d4e03d9816d80f660b9203d982ed80f660b8e03d982f580f66051203d9841f80f6605a603d9814080f6604fa03d9845b80f66110a03d9834580f660b52068c819fc199c067f0663019fc08a4067f01e30432401be00f2006f83c1801be038e006f8332801be0a7e006f829e801be0c72006f804e801be000e006f807c801be10da006f843f801be0a0a006f814b801be036a006f8387801be0152006f804f801be0cbe006f8528801be0efe006f832a801be0ca2006f8326801be0c92006f8322801be0fea006f8333801be0cc2006f815e801be068a006f8350801be14ce006f819f801be0a76006f828d801be0fba006f82f9801be129e006f8456801be14fe006f803780f6605ae03d9848881802067f0295019fc198c067f05dd019fc1e8c067f0667019fc1994067f0661019fc235c067f08e1019fc1d64067f0749019fc0a7c067f0039019fc0044067f033f01ecc0d5c07b3022901ecc219407b305e101ecc172407b3021f01ecc184c07b3081901ecc07e407b306f701ecc0a1c0435006b802d801ae058e006b83fa801ae0c5e006b8332801ae0f06006b8026801ae038e006b829f801ae0a7a006b831c801ae0142006b82c0801ae0356006b82ad801ae036a006b8056801ae0146006b8027801ae165a006b8331801ae0bba006b8333801ae0cc2006b803580f6604e203d982f180f6607b205f1812f817c6050605f18532817c60bd605f180c1817c6051205f1841f817c60bae05f1816d817c6115a05f18455817c605ae05f180b1817c60aea05f182bc817c611da05f18316817c6072605f18157817c603ae081881ecc2cb407b3004f01ecc013407b3005b01ecc156c07b302c701ecc199407b301ab01ecc1e0c07b301c701ecc14fc07b3053d01ecc18e407b300a101ecc160407b3006b01ecc06d407b300a301ecc027c07b3009d01ecc01e407b3065f01ecc294407b3077f01ecc195407b3066301ecc177407b307f501ecc199c07b3066101ecc2c2407b303d902f8c292c0be3067302f8c192c0be3064702f8c190c0be3028502f8c17c40d9308750364c14ec0d93029d0364c146c0d9308ab0364c17bc0d9305750364c1c34073d05f1832a817c60ce605f18325817c60c8e05f18321817c6035605f18584817c6007205f1832d817c6164605f1814b817c601de087e8142c199c050b02990142c0a44050b02770142c284c050b05ef0142c171c041d) (ReplayFast.packedGroup 3 0x13783ef804de08ae01378341804de0a760137814e804de1156013783c8804de052a013780eb804de11f2013784d7804de026e0a7882bac161c0aeb058d02bac163c0f01045783328115e0352045780e48115e0a7e045783318115e0cc20457829e8115e10ea0457843c8115e00fa045781628115e126e0457849a8115e026a0457816d822aa084f06470213c0ab4084f06650213c06a4084f01bd0213c06d4084f00ab0213c029c084f053f0213c1e0c084f07f50213c199c084f06630213c1984084f02910213c000c084f03af0213c26bc084f07d70213c286c084f07810213c1fac084f07cf0213c268c084f07e70213c07cc084f02a904a940dde0392037783c180dde0cc2037780de80dde0cca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x137829e804de0e8e013780de804de035201378401804de036a0137829f804de132a013784df804de014e0137804f804de059a013783fa804de0cc601378150804de0532013783fd804de131201378329804de0c9e013784d0804de0c9601378037804de0c8e01378135804de03ce01378321804de0de2013782ba804de0d3e01378320804de084e) (ReplayFast.packedGroup 0 0x4de0cce013782f1804de054a013780e4804de0f0601378330804de0cca))))
def a3 : List (Nat × Nat) := [(38,0x3880fe07e03e41e40cd06002880fa0600208080032011), (39,0xe203f81f80f907903341800a805101fc0fa05a0208080032011), (45,0xe820f207802a00e0028), (53,0x38814104001fc0fa06102d01580780220100074032011), (55,0x2000f9079036819a0c905b82a413a092), (155,0x7400e204001fc0f907903341800a905102740fe07d03081680900410180080032011), (322,0x1740aa81c408f03c81e00e106683001700a9051027412403e0100064022009), (415,0x3880e104f827412c08e), (442,0x1c40bf05f02e011807f03e410007f03e81c40d603e01c00c0040019), (443,0xe205041e40f005102700fe07d03801840b404c0208080032011), (492,0x3b51cb038814107c83c81c20da054828813a09204001c40c804901e00e006002000c8050024011), (504,0xbf05f02c010007e03e417008003f81f40c205b01f00f0076020), (555,0xe205f82f811808003e41920a903f81f40c20410100064028008), (698,0x1d00dda023)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b8332801ae0cce006b829e801ae0f06006b83a3801ae027a006b807d801ae022a006b803c801ae0cbe006b8528801ae0efe006b832a801ae0ca2006b8326801ae0c92006b804f801ae1612006b8166801ae10ae006b8330801ae0542006b814c801ae00d600f78152803de026e00f7807b805ae11b2016b807e805ae11b6016b8164805ae0faa016b814e805ae0fba016b84ce805ae03ae0790809bc0a94026f0665009bc199c026f053d009bc1e0c026f0747009bc06d4026f00a5009bc027c026f053f009bc198c026f05dd009bc0a84026f0299009bc10bc026f07e9009bc0014026f09cb009bc264c026f078f009bc0b24026f02d3009bc0b14026f0295009bc20a4026f05d903c840456022a013780808227201ef0079007bc294401ef0665007bc199c01ef053d007bc1e0c01ef0747007bc06d401ef00a5007bc262401ef0653007bc193c01ef064b007bc191c01ef09ad007bc001401ef09cb007bc257401ef09d9007bc050401ef094f0512401ae00f2006b832f801ae0cca006b8333801ae0a7a006b83c1801ae0392006b83a3801ae036a006b8052801ae013e006b8330801ae00d600f781a7803de06fa00f78002803de139600f784c9803de12ba00f784ec803de100a00f780a0803de020200f784a78289200d706650035c199c00d7053d0035c1e0c00d701c90035c1d1c00d701b50035c027c00d700a10035c14fc00d706610035c046c00d709ef0035c146400d709d30035c1f3400d7000f0035c235c00d707590035c2a4415d1004f832f8013e0cca004f829f8013e0f06004f83fa8013e0cce004f83318013e0cc2004f81f48013e066a004f82718013e0d02004f802c8013e0e0a004f84cc8013e0ca6004f81488013e000e004f80008013e000a004f80018013e0c9e004f84d08013e0856004f83258013e0c8e004f80ec8013e0c86004f834f8013e0c82004f83418013e04ee004f83ac8013e076a004f84e98013e06f6004f82f18013e00de004f80f18013e04d6004f83788013e075e004f831e8013e08ba004f80fc8013e0fce004f81548254a005306650014c199c0053053d0014c1e0c0053004d0014c0724005307470014c06f4005301b50014c063c0053013d0014c027c0053009d0014c2c24005302cd0014c215c0053053f0014c198c005305dd0014c1984005302bd0014c0a84005302990014c06a4005303f10014c013c005300f70014c01e4005300fb0014c0dd40053006b0014c001c00530ab70014c040c005307570014c1f2c005309910014c28e40053086d0014c1e940053003d0014c01f4005305050014c182c005305f30014c05ec005300290462401ae0f06006b8332801ae0cce006b829e801ae0392006b83a3801ae037a006b8330801ae0352006b8392801ae036a006b8493801ae01f6006b803c801ae055a006b8331801ae0bba006b829f801ae027a006b81f8801ae1006006b84ca801ae1542006b80c7801ae0fea006b816f801ae0532006b8035804de026e016b82f1805ae02d6021d81418087600de021d851a8087604d6021d80f3808760596021d8094808760256021d810e808860b660221838580886119a022183e48088605b2022180bd8088605ae02218592808860c9602218327808860ca60221834b8088604b20221812280886142a0221841c8088604aa0221850b8088607220221811082c5a043b01e7010ec09ac043b066d010ec1c8c043b0989010ec194c043b09ab010ec193c043b0259010ec0914043b064b010ec20e4043b0647010ec0874050306430140c284c05030a190140c0b64050308850140c2304050307030140c13dc0da9016b83c1805ae0cc2016b80e4805ae0cca016b80d4805ae0e4a016b8493805ae1006016b829f805ae132a016b8550805ae0caa016b8333805ae0ce6016b84d0805ae0c96016b8329805ae1312016b8391805ae0cda016b8507805ae0b66016b80bd805ae119a016b83e4805ae05ae0b24809bc1954026f0651009bc1934026f0649009bc1914026f0783009bc1984026f0803009bc1994026f053f009bc198c026f05dd009bc1fd4026f0aa7009bc1ddc026f0643009bc191c026f064b009bc193c026f0673009bc194c026f0283009bc2624026f0a35009bc2004026f0723009bc04a4026f012b009bc1a8c026f0a0f009bc1a5c026f02d9009bc09641429006b807d801ae0cca006b80d4801ae036a006b809e801ae059a006b83d2801ae0236006b8035804de058a01378455804de15fa0137816d804de0ca60137849a8268201ef0665007bc1e0c01ef0663007bc177401ef053f007bc013401ef01c9007bc2c2401ef02cd007bc215c01ef0667007bc14f401ef0747007bc04f401ef01b5007bc06f401ef03f1007bc013c01ef0661007bc06a401ef0803007bc265401ef00c7007bc027c01ef02bd007bc04dc01ef02b3007bc01cc01ef0075007bc0ec401ef02d3007bc0a0c01ef0281007bc09f401ef0b13007bc17d401ef00f700b5c001c02d7010300b5c1d5c02d702d500b5c232402d7080b00b5c146c02d7077d00b5c28ec02d707c900b5c151c02d7016b037e40ec606ee03b1832580ec60c9e03b1832980ec6131203b183fd80ec60cfe03b184be80ec60cda03b180f980ec608b203b182e48207a06ef02ad01bbc191c06ef0b2501bbc26bc06ef09b5037b404de057a01378332804de0cce0137829e804de0f06013780e4804de0e8e013781bb804de054a0137809e804de013e0137804e804de059a01378150804de05320137809b80ec601ee03b1800380ec6020603b183ab80ec6113a03b1843680ec6053a03b1816480ec6052a0790809bc199c026f02bd009bc1994026f053d009bc1e0c026f01c9009bc1d1c026f0377009bc178c026f01bd009bc06d4026f053f009bc1fd4026f0663009bc04dc0763067f01d8c19b4076304b301d8c278c07630a3d01d8c1c2c076307e901d8c01bc076302cb01d8c04ac076304d301d8c0b64076302c901d8c079c076303b10213c0964084f06f10213c08a41419) (ReplayFast.packedGroup 3 0x21d81d7808760522021d8384808760fee021d8101808760496021d814b8212a02d701b500b5c063c02d700a700b5c199402d7053f00b5c1e0c02d7016300b5c1f5c02d70a1b00b5c1bac02d7074b00b5c167c14490137832f804de14a201378332804de0a7e01378331804de0bba013783fa804de0cc201378553804de0c8601378323804de0c9601378327804de0ca6013784c4804de132e0137807e804de000e01378001804de0cf2013783b18228201ef013d007bc03ec01ef0115007bc06d401ef009f007bc028401ef02cd007bc199401ef0661007bc1e9401ef011b007bc27bc01ef0519007bc274c01ef00fd007bc1fa401ef0871007bc003c01ef08d7007bc0ff401ef0515036c401ae0392))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24b83298092e0c9e024b83258092e0c8e024b83218092e0d3e024b83208092e0442024b84d78092e02d6024b82d98092e0b6e08cc8110c03ec044302cd0110c0a84044302990110c075c0443021d0110c2684044301030110c1d5c0443089d0110c0a74044302c903c84087603ae021d82f1808760532021d80378087604d6021d80f3808760de2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x24b829e8092e0f06024b83a38092e01ee024b809e8092e01f6024b808a8092e00f2024b85288092e036a024b804f8092e013a024b83fa8092e0cc6024b84c48092e07fa) (ReplayFast.packedGroup 0 0x24b83328092e0a7e024b80e48092e0cce))))))
def a4 : List (Nat × Nat) := [(20,0x3880fe07e03e41e40cd06002880fe07d0208080032011), (39,0xe204b023c11c08c04001fc0f907903c019a0a203f01c00c205a0208080032011), (53,0x1c407f03f01f20cd06002a014407e03e81c40c205a0208080032011), (123,0x76a0e2050410007d03881840b403c0100074032011), (138,0xb002000fa06102a8140040019), (155,0x38816009b04b02300fe07c82a414409c04001f80c205a02a01400820300100070032011), (181,0x76a0e205041e00c004001f40e407102d01580a805002080e006002d), (270,0x15f822010007c83c819a0c905d82dc15a0a9051027412407103080c0040011), (272,0xd0c57e0b0046022010007c83c819a0c005d82dc15a0a9051027412408003881840700300100070032011), (293,0x3b507102000f907903c019a0c0054828813a07d03881840b40560208080032011), (443,0x31a03c81d00cd05d82e016e0b0054828805c02c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d013ac028404eb01c3013ac01e404eb065d013ac294404eb07f5013ac198c04eb0661013ac0a8404eb0519013ac274c04eb097f013ac235c04eb024b013ac247c04eb08f5013ac01ec04eb003f013ac01f404eb0255013ac0ff404eb09cf013ac0ac404eb02750140c03e40503087f0140c2784050306d90140c1ac405030a3d0462409d60cba027581fe809d60cc20275804f809d60a320275846b809d60cca0275829f809d60142027584e9809d60a7a0275809b809d6014a0275802b809d6116a02758216809d60fa206bc812ac146404ab0665012ac14fc04ab0783012ac1cd404ab0667012ac198404ab053d012ac159404ab0561012ac1e2404ab08ff012ac21bc04ab051f012ac13ec04ab0087012ac1b0404ab0609012ac18ec1179024b832e8092e14a2024b83bf8092e0caa024b83288092e0c9a024b83248092e000a024b80018092e0d4a024b81de8092e0eb2024b834f8092e0c820682809bc0bf4026f000503ef403de0cba00f78332803de0a7e00f78331803de0bba00f78333803de0a7a00f78270803de0d0200f7802c803de0e0a00f78329803de0c9e00f78325803de01ee01378524804de05660137803b804de00e60137803a804de08520137822d804de164a013781bb804de04fa06f6807bc1fd401ef0331007bc0f9c01ef065d007bc138401ef0681007bc016401ef0705007bc194c01ef064f007bc192c01ef0647007bc190c01ef069f007bc190401ef0683007bc136401ef0665007bc14fc01ef0783007bc198401ef053d007bc028401ef009f007bc028c01ef00f7009bc0b8c026f024b009bc04dc04ab0379012ac146404ab09d3012ac061c04ab08d7012ac1d6404ab003f012ac003c04ab0003012ac26fc04ab086f012ac1584123d01378198804de07ce0137832e804de09c201378340804de00b201378382804de0ca601378327804de0c9601378323804de0c860137834f804de0c8201378341804de0cc6013782ee804de0cc201378142804de026e025584d0809561636025584df80956007e0255807f82162049700a50125c028c0497009f0125c1fd4049703310125c0f9c0497065d0125c1384049706810125c0164049707050125c194c0497064f0125c192c049706470125c190c0497069f0125c1904049706830125c198c049705dd0125c1984049704290125c01dc049700050125c272c049709930125c2cd4049701270125c0b4c049702c50125c12d4049703790125c2bac0497025f0125c09c404970a710125c060c049702cb0125c1ecc049703b30125c1cfc04970025026a403de013e00f783fa803de066200f781f3803de0cba00f78270803de0d0200f7802c803de0e0a00f78329803de0c9e00f78325803de0c8e00f78321803de0d3e00f78320803de0d0600f7826c803de0cc600f782ee803de0f0600f78333803de0a7a00f7807b8092e03aa024b825a8092e0506024b81258095606f202558093809560566025580398095600ea03768125c1364049704b50125c097c049702650125c06f4049700a30125c027c049703310125c0f9c0497065d0125c1384049706810125c0164049707050125c194c0497064f0125c192c049706470125c190c0497069f0125c1904049706830125c198c049705dd0125c1984049702df0125c09c4049702850125c2994049701830125c0ecc049700390125c263c049704f90125c147410e901d58330807560a7a01d5858d80756137e01d5801f8075601fe0990809bc09c4026f0265009bc097c026f006f009bc0a0c026f004d009bc216c026f03b3009bc0b2c026f0275009bc00e4026f0a43026a4049e013e0127804e8049e0142012783328049e0a7e012783c18049e0cce012783318049e0cc20127829e8049e0a32012784e98049e12fe012780ce8049e030e0127846b8049e0eb2012781d98049e05460127814f8049e001e012780018049e0452012784328049e052e087c807bc06f401ef00a5007bc028c01ef009f007bc1fd401ef0331007bc0f9c01ef065d007bc138401ef0681007bc016401ef0705007bc194c01ef064f007bc192c01ef0647007bc190c01ef069f007bc190401ef0683007bc136401ef02a1007bc0b7c01ef0429007bc01dc01ef0993007bc2cd401ef095d007bc0b1401ef04b5007bc271c01ef025f007bc0ecc01ef004f007bc0de401ef0271007bc29940305004f803b8013e013e004f80508013e0cca004f829f8013e0f06004f839a8013e0cc2004f829e8013e0a32004f84e98013e0f12004f846b8013e0a4e07588026c1774009b08290026c17ec009b079b0538400a60cca0029829f800a60cc6002982ee800a60f06002983fa800a60cce0029829e800a6161200298026800a6059a002980e4800a610ae002983a3800a601420029804f800a6015a0029809e800a6036a002980148013e009e00f782ad803de058e00f78086803de035600f783a7803de0eba00f782c0803de05ae00f7829d803de05b600f783ab803de00d600f7803c803de01f600f780b1803de113a00f7847b803de058a00f782be803de105200f78420803de0c5a00f78144803de055e00f782f5803de01ee012781418049e06ca012782218049e0bc6012782e48049e03ae0818807bc257401ef034f007bc2994081d006b832f801ae0bba006b8340801ae06f6006b825b801ae00b2006b8532801ae10d2006b8144826da009f00290027c197c009f06650027c199c009f053d0027c1e0c009f004d0027c0724009f07470027c04f4009f00ab0027c029c009f00a30027c027c009f009d0027c0284009f0b090027c0b34009f08570027c14fc009f07f50027c198c009f06610027c0a84009f02990027c013c00d700790035c03ec00d701150035c01ac01ef00f70093c04dc024f024b0093c2364024f00fd0093c236c024f02c90093c2284024f029d0093c1f74024f02cb0093c049c03ab079100eac0a5403ab01d700eac075404ab01d1012ac21ec04ab0393012ac17fc04ab0297012ac08a404ab01e3012ac077c1069) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x391805280e46013e0391833380e460cc20391829e80e4613260391843c80e4612ae0391814e80e460bde038a81bec06f406fb00a501bec070c06fb007901bec197406fb078301bec1fd406fb066501bec14f406fb034d01bec2a9c06fb0b0b01bec272c06fb09d901bec190c06fb014101bec191c06fb064b01bec193c06fb065301bec2b4c06fb016d03f640a060cba0281852880a060efe0281832a80a060ca20281832680a060c920281800280a060d4a028181de80a06081a028181a680a060d3e0281813280a0604be0281853280a0604e20281832080a0603060281834180a0604ee038a813ac14f404eb0783013ac199404eb053f013ac1d3404eb009f013ac04dc04eb01bd013ac02a404eb) (ReplayFast.packedGroup 2 0x72701bd01c9c02940727009f01c9c19740727066501c9c198c0727066101c9c0b040727051d01c9c21d40727029f01c9c00e40727007d01c9c187c0727038b01c9c284c072709cb01c9c27640727064301c9c05040727064701c9c192c0727064f01c9c194c07270ad301c9c05b40fd9))))
def a5 : List (Nat × Nat) := [(20,0x1c407f03f01f20f2066830014407d0208080032011), (38,0x4001f20f207403841b00d006682dc13e092), (39,0x155038814106001d00820290100074032011), (53,0x2000fe07c83d01e40f006d033416e07e03901c009001c), (123,0x1c407e03e41e40f0066830014407f03e01c00c005a0208080032011), (147,0x155038814107e03c01c20c003e01c00820300100074032011), (155,0x11807e02a00f80380100064026011), (234,0xdd81c408c02000b40490208080032011), (293,0x3f01500a204901f00320120088028012006), (298,0x1c40bf047018008003f81d80c005a02c81580aa041018008003c01d00c8048014006), (314,0x1c407e03c81800a805101fc0f807803881800b40410100074032011), (320,0x71023c0fc07c83c81c20cd054028812407c02400f804001c00c8048022009), (446,0xe205041fc0fc054028813807f03e01c408202000e0064022008), (456,0x38814107e038419a0a804e81f00b00410100064022008), (457,0x1c40a083f81f80f207082a014409d04902000fe07c038815407c0380180080032008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x285816080a1605220285815680a160a7a028583c180a160cca0285829f80a160e9a0285805380a160146028580e180a1600f20285801480a160cba0285852880a160efe0285832a80a160ca20285832680a160fea0285839a80a160cce0285833180a160cc20285858480a1602420285813b80a16131a0285834180a160aca0285832080a160d560285822c80a160d3e0285815480a160c86028584a980a1603e60285835480a1602f60285801181f1a024300030090c0004024302910090c0ab40243065d0090c29440243077f0090c1954024306510090c1934024306490090c1914024306630090c1774024306670090c1994024302990090c0484050b06830142c1d64050b02930142c0954050b0285026ec083c09bb039d026ec099409bb025f026ec0a0c09bb082d026ec08cc09bb03af026ec1f0c09bb06a7026ec07e409bb07e7026ec0aa412a50255814980956055a0255832e8095614a2025583bf809560caa02558328809560c9a0255832480956154e025581b18095604ca0255812f80956050602558416809560466025581d7809560f86025583538095603f2025583f380956055209528090c1a84024306410090c1a540243020f03514038614a200e184c48038607fa00e18329803860c9e00e18325803860c8e00e18321803860d3e00e18553803860c8200e1834180a1200af053d002bc1e0c00af0665002bc14fc00af0b09002bc00a400af00f7002bc1d3400af01bd002bc02a400af009f002bc027400af00a1002bc070c00af0079002bc197400af0a51002bc198c00af0661002bc0a8400af0519002bc274c00af097f002bc235c00af00570070c001c01c300f90070c2c6c01c30a990070c238401c307df0070c21fc01c309e10070c03fc01c3007d0070c0ff401c309cf0070c1d7c01c306b10070c0ac401c30a3d04624015e0cc20057829e8015e0f06005783328015e0a7e005785848015e00520057807b8015e0e9a0057804f8015e0a320057846b8015e0142005784e98015e03860057803c8015e0cba005785288015e0fea0057816f8015e00ae00e180018038601c2012183ac80486065e012181f2804860d3a01218341804860e0a01218320804860ca60121834f804860c9e01218321804860c960646802bc198400af009f002bc146400af08d7002bc1e0c00af097f002bc199400af053f002bc028400af09d3002bc06f400af0663002bc14f400af02a1002bc1f7c00af091f002bc23d400af003f002bc01f400af0255002bc015c024308b50090c278c02430a3d0090c04cc117900e18330803860a7a00e183c1803860cca00e1829f80386161200e180148038601ee00e183a680386013e00e1828c8038611ae00e1803c8038612fe00e180508038613a600e1821380386055a00e180de80386015600e180e1803860e6a00e1800180386024200e18070813760abe04dd82c88137613c604dd851e813760d8208bc8090c0a84024305590090c00fc0243019b0090c25dc024300810090c2234024305210090c05cc0243017b0090c1adc121900e18332803860a7e00e1829e803860f0600e1858480386005200e1807b803860e9a00e180508038613a600e1833080386013e00e1828c8038611ae00e18001803860eb200e181488038600f200e184bf80386054a00e1821380386055a00e1805380386038600e1832e8038614a200e183bf803860caa00e18328803860c9a00e18324803860c8a00e18331803860bba00e183fa803860f4600e1839a803860cce00e1815e80386054200e1816f80386024200e18160803860aa600e18341803860c8200e1822c8038604ca00e1812f80386050600e1843380386105a00e1815c80386046600e184828038609ba00e1834f803860d4600e180708151e0c86054781148151e0f360547816e8151e00fa054783238151e107e054784af8151e0c96054782eb8151e0ac2054783278151e12a60547847f8151e10de054782698151e03e6054780418151e0056054783d581aa209bb053d026ec147c09bb0523026ec1e2409bb08e3026ec0b6c09bb03c5026ec178409bb05c902ed4038604be00e183fa803860eb200e18341803860c8200e183c1803860cca00e1829f803860e9a00e180de8038601ce00e1805080386038600e1803c803860caa00e18328803860c9a00e18324803860c8a00e18333803860cc600e1815e803860d7600e18360803860d3e00e18351803860c8600e18114803860f3600e18323803860c9600e183278038609a600e183f6803860f5e00e1845880386106e00e1845e80386010e00e184808038601de00e1807081376005608728269c0b6409a701790269c28340d2d0459832e8116614a2045983bf811660caa045983398116607ae04598325811660d3e045983238190a024305190090c027c024300a10090c19940243053f0090c0a84024300570090c144c024305150090c257c024308710090c22d402430121038a4109e0a7a042783c18109e0cca0427829f8109e1612042780148109e01ee042783a68109e037a042780528109e03860427803c8109e0cba0427816f8109e04ea042782138116609ba04598211811660ce204598002811661616045984e58116613b2045980a0811661372045980b681fb2084f009f0213c01e4084f065d0213c2944084f053d0213c109c08b30007022cc2c6c08b3037d022cc0e4408b300ff022cc262408b30653022cc193c08b3064b022cc191c08b309ad022cc052413950427829e8109e013e0427809b8109e037a042780528109e0146042780e18109e00f20427832e8109e0f06042783fa8109e05420427816f8109e0502042781be8109e0722042781c98109e0762042781fe8109e116a042785978109e0266042782168109e13c60427851e8109e138e08bc81d8c199c0763066101d8c0b0c0763098f01d8c00fc0763019b01d8c15a40763087501d8c18240763088d01d8c0a74076302e101d8c05e4076305ef01d8c0ea40763039d01d8c2994076305eb01d8c079c1265) (ReplayFast.packedGroup 4 0xe1800180386000200e181488038600ae00e1821380386055a00e1829e803860f0600e18332803860a7e00e1858480386005200e1807b803860e9a00e180538038600f200e1832e8038614a200e183fa803860cce00e183318038601c20285842b80a1607ca0285834e80a16095e028581b980a160e0a028582f180a1600de0285832980a1604d6028580f380a160c9e0285837880a160c960285832380a160c860285834f80a160c820285834180a16075e028583ac80a160c7a0285822a80a1603f2028583f380a16055209528070c000c01c300010070c0a4401c3053d0070c1e0c01c306650070c14fc01c3074d0070c06f401c300ab0070c029c01c300a30070c070c01c300790070c00a401c3065d0070c294401c3077f0070c195401c306510070c193401c306490070c191401c306630070c177401c307f50070c1cd401c306670070c198401c30b090070c0a6401c302850070c03840583098f0160c00fc0583019b0160c0204058302ab0160c1484058306a10160c0484058302550160c29940583068f01ce409560d2a0255812a80b060d0607588142c0a44050b053d0142c1e0c050b06650142c14fc050b074d0142c027c050b00290142c198c050b05dd0142c1fd4050b07350142c1984050b0b090142c0a64050b02c10142c1474050b0285026ec147c09bb0343026ec1aac09bb020f026ec159409bb098b01c140a160a3a))
def a6 : List (Nat × Nat) := [(43,0xe203f81f80f907903341800a203f81800b40410100074032011), (112,0x3880fe07e03e41e40cd06002880fe06002d012008202000c8048022009), (144,0x71025811e07e03e41e40f0070835019a0c0054828812407c02400f8078030011008003c01c00c8048022009), (298,0x2d404b01f80f9079038419a0bb05b82a414409c04902200f804801e00ec06001c009004400c004), (472,0x7102fc11e08c03f01f20f2070833413a09204001fc0f807102c815c09003e01c0080032008), (531,0xe203f81f80f907903341800a805101fc0c005a0208080032011), (556,0xb4e0fc06402880f8048), (617,0x1ac0d0e0de06803341920be05d828813e09204201fc0e206f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1218119804860242020f810780e0a04670a650119c171c046705ef01ce4073e0cba01cf85288073e0efe01cf832a8073e0ca201cf83268073e0c9201cf83228073e068601cf835080952009306650024c06b4009305550024c15740093054f0024c14fc009307830024c198c009306610024c14f4009302a10024c14640093004900e7c2734039f09d300e7c235c039f094900e7c18b4039f007d00e7c148c039f08e100e7c257c039f06bd045a403860ab600e182ae803860cba00e18332803860a7e00e183fa803860cce00e18331803860cc200e1829e803860d0200e181f38038609b200e1802c803860e0a00e18329803860c9e00e18325803860c8e00e18321803860d3e00e18320803860d0600e180708073e134201cf807b8073e149201cf804e8073e013e01cf80518073e024e01cf84e28073e06f201cf81d98073e03a201cf81148073e0bde01cf80f88073e14ee01cf82e28073e0b8e01cf83d68135201ef05dd007bc0acc01ef0077007bc01cc01ef0075007bc10a401ef045b007bc0ddc01ef0b25007bc09f40ded00e183fa803860aba00e181f3803860cba00e182ad803860d0200e1802c803860e0a00e18329803860c9e00e18325803860c8e00e18321803860d3e00e18320803860d0600e18163803860c5e00e18332803860a7e00e18333803860cc600e1829e8038604be00e18070803de149200f78051803de024e00f784e2803de06f200f781d9803de04e200f785328060a01c305dd0070c0acc01c300770070c01cc01c300750070c10a401c3028301bb4015e00520057832e8015e14a2005783328015e0a7e005783c18015e0fea005783338015e0cc6005783308015e0a7a005785848015e01ee0057803c8015e0e9a005780e18015e013a0057804f8015e00ae00e180708073e000e01cf807c8073e163601cf80ea8073e10da01cf843f8073e0d3a01cf82828073e039e02338101808ce07fa023384c4808ce03a202338329808ce0c8602338327808ce0c9606468101c19840407003f0101c03fc132101d1814b80746000e01d183ef807460d3e01d1832d807460c8201d18470807460d0601d1814e807460a3601d182f780746100e0a1280e7c1f7c039f065d00e7c2944039f077f00e7c1954039f065100e7c1934039f064900e7c1914039f0aa700e7c0d0c039f064300e7c1a84039f064700e7c1a54039f064b00e7c1a0c039f064f00e7c29d4039f065300e7c03fc131100e1802b80386084e00e18156803860a7a00e183c1803860cca00e1829f80386161200e180148038601ee00e183a680386037a00e1805380386013e00e180e18038600f200e1832e8038614a200e18331803860bba00e183fa803860cce00e1833080386054200e1816f80386053200e180708073e039e01d1842b807460d3a01d182578074606e601d1803780746050601d1813580746040601d184df807460a3a01d1843c80746058a01d1839980746126a01d18108807460bae01d182ec8074612a601d183c88074603a207088101c0dcc040702a10101c00fc0407019b0101c2164040708750101c15a4040705370101c0a74040706090101c1e44040700850101c0a54040701d70101c226408a901cf80de8073e014601cf804f8073e0cba01cf83308073e039e020381eb8080e0686020381328080e04be020381388080e14ca020380c18080e07060203801c8080e131e0203843a8080e0a3a03fc80e7c027c039f07df00e7c06f4039f00ab00e7c029c039f00a300e7c0274039f065d00e7c2944039f077f00e7c1954039f065100e7c1934039f064900e7c1914039f073500e7c199c039f066500e7c198c039f066100e7c1a84039f023100e7c194c039f020300e7c263c039f003f00e7c066c039f085900e7c21d4039f008100e7c0ec4039f056900e7c0a74039f051b00e7c0d8c039f033d00e7c2234039f025500e7c097c039f022900e7c0b64039f017900e7c1404039f036f00e7c21f4039f027900e7c2834039f029500e7c073c046705cb0119c08cc10a9020382748080e0cba020385288080e0efe0203832a8080e0ca2020383268080e0c92020383228080e0d420203804f8080e0fbe020380538080e013a020383d18080e0e6a020383338080e0cca020383318080e0cc2020384c48080e130e0203828e8080e11ae0203843c8080e10ea020381628080e0aca0203814f8080e0072020383558080e0552020381428080e0c3e020381ce8080e1426020383518080e04be020383208080e0d06020381608080e051a0203827d8080e0a52020384fa8080e10fa020383538080e07520203814b8080e03ae020381d78080e0e120203810180bd603ca02f581248212a058302830160c0ab4058307590160c0a4c058307090160c20b4058309530160c08cc058301f9031e40a1606c60285834a80a16067a0285811480a1604aa0285814680a1609f60285829480a1610fa028581aa80a16052e0285811280a1603d60864812ac1a5404ab0683012ac0d8c04ab02550142c1d64050b02930384408c60fbe02318327808c6134202318325808c604ca0231812f808c60c8e02318321808c60d3e02318553808c60c8202318138808c60bc602318532808c60d06023180c1808c614260231801c808c610ea0231814e808c60a3602318403808c612ce0231843e808c605460231814a8259201c300570070c109c01c302ad0070c14f401c307830070c199401c3053f0070c2c2401c300290070c03dc01c3074d0070c06f401c300a30070c070c01c306630070c177401c307f50070c199c01c306610070c0a8401c302990070c0a4401c300e10118c14540463032f0118c0bbc046303190118c2994046302650118c097c046302830118c083c046308670118c20b4046302f50118c08c4050b02330142c1d14050b071b0142c2584050b03290142c0b2c050b02970142c008c050b08cf0142c08ec050b09e70142c0c2c050b05f50142c17fc050b01f30142c185c050b02470142c2a0c050b01d10142c07941095) (ReplayFast.packedGroup 3 0x36300c2c1a84030b069500c2c073c030b028d00c2c146c030b022500c2c21d4030b06a700c2c01f4030b001100c2c14a4030b08b100c2c23e4030b018504494073e0cba01cf85288073e0efe01cf832a8073e0ca201cf83268073e0c9201cf83228073e068601cf83508073e0d2a01cf83418073e045201cf81b18073e0c5e01cf80538073e013e01cf80e78083e11ae020f801e8083e053a020f8107808be04da022f82fd808be045e08628107c18bc041f05dd0107c17ac041f079b0107c0a24041f01e10107c2174041f021b0107c0ae4041f02390107c0aac041f036f0107c2bb4127d01218331804860bba01218333804860cca0121814c804860522012180008048600060121814080486039e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7900c2c14f4030b074d00c2c028c030b00a700c2c2714030b02df00c2c0284030b009f00c2c02b4030b01bd00c2c0124030b012100c2c070c030b01ad00c2c0b1c030b065d00c2c2944030b077f00c2c1954030b065100c2c1934030b064900c2c1914030b07a300c2c199c030b066300c2c1984030b0aa700c2c0d0c030b037d00c2c0cf4030b) (ReplayFast.packedGroup 1 0xc2c2c24030b07f500c2c1e0c030b066500c2c14fc030b002900c2c015c030b055d00c2c0384030b))))
def a7 : List (Nat × Nat) := [(36,0x7102fc13a08e04600fe07803881800b60410100074032011), (43,0x7101fc0fc07c83c819a0c005101fc0c005a0208080032011), (112,0x1c407e03e41e40f0066830014407f03e01c00c005b0208080032011), (123,0xc680fc07c83c81e00cd05d82dc14407c0380104062011), (144,0xe204b023c0fc07c83c81e00e1066830014409203e012007c03c018008003c01c00c8048022009), (194,0x1c407f03f01f20f207083341800a204e01fc0c00480208080032011), (232,0x5d008c038419a0bb05b828813a09202480e006e022010006402200f), (257,0x7101000570248104032011), (280,0xd0c11e08c04401f20f207083341760a2049012007c03801b80c004402000e0064022008), (281,0x1f80f9070835419a0bb04e81f009001e), (352,0x55407c83601a00cd06482dc1520a4051024800c004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x997010dc001c04370001010dc000c04370277010dc0d8c0437033d010dc08a4043701e9010dc261c04370101010dc14740437093b010dc227404370877010dc22840437036f010dc28a40437029f010dc0b2c04370259010dc0aa404370765010dc0b04043701eb010dc098c0bd5012580928086e01fa08a08107c1994041f053f0107c1fd4041f06670107c198c041f06610107c0f9c041f03310107c0614041f03790107c0164041f05e30107c1c14041f09990107c0754041f06530107c0a44041f00010107c0014041f00030107c12d4041f064f0107c10a4041f064b0107c01bc041f06470107c03dc041f026b0107c079c041f06430107c1bc4041f069f0107c1904041f06830107c0ebc041f07590107c18f4041f045b0107c07e4041f07e70107c0aa412a500e1832e8038614a200e1829f803860a7a00e18152803860a3200e184e98038613da00e1846d803860eae00e1846b8038601c2020f802c8083e030a020f803c8083e01f6020f808b8083e1312020f80f48083e0ca6020f83208083e1342020f81078086e0fbe021b84368086e0d06021b800781d62041f05190107c1774041f053d0107c0a84041f02910107c0014041f00030107c1d64041f06830107c144c041f05150107c0bf4041f095f0107c23cc041f02830107c0b14041f03030107c20f4041f05c90107c084412a5011780808045e022e089c80f4c294403d303fd00f4c262403d3069f00f4c194c03d3064300f4c193c03d3064b0323406160cba0185827081a0201c305190070c236c01c309990070c26fc01c301010070c045c01c3089d0070c00d410dd005780148015e0cba005785288015e0cca0057829f8015e0f06005783fa8015e0f46005783338015e0cc6005783308015e0a7a005781508015e16120057816f8015e05320057802b803860a9e00e182ae803860ab600e182aa80386058e00e180d6803860ce200e182768038601c20185803c806160e9a018580e18061601420185804e80616013e0185805180616015a018580c780616037a018584e2806160092018580c2807a6057601e98003807a601f201e98436807a610fe01e9814a807a60a0a01e9814b807a603d2020f81f28083e0d3a020f81b98083e075a020f83828083e0452020f80f18083e0ca6020f83278083e0c96020f83238083e0c86020f834f8083e0c82020f83418083e14ea020f81628083e041e021b810d8087e04e6021f82e381e42043705dd010dc0b7c043705eb010dc0a24043701e1010dc1ccc04370835010dc086c043f02d3010fc183c043f01f304e14083e0846020f80a48272a03d3000700f4c01e403d3009d00f4c03e403d3087f00f4c0a5c03d3086d00f4c141403d3029500f4c063c03d3009f00f4c070c03d3065d00f4c294403d3077f00f4c195403d3065100f4c193403d3064900f4c191403d3066500f4c14fc03d307f500f4c1e8c03d3073500f4c199c03d3066300f4c198403d3053d00f4c18bc03d301e90107c081c041f03830107c1a8c041f020f010fc1904043f0683010fc0794043f051b010fc13ec043f03d9010fc1aac043f0595010fc166c0c0d01e582f180796052e01e582ee807960eb201e5853f8079615da01e5846b80796072e01e581d480796053a01e581138079612ca01e580f28087e043e0225833b808961242022582e5808960c2e022582fc8176a041f038b0107c05241395020781148081e0bde020782e382bda03d3029700f4c06f403d3009f00f4c070c03d3065d00f4c294403d3077f00f4c195403d3065100f4c193403d3064900f4c191403d3065700f4c1e0c03d307f500f4c1e8c03d3066700f4c199403d3066300f4c198403d3053d00f4c2a9c03d3034300f4c0df403d3033d00f4c190c03d306a100f4c08a403d3064700f4c1a5403d3064b00f4c1a0c03d3064f00f4c194c03d3020f00f4c1a6c03d3026d00f4c17ec03d30a6b00f4c07a4040f051b0103c21d4040f029f0103c01f4040f08650103c22c4040f021f0103c0b64040f017b0103c248406b501e9814b807a614fe01e98576807a60cee01e981ad807a606de01e98103807a603d2022581248212a041f02290107c0a5c041f05dd0107c0a24041f01e10107c086c041f08650107c07cc041f01f90107c07a4041f035b0107c007c0ce90185816f8061600ae0185858480616005201858070806160a7a018583c1806160cca0185829f806160e9a0185805080616013e0185805680616037a018580248061603860185803c80616058e01858331806160bba018583fa80616030a020f842b8083e095e020f81b98083e14ca020f80378083e0bd6020f82118083e04c6020f81448083e000a020f84e58083e05a6073280c2c0b7c030b005700c2c2c24030b002900c2c0384030b053d00c2c1e0c030b066500c2c14fc030b074d00c2c0284030b009f00c2c02b4030b01bd00c2c0124030b00a300c2c2714030b066100c2c06b4030b01c300c2c1c94030b00a700c2c0274030b007900c2c0b1c030b055500c2c156c030b055d00c2c153c030b065d00c2c2944030b077f00c2c1954030b065100c2c1934030b064900c2c1914030b066300c2c1774030b07f500c2c1cd4030b066700c2c18bc030b012100c2c0614041f02710107c08cc041f05eb0107c0a24041f01cf0107c0e74041f03830107c1a8c041f086b0107c1904041f06830107c083c044b02830112c20fc044b05d90112c0b6c044b02250117c08bc04ab04ef012ac146c04ab0a75012ac21d404ab06ab012ac22d404ab007d012ac14b404ab08b1012ac05b40db5022f814b808be14fe022f8576808be072e022f81d4808be0c2e022f83d9808be047207528112c178c044b087f0112c21f4044b00ef0112c0a54044b03a90112c2184044b02390112c0794044b070904334083e0706020f83c18083e0cc2020f80de8083e0386020f83928083e014a020f803c8083e0a7a020f81c88083e116a020f81c58083e1616020f84ec8083e1162020f80b681b6a039f066300e7c07840c3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2910110c03ec0443013d0110c027c0443009d0110c2c24044302cd0110c215c0443065d0110c29440443077f0110c1954044306510110c1934044306490110c1914044305dd0110c0a64044309eb0110c04040443051d0110c24ec0443089d0110c21dc044308a10110c0b2404430a290110c0a7c044302cb0110c0aa40443051f0110c0884044b02250117c0e74045f06a30117c254c045f02830117c1904045f01f30117c2134045f021d0422408960bc6022581148089603c60225841a808960de20225814b808961466022583c98089612f6022580bd81f1a044305e30110c0e2c0443041d0110c08a4044301e30110c20d4044306f103c94087e0006021f80028087e0002021f81488087e0cce021f82f18087e14a2021f83328087e0cc6021f84c48087e03d2021f83298087e0c82021f83278087e1342021f83418087e0c96021f813b8087e0eb2021f83238087e0c86021f84d68087e1426021f80378087e0442021f80f18087e04d6021f84d78087e0de2021f83f38087e0c7a021f81548087e03f20952810dc04f4043700fb010dc0494043701bd010dc0294043700a3010dc027c043702cd010dc197404370a51010dc1dfc04370655010dc19440437064d010dc192404370645010dc1cd404370667010dc198c04370661010dc0a8404370aa3010dc2a9c04370777010dc0d0c043702ef010dc190c043706a1010dc191c04370695010dc192c04370683010dc193c04370653010dc13a40437) (ReplayFast.packedGroup 0 0x110c00140443))))
def a8 : List (Nat × Nat) := [(43,0x3880fe07e03e41e40cd06002880fe0600208080032011), (112,0x58023811808804001f80f907903c016e0a204902000f806102080f80760370100074032011), (139,0xb002000c2055028008003a019), (146,0xb002000fe06102b8140040019), (194,0xe7e0fc07903c00f8070), (231,0xe203c81c20d706a027c13a092), (242,0x2aa04601f80f907903841760b705902a414409e04e82300f803b01b808003c019008803c014004), (244,0xed45a705101680ac054), (259,0xf207083341760b704f827412408e), (263,0xe204b023010007e03e41e40f0066828810007c03801840b40410100070032011), (269,0xe205041f80f907903341800a204e024810007f03e01c40c205a01f00f00700300100070032011), (271,0x3b507102c012c08f046022010007c83c819a0c0051027412408003881840b405602a012007c03c01c00c004001c00c8048022009), (272,0x2820fe07e03e41e40cd06002ec16e0a204e824810007f03e01c40c205502400f807803b01c00dc0640300100064022009)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e50023c0af4008f053d0023c0b7c008f09690023c2684008f06730023c0c54008f06530023c192c008f06470023c190c008f069f0023c1904008f06830023c015c008f09a50023c1774008f00e10023c1264008f00470090c247c024305630090c2cbc0243056f043a4011e0ba2004783218011e0a32004780008011e000a004780018011e135a004783ac8011e0c7a004784e48011e03f200478023804861426012181148048603be02188070c1c1401c307fb0070c06f401c301b50070c070401c305450070c06a401c30a3b0070c256c01c30a8f0070c281c13f10057830d8015e0efe0057832a8015e0ce6005783258015e0c8e005784d08015e0ca60057818a8015e036a005780e08015e0a8a0057829e8015e00ae00e181598038600ee00e180398038600ea00e184d680386162600e1824c80386035200e180c38038612b600e1801f8262200af0669002bc06f400af01c1002bc28f400af009f002bc151400af066b002bc0b9400af053d002bc0a8400af00570070c23d401c3091f0070c00fc01c3056305974015e013e0057828c8015e11ae005780de8015e013a005780508015e0542005780018015e1256005783ac8015e11a2005780048015e0ace0057843d8015e1312005785038015e01ae0057850581d820053053d0014c2c24005302990014c1984005306630014c1994005307f50014c1e0c0053053f0014c00a400af00570070c139401c303eb0070c0ce401c3063f0070c139c01c300790070c1d3401c3066f0070c028401c3009d0070c027c01c300a30070c029c01c3013d0070c016401c307050070c194c01c3064f0070c192c01c306470070c190c01c3069f0070c190401c306830070c048401c304df0070c215c01c300fb0070c072c01c300e10091c0dfc0247012300d6c0b1c035b01ad0107c12e4041f00070107c040c041f07f70107c21b4041f0505053a406b60cc601ad82ee806b614ca01ad8037806b60bd601ad8218806b604c601ad8144806b6000a01ad84e5806b605a6083c8091c199c024705e30091c072c024707f50091c0ce4024703eb0091c139c0247063f0091c19bc024700590091c1c14024706530091c193c0247064b0091c191c024706430091c1a7c024706410091c1a0c024700790091c19940247053f0091c198c024705dd0091c1e0c024706610091c2664024701d50091c0a44024700010091c0014024700030091c09dc024704b90091c10c4024707590091c0edc0247006f0091c0a0c0247021d0091c078c0247026b0091c1184024706f10091c1f9c0247063d0091c0aa4024701f90428404860fea012180148048600ae0121819c8048607d601218273804860c7e012183378048600b201218382804860ca601218327804860c9601218323804860c860121834f804860c8201218341804860a7a012183c1804860cca0121829f80486161201218272804860e9a012180538048601460121804f80486013a0121803c804860cce01218331804860cc2012180918048606fe01218090806b6000e01ad807c806b603a2087e8090c193c0243064b0090c191c024306430090c1a7c024306410090c1a0c024306670090c1984024302310090c09dc02410123804f8048e013a012380508048e0cca0123829f8048e0f06012383338048e0cc6012383308048e0a7a0123828c8048e13a6012384bf8048e033a012380c38048e11ae012381db8048e05460123814f8048e0eb2012381148048e10ca012380078048e00060123814b821f200af0029002bc199400af053f002bc198c00af05dd002bc1e0c00af07f5002bc199c00af0661002bc14f400af02a1002bc2c2400af0299002bc015c024702cd0091c0714024708570091c1d1c024700a10091c02740247009f0091c028c024700a50091c02b40247013d0091c06f4024700e10091c083c0247055d0091c0b1c0247012300d6c06b4043f09c5010fc1ffc043f088b010fc0b74043f007d010fc2c2c043f021b010fc087c044b00790112c03ec044b01790112c05ec044b0a350112c2284044b08f70112c0b14044b02c90112c15e4044b08410112c18b4044b05d90112c148c044b02250117c1e44045f02950117c23e4045f087b0117c0004045f00030117c1434045f06b104624089615460225814180d8a043f0379010fc10a4043f006f025a4086e020609908107c2c24041f06610107c198c041f06650107c1fd4041f07830107c00a4041f00570107c0714041f02cd0107c215c041f06670107c14f4041f07470107c0284041f009d0107c027c041f013d0107c0384041f00a70107c14fc041f02a10107c0a64041f020f010dc01e4043700fb010dc086c043f021f0112c001c044b01030112c1d5c044b086d0112c2274044b029d0112c0a54044b02c903c84087e0a7a021f83fa8087e0f06021f83328087e0a7e021f80148087e00ae021f80e28087e0cce021f83a38087e1612021f83308087e0cc6021f81668087e10ae021f80508087e013a021f804f8087e027a021f80708087e014e021f81078087e00f2021f810d8087e01f6021f832e8087e14a2021f814c8087e043e022583fb808960fbe022584cc80896132e02258436808960ca60225814a808960a0a0225832780896134202258325808960c8e0225832180896044a022f8341808be0c82022f834f808be0b22022f8338815d2044b009f0112c1fd4044b06670112c198c044b06610112c14f4044b02a10112c0a64044b0a750112c0b14044b02210112c01bc044b09350112c09ac044b05d903c8408860156022184d6808861616022184ef808860eb202218293808860a360a90810fc086c043f013d010fc03ec043f0125010fc029c043f00a3010fc027c043f009d010fc2c24043f02cd010fc215c043f065d010fc198c043f05dd010fc1cd4043f0667010fc1994043f0661010fc0a44043f0005010fc0884043f021f0112c144c044b05110112c0bf4044b03190112c21dc044b02830112c0b14044b09350112c20f4044b05d70112c084412a5) (ReplayFast.packedGroup 3 0x4783368011e0cfe004783fd8011e013e0047804e8011e0a32004784b18011e0c52004783358011e05ce004781728011e0a7a0047814c8011e008e005780038015e1636005780598015e01d6005784708015e1532005783ef8015e0ade005784df8015e1312005782ba8015e0ca6005783278015e0c96005783238015e0c860057834f8015e0c82005783418015e15da005783cc8015e1012005783158015e12e2005781598015e00e6005784d78015e0ebe0057833b8015e135a005784d18015e134a005780ff8015e03e60057830b8015e0c2a08328023c1fec008f077f0023c1954008f06690023c06f4008f01c10023c28f4008f009f0023c0284008f05190023c1514008f09630023c186c008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1002bc0a9400af0545002bc0a6400af01a7002bc04b400af075b002bc044400af063b002bc204c00af088b002bc21bc00af08ab002bc20ec00af05a7002bc060400af00df002bc005400af05b9002bc0b5c00af06fd002bc25ac00af06e3002bc25c400af03d3002bc0eec00af03c3002bc242c0795004783348011e037a004780e08011e147a) (ReplayFast.packedGroup 0 0x2bc06f400af01c1002bc28f400af01b5002bc027400af))))
def a9 : List (Nat × Nat) := [(20,0xe203f81f80f907903341800a20208080032011), (35,0x1c50a083f01f20f207803341800a204901fc0fa070030016808203e0100074032011), (43,0x1c50a083f81e00cf03f81f40e005b027813008203e0100074028011), (112,0x1d00d5e14107e01fc0fa04f022810407601d), (269,0xe202000c2049020806402c011), (272,0x5f82aa07102820c0054010406002000c804401e00a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef0007c05e4001f0a490007c0284001f009d0007c027c001f018f0007c06f4001f08850007c220c001f08e50007c2684001f06530007c048c001f00550007c0254001f008d0007c068c001f00bd0007c153c001f05550007c069c001f012d0007c003c020f08b30083c294c020f01410083c244c020f01a1048a402f6034600bd828c802f60a7a00bd8472802f60a8a00bd80fd802f6001e00bd82a6802f6023a00bd84ac802f60ac600bd8468802f6123e00bd800080142001f01a30007c165c001f05190007c14f4001f08e50007c0704001f05450007c02f4001f09f50007c247c001f000f0083c15bc020f054b0083c041c116900bd8289802f60b2e00bd828c802f6000200bd8001802f60a9600bd805e808ce02a20233848a808ce118202338097808ce0ae6023382c6808ce116602338356808ce036208d080fdc144c03f7000500fdc294c03f709f500fdc247c03f7000f00fdc002403f7056300fdc15bc03f709f700fdc1644165d01a382cb8068e0a3201a3829e8068e11ca01a380e08068e0a8a01a381508068e12be01a3843a8068e0ac601a380008068e000a01a380018068e0a9601a380838068e02a201a3845a8068e118201a382ac8068e025e01a382b68068e0b1a01a384598068e0d5a01a380d88234200ab01c1002ac05e400ab00ef002ac01e400ab0545002ac14f400ab0a49002ac063c00ab0883002ac054c00ab0885002ac165c00ab009f002ac146400ab08e5002ac06f400ab01b5002ac028400ab02a1002ac28f400ab0217002ac19b400ab01fb002ac000400ab0005002ac000c00ab014d002ac08c400ab095f002ac144c00ab022f002ac153400ab011d002ac256400ab08d1002ac014400ab005500d1c1ebc034707b700d1c244c034701a3046040146122a005180288245a045f0a3d0117c165c045f054b0117c08bc046701510119c04bc04670add0460408c60b2e023180bc808c60ac6023182a5808c6020e023180a8808c6116a02318460808c6025e07b680a6c0704029b01a900a6c27e4029b095b00a6c22bc029b072305034048e0382012383348048e02f2012380778048e00f2012382a28048e0a7a012385248048e031e012384418048e02a6012381728048e110a012382cb8048e037a012380da8048e015a012380518048e0142012380488048e147a0123809180536042e014d80a6808c6007202318012808c602620888810bc069c042f012d0445405360a8a014d829e8053600f2014d852480536013e014d828c8053611ae014d8048805360382014d80c780536110a014d82cb8053611ca014d8050805360542014d80fd80536000a014d800180536042e014d83b0805361302014d828980536045e014d808e8053612b2014d846880536122e014d80a6808c60d6a023182c682302045f06cb02a54085e0122021782cb8085e0a7a021784728085e0542021782b18085e0a96021780838085e02a20217845a8085e1182021784bb81eda03f7053d00fdc0a8403f708f500fdc1f7c03f7091f00fdc15bc03f7056305974048e0122012380e08048e0a8a012383d08048e0352012382c08048e12f2012383f08048e11de012384ad8048e0e4a0123828a8048e03360123829181ba2002b01c1000ac1514002b0029000ac258c002b0629000ac186c002b066b000ac0b9c002b02e5000ac14f4002b0b09000ac005402470a490091c1bb4024700990091c1884024702b30091c01dc024700750091c0adc024700950091c0234022301110091c170c024705c10091c0cb4024702f30091c0c24024701dd0432404460cfa0111811b8044602420111810780446016201118023804460ba201118061804460bea011180ef804460ca20111832a804460efe011183fd804460d260111833f804460b16066c8061c1774018702870061c085c0187094d0061c07ec07f1004782028011e08ce0047821e8011e0c2e0047830a81bca002b0029000ac258c002b0629000ac186c002b066b000ac19a4002b02e7000ac0b94002b0b09000ac0284002b009d000ac027c002b00e7000ac06d4002b01bd000ac011c002b02b7000ac0254002b0093000ac0234002b0091000ac0054018705c30061c17040187032d0061c0bcc018703090061c09e4018701dd041a400560a32001580e0800560a8a0015811b80056057a0015829e8005605be0015809080056000e0015858d800560162001580598005601d600158470800561532001583ef80056053e001582b780056018600158091800560ab6001580d380056025a00158088800560cda001584388005610de001584688005610760015833f800560afe0015800a808be0ff6022f83bf808be0caa022f8328808be044a022f8159808be00ee022f8016808be041e022f8072808be043e022f82d5808be02fe022f81e9808be0dc606fc8112c29dc044b0a5d0112c037c044b09150112c27dc044b08b30112c0684044b058d04894048e053e0123850e8048e0caa012383288048e0246022581598089600ee0225803a80896041e0225810f80896080a0225823380896087a0225830b808960c2a06f2810fc077c043f01eb02fa4083e07fe020f82318083e0872020f830b8083e0c2a06f280f5c177403d705d100f5c0a1c042901df80d68077e0c2e01df830a8077e0412076880d6c28fc0869018181dd806060d4a069e8091c27d402470a5d0091c0024024709150091c27dc02470591036840486095a0121824c8048608da012181cd8048609160121812d804860f66012182e8804860c2a012182ee804861462012182f58048603d60121849980486048a0121841a804860516012183bc804861206012182fa80486050e02168023c06f4008f009f0023c1464008f01c10023c00a4008f02e50023c0b9c008f02370023c186c008f066b0023c19a4008f02bd0023c14f4008f0b090023c28f4008f066d0023c19fc008f07fb0023c015c008f00470090c179c024305e90090c0c5c024306890090c2c6c024308e10090c2a64024309a90090c15bc0d31) (ReplayFast.packedGroup 3 0x4b84c48012e042e004b80258041e01ae0107852c81d6201730237005cc1ecc017308df005cc02e4020f02e10083c18f4020f09330083c1e14020f023d0523402f6038200bd829e802f60a8a00bd804c802f6037a00bd851e802f60cda00bd833f802f6014600bd804f802f6013a00bd811b802f6002a00bd802a802f6000e00bd8058802f6015e00bd853b802f60fbe00bd806f802f601ba00bd8557802f6042e00bd83d7802f60aea00bd80cd826fa00ab0317002ac12b400ab0361002ac0e6c00ab07b3002ac07c413f50015801c80056004a0015809882222001f01c10007c1514001f00290007c186c001f06690007c0b94001f02bd0007c14f4001f02df0007c1464001f00150007c01e4001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b81728012e05ce004b811b8012e12c6004b830d8012e0cd6004b815e8012e12d2004b818b8012e095a004b84d08012e062a004b83398012e00aa004b82458012e0ca6004b83258012e054e004b80128012e11d6004b80988012e0f76004b83238012e0546004b85218012e0c86004b814f8012e006e004b834f8012e0c82004b83418012e0172) (ReplayFast.packedGroup 0 0x4b85848012e0cd2004b851e8012e0cda004b833f8012e0ff6004b83bf8012e0caa))))
def a10 : List (Nat × Nat) := [(7,0x3f81f80f907903341800a203f81f40c00410100074032011), (10,0x11e03f813c07c037010007c032011), (35,0x1e40f0072033c17c0ba051024810807001d00b8058028), (37,0x38a17e0be04782200fe07e03e41e40cd060028810007f03e81c00c004801f00f006c0300100070032011), (40,0x5a02b00e806c01e00d805c014006), (42,0x1fc0fc07903c01a80cf0668320180070030012003c01c), (94,0x3f81f80f2078033c19a0c806283000fe07d038018009e04502080f806e0300100070032011), (97,0x1f20f007382f816e0b203800d805c028), (136,0xf907903c01c80cf066832018a0be0580288108070030011407403601700b005001e), (144,0x3e41e40f0072035019e0cd06402f814409204201c00c004801d00d805c01e), (145,0xe283f81f80c003f81f40f007103001300820370100074032011), (166,0x3ab1abc2fc17c07e01fc0fa06e03501a40c804f02080f807601d), (192,0x17e8b4e0f005402880e0028), (214,0x32f03e41e40f0075835017c0ae05102480e003a01b00b805801e), (239,0x32f03e41e40f007583901a80cf05f02ec1600a204902100e003a01b00b805801e), (245,0x3e41ce0be05d82dc12c036), (263,0x1e40f0072033c17c0b6051024810807001b00b8058028), (267,0xbf02000fe07d037016c09e03e), (271,0x65e07c83c81e00e406a033c17c0bb05b82c014409604902100e003a01b00b805801e), (274,0xbf044019e08003f81e80f005e02b013c092036018008003c01900b8044014004), (279,0x5f810007f03c01a40b4054027813009004501f00a0024004), (280,0x3f818007f03c01c40d206002c814009e04c024011408203e01800a0040004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c100d2c1634034b05a100d2c1ab4034b094500d2c22cc034b051100d2c145c034b01af0355402ee0b2e00bb8063802ee114600bb82a9802ee0176054a80d1c07040347017900d1c03bc0347007900d1c15140347053d00d1c29240347018f00d1c220c0347016300d1c22140347059700d1c027c0347009d00d1c0af4034701a300d2c27d4034b087f00d2c1f7c034b050500d2c13f4034b002100d2c228c034b00c700d2c1abc034b02ad00d2c147c034b0521047e4068e038201a382a28068e0a7a01a3803c8068e149201a380de8068e02f201a3810b8068e0e1601a380778068e031e01a384418068e02a601a380b18068e05ae01a384428068e0b2e01a380da8068e015201a3804f8068e013a01a3815e8068e000201a380028068e000601a381188068e00aa01a381178068e0b7601a3846f8068e0ace01a380d48068e020e01a3843d8068e052a01a380638068e09ea01a382848068e0e0601a384408068e05a201a382fa8068e048e01a380d180696034201a581ac8069606be01a581a3806961216035080d1c26840347065300d1c1c140347069d00d1c11ac0347049700d1c185c145d01a1812d8068604e2084280a5c0d640297034700a5c0ba40297035100a5c185c02970a4503794031e018e08a28083c05e4020f00ef0083c01e4020f00dd0083c009c020f07b70083c1c0c020f0abd01e04031e029600c783578031e0b1a08c0802ac144c00ab0511043b4012e001e004b80e08012e0a8a004b80148012e05ca004b81738012e046e004b84b18012e0c52004b830d8012e0cd6004b83348012e0a7a004b85848012e00960055815b80156012a0055804980156011a005580488015600aa00c780588031e015e00c780598031e020e00c785248031e000e00c781508031e05be00c7814c8031e013a00c7804f8031e036a00c780de8031e0fbe00c7853b8031e14ba00c784fa8031e018e01a1800e8068601be01a1806e80686052a01a182ad806860aaa01a1816380686034e01a1833680686116601a18112806860cfe01a18470806860a7601a1814e80686115601a1845680686059201a1816b80686034201a3812d8068e108601a381238068e0bea01a381688068e122601a380d1806960b1e06c480d1c19ec0347068b00d1c1b9c034709b700d1c0f44034703d300d1c28c4070101a1824f806860f2203708088c228c02230169037e4041e05660107803b8041e00ea01108063c001c018f009f0063c1f7c018f01bd0063c031c020f00a70083c0294020f009d0083c03ac020f02bd0083c29dc020f0a5d0083c27d4020f001d0083c037c020f00dd0083c036c020f02950083c02fc020f066d0083c01fc020f067f0083c0b0c020f00ff0083c1fec020f08790083c2164020f08b90083c14dc020f029f0083c15cc020f08b30083c0694020f0ad70083c041c0343017f00d0c193c0343065300d0c1c140343078500d0c15d40343024500d0c1abc0343011d00d0c228c034302d7044d405fe0c96017f84d3805fe0c8e017f84d1805fe135a017f84d28050e0bba014382e88050e03e60218808ec1c14023b0785008ec1a74023b0267008ec096c1085010780a18041e112a0107829081b9a017f05b5005fc16dc1165007f8336801fe0cfe00b88025c003c009701c10025c1514009700290025c0b94009702e70025c08dc0097061b0025c19ac009706690025c0af40097053d0025c2c24009702df0025c02640097009d0025c027c009700a30025c02ac009700c70025c06d4009701bd0025c28f40097066d0025c19fc0097004b003fc0acc00ff0077003fc01cc00ff0075003fc01fc017f00bd005fc001c017f00b1005fc02bc017f00b3005fc03ac017f09a9005fc02fc020f05550083c069c020f012d0083c085c020f063b0083c204c020f017f0083c037c020f09130083c223c020f019f0083c1b94020f04f50451402fe0a7a00bf8003802fe0fbe00bf8075802fe038200bf851e802fe0a8a00bf815e802fe020e00bf805f80476137e011d808e806860aea01a180128068611d601a1801b806860db201a182838223a017f01c1005fc28f4017f00ff005fc04bc017f00bf00d0c15cc03430add00d0c22e40343081300d0c24dc0343063b00d0c26e4034308c300d0c1e04034302e100d0c1b840343068700d0c0d04034303d300d0c079c1265011d8366804760da2011d848a8047609e6011d827f804761146088e8083c1f7c020f08e10083c2164020f053b0083c03fc020f06d70083c1c64020f08ab0083c1c9c020f01a5037e402f606c200bd8245802f6081600bd8236802f6088200bd82f2802f60bba00bd80f9802f60b9200bd80eb802f6103600bd840f802f604fa06f6803fc2c2400ff0669003fc28f400ff066d003fc19fc00ff02e5003fc0b9c00ff0237003fc186c00ff066b003fc1f1400ff0015003fc015400ff0007003fc02c400ff00af003fc01fc017b02c7005ec04b4017b0217005ec204c017b017f005ec2a3c017b09b9005ec1c14017b09b7005ec096c017b0653005ec179c017b0261005ec193c017b064b005ec191c017b0643005ec284c017b0aa7005ec09c40305007f83ef801fe0ff6007f851e801fe057a007f803f802f6007e00bd84df802f6131200bd82ba802f60d3a00bd8547802f60ca600bd839d802f60c9e00bd8165802f60c9600bd8323802f60c8600bd834f802f60eea00bd83bb802f603e209fa803fc1f7c00ff08e1003fc216400ff052f003fc14ec00ff00ff003fc01fc017b09bf005ec1c64017b0199005ec22ac017b01a503c04012e1612004b80148012e0cd2004b80e08012e0a7a004b82a28012e0132004b80de8012e147a004b83368012e0cfe004b80da8012e0146004b804f8012e013a004b80078012e0c36004b83358012e05ce004b81728012e017a004b80258041e000e010780578041e01660107853b8041e14ba010783ef8041e003a0107806f8041e01ba0107810b8041e0f5e0107805c8041e01fe010782b982162017309bf005cc15d40db1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1a58487806960a3e0894805dc02440177008d005dc024c01770095005dc0adc017709a1005dc194c017702d7005dc165c01770545005dc14f401770a49005dc06d4017700e7005dc0274017701c1005dc0af401770001005dc001401770003005dc052c017701af005dc02ec034b001d00d2c21ec034b029500d2c142c034b01a500dcc1544037308df00dcc1c0c037301b900f3c168c01c901a582cb80696057a01a582a58069602a201a584608069605a201a582d1806960bea01a5807280696048e01a580d0829ea01770597005dc027c0177009d005dc02ec034b087b00d2c0374034b01a500f3c152c03cf054d00f3c147403cf056300f3c27dc10ed01af855e80f02034b01bd00d2c0544034b) (ReplayFast.packedGroup 2 0x5f80e08017e02f2005f80778017e00f2005f82a28017e0a7a005f85248017e031e005f84418017e02a6005f80b18017e110a005f82cb8017e014a005f804f8017e013a005f815e8017e0346005f80498017e0122005f805d8017e13ea005f843f8017e0fbe005f82828017e09fa005f84518017e0042005f80638017e00be01a58357806960282))))
def a11 : List (Nat × Nat) := [(37,0x3f81f80f907903341800a203f81f40e00600208080032011), (42,0x23005801c0080032013), (47,0x1fc0f2072033c19a0c8060028810807f03e81e00e2060027812008a0410100070032011), (63,0x3c81e007203801680ac054009002800c004), (92,0x74003901680ac054009002800c004), (94,0x1f20f207803341900b005101c009003601700b005001c), (95,0x2fc08003f81cc0dc05e), (131,0x1fc0ec067832018007f03c01c80e206a034819009e04802080f807402c014008002200f), (136,0xe006d035019009802c00e0034014004), (142,0xe046af07603581a80cf0668328118060), (161,0x7c82f81760b705782a412c036), (165,0xfe079039019e0c806002f814409c042012008202e01600a003c01c), (191,0x32e03e417c09601d00d805c028), (208,0x3b01c20cf066832813a08c), (215,0x76032009003a01700b0050023)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf0012c0094018b08830062c2214018b01630062c054c018b08e50062c04fc018b05190062c1f94018b08a30062c29a4018b06af0062c1ecc018b03450062c0e14018b01f104fd40026005200098334800260096000980778002600f200098007800260cbe00098528800260efe0009832a8002605ca0009817380026046e000984b1800260c3600098335800260a7a000985848002605320009825c8002609620009833980026063a00098531800260a8a000980e3800260c96000983d980026012e0009804e800260146000980c7800260f3200098570800260f3a0009852c80026151a0009814880026000200098002800260886000983ac800260c7a0009820780026001200c58283803160bbe00c582e48031606ca00c584fd8031603e200c581cf80316128e00c582468031603f200c584108031610a200c581068031605a600c584d18031602fa08848025c003c0097065f0025c00a4009702e50025c0b9c009702370025c258c0097061b0025c19ac009706690025c0a8400970b090025c0a64009703e90025c0cd4009704db0025c138c009704e50025c0cdc009704b70025c1a04009705450025c1ecc009700070025c02bc009700b30025c03ac009700590025c26a4009707050025c194c0097064f0025c192c009706470025c190c0097069f0025c1904009706830025c012c018b02b30062c01dc018b00730062c01d4018b042b0062c120c018b045d0062c177c018b05c90062c0764018b00bb0062c128c018b037b0062c1464018b0a6f0062c1d64018b06770062c0a3c018b01d30062c07fc018b08270062c2124018b0925037b4012e066e004b819a8012e07d2004b832f8012e09c6004b83408012e00b2004b83828012e0ca6004b83278012e0c96004b83238012e0c86004b834f8012e0c82004b83418012e09d6004b80758012e000e004b826d8012e04b6004b829e8012e0532004b83cc8012e00a6004b804e8012e008a004b804b8012e0136004b81718012e056e004b83de8012e0082004b81bd8012e04e2004b80f88012e10b6004b81da8012e058a004b81308012e10b2004b801d81a620083053d0020c0a84008302a50020c14640083091f0020c2094008308e10020c0b14008307930020c0a7c0083085b0020c20d4008302c90020c0a8c10e1000f80148003e05ca000f81738003e046e000f84b18003e0c52000f830d8003e0cd6000f83348003e057a000f829e8003e1612000f816f8003e001e004180258010600f2004180e18010601de004180bc80106018a004180038010601620041805980106018e004180d280106149200418311801060a6a004182a080106012a004180488010603720041853b8010614ba004184fa80106003a0041806e80106114600418020805a6033e016980b4806ee01fe01bb80c5806ee037601d784418075e110a01d784638075e027e01d782c78075e0b5a01d783578075e116601d782ac8244a01ff08e1007fc2a6401ff00ff048a406e6008a01b980c4806e611ca088480d2c001c034b017900d2c03bc034b02bd00d2c0274034b009f00d2c063c034b01bd00d2c27f4034b0a5d00d2c27d4034b07df00d2c220c034b088500d2c0074034b00dd00d2c0094034b013f00d2c02fc034b01a300d2c163c034b015700d2c1abc114501a3832e8068e0ce201a384988068e0dce01a384dc8068e0f6601a381a18068e070601a380f8827ea018f01c30063c14f4018f05430063c1464018f0a490063c027c018f018f0063c2394110900c580bc8031601de00c580e18031600f200c5832e8031614a200c583bf803160caa00c5825780316134200c5818c8031608b200c5818d803160ce600c58329803160c8200c583d9803160c9600c58341803160c8e00c583218031600be00c585538031613f600c580f880316073a00c5804a80316026200c58311803160f6a00c583db80316031e00c58569803160b3a0882802fc14f400bf0299002fc150c00bf0a49002fc027400bf0799002fc2b8400bf0001002fc000c00bf000903ac4012e046e004b81508012e0532004b81f38012e0662004b826c8012e030a004b825a8012e0666004b812d8012e00b2004b80038012e0166004b80758012e0f66004b83828012e0ca6004b83278012e0c96004b83238012e0c86004b834f8012e0c82004b83418012e15da004b80258017e00ee005f80398017e00ea005f82148017e0902005f822d8017e0c2e005f830a8017e0de6005f805d8017e06f2005f828c8017e00be00c58171803160f7a00c5841280316045600c580f780316094200c58537803160cee00c581248031603a600c580ff8212a017705c9005dc177c01770075005dc0acc017701d7005dc17940177092d005dc26f4017705ff005dc1bdc0177027d04974017e056e005f80038017e0a7a005f814c8017e0a86005f828c8017e0132005f804e8017e013e005f83158017e11c2005f83ac8017e11ae005f801b8017e092a005f811680eca009703330025c14f400970a770025c0274009700450025c2924009705350025c150c00970a990025c0de4009702c50025c09c4009701830025c216c009703b30025c0b8c0097009503114003e0052000f81728003e05ce000f811b8003e12c6000f83148003e0c36000f83358003e0cd2000f815e8003e0a7a000f85848003e05be000f82a28003e0382000f80078012e0096005f803c8017e01de005f80bc8017e1492005f804e8017e013e005f80c78017e037a005f84428017e1106005f82cb8017e05ae005f80b18017e02a6005f802f802ee000e00bb8057802ee016600bb8560802ee0dde00bb853b802ee14ba00bb809f802ee018a00bb84fa802ee0fbe00bb800e802ee01ba00bb8012802ee10b200bb814a802ee114600bb805f802ee13f200bb814f802ee008200bb8515802ee017600c7815b8031e012200c780bf8031e122a00c783278031e058600c783298031e0f0a00c7812280472017701c1005dc02fc01770545005dc085c017707af005dc15cc0d99) (ReplayFast.packedGroup 3 0x3b8325800ee0c8e003b8321800ee0d3e003b8320800ee0d06003b83cc800ee00a6003b804e800ee008a003b8020800ee06fe003b8138800ee13f6003b80f8800ee076e003b8062800ee05c6003b842d800ee058a003b8130800ee10b2003b801d81a62018b01890062c0114018b009d0062c14f4018b00970062c14d4018b05410062c06e4018b08e50062c05bc018b01750062c181c018b06e304634010604b60041829e801060a860041804b8010601360041817180106056e0041802081ef2004b00070012c03bc004b00790012c0af4004b053d0012c0a64004b05450012c071c004b00970012c0274004b009f0012c063c004b07990012c29dc004b0a5d0012c27d4004b07df0012c0074004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9811b8002612c600098335800260cd20009815e8002616120009814c80026001e000980258002600f2000980778002600120025800380096016200258057800960166002584d480096004a003b819d800ee07d6003b819c800ee0c7e003b8273800ee09be003b8337800ee04b6003b83d9800ee00b2003b8275800ee0e0a003b8329800ee0c9e) (ReplayFast.packedGroup 0 0x260052000981728002605ce))))
def a12 : List (Nat × Nat) := [(4,0x7f03f01f20f206683001440600208080032011), (47,0x55406002100fe05002781140820300100074032011), (93,0xbf00f9079033415e0ad054828813a0920420104062011), (99,0x6001fc0e206e028012408a041018008003a019), (127,0x46022c04901c00d804001e00c8050022006), (209,0x7f03f01e40f006a033c19a0c003e01c80d4066032018003c01c009002800c004), (220,0x8882000e206e028012408a0380180080032014)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7068086c0a64021b04bf0086c0f6c021b06850086c193c021b064b0086c191c021b06430086c1a7c021b06410086c1a0c021b002903cc4035e0a8a00d785558035e00be00d7818f8035e07b600d781908035e0d0a00d783418035e0c9e00d783208035e0c9600d7834f8035e0c8e0642806ac0b9c01ab02e5006ac0c5c01ab04a5006ac12cc01ab0315006ac0f5401ab00b7006ac19b401ab0ac3006ac19fc01ab0683006ac1fec01ab0641006ac1dfc01ab069f006ac195401ab0643006ac19cc01ab064b0323402be0a8a00af80de802be036a00af8051802be013e00af829e802be054200af816f802be0cc200af8331802be0cca00af83fa802be0f0600af800a802be0bba00af80d4802be147a00af831d802be0cda00af816e802be161600af80cc802be033600af803e802be0cfe00af83a0802be0ff600af80578035601aa00d7806b804361402010d829d804360b72010d83838043610ee010d81418043604fe010d813d80436116a010d81dd804360bea010d816a81b6a01af0663006bc177401af09b1006bc12fc01af03a1006bc104c01af0367006bc262401af0283006bc0b1c01af0a11006bc073c0bd500d582a280356014200d5855580356063e00c5804f80316014200c581508031612be00c582c082cba015f0b0f020540096037a0025805180096013e0025804e800960a7a0025807480096094a0025826380096063e0025826280096097e002581ed80096064200258336800960cfe002583fd800960efe00258342800960c9e00258325800960c8e00258321800960d3e00258320800960d0600258012802be05ca00af8173802be0cd600af8407802be046a00af806a802be01ae00af83d9802be13f200af824d802be005200af84fa802be052a00af827e802be015e00c581b380316018a010d81d080436012a00378475800de148600378283800de006e07588062c178c018b07930062c07c4018b01e30062c208c018b09650062c0a7c018b029d043a402be064200af825f802be0f6600af8262802be0cda00af833f802be0ff600af832b802be063e00af84d8802be094a00af80de802be013e00af829e802be05be00af828c802be123e00af843a802be0ac600af82b7802be165e00af8505802be053e00af834d802be058e00af8048802be047200af85238123a005302910014c0004005300050014c000c0053063d0014c104c0053023b0014c0a0c0f4d00258262800960cda0025833f800960ff60025832b800960a8a00258190800961362002580de80096036a0025805180096013e0025829e80096054200258330800960cc600258332800960f060025800a800960bba002580d4800960c76002581d08009605ba002585858009603360025803e800960826002580c3800960e82002581418009606ce0025850880096039e069a8004c14f4001300290004c19a40013066b0004c186c001300090012c03b4004b00250057c01e4015f01cb0057c02bc018b00c50086c043402370097008dc14d402370757008dc01140237013b008dc29dc023700dd047440436013a010d809e8043614ee010d806e823a2018b065f0062c2944018b053d0062c12e4018b09a10062c1514018b06530062c025c018b013d0062c0454018b0a030062c2284018b06110062c03f4018b010d04c4402be001200af8012802be039600af803c802be005200af8334802be01da00af8172802be05ce00af811b802be12c600af8314802be0c3600af8335802be0a7a00af8584802be025200af80bc802be156e00af84d0802be0ca600af8025802be0cba00af818c802be07ae00af822c802be063600af8528802be0c8200af83bf802be0d0600af832a802be00be00af8339802be0c9600af8323802be0c8600af805780316149200c58311803160a7e00c5815b80316012a00c5804980316012200c5850980316145a09a28057c1974015f0a510057c2684015f06530057c05e4015f01290057c03b4015f02cd0057c0b7c015f02990057c0274015f013d0057c063c015f01bd0057c1e64015f093b0057c1844015f01250057c2214015f00050057c0b14015f01010057c2624015f02d30057c1034015f05770057c177c015f08b30057c0b740e65004b80e58012e0a7a004b82a28012e012e004b809e8012e031e004b80de8012e0c22004b80078012e1106004b84428012e017e004b80a98012e02b6004b80d88012e1456004b82d0822ca004b00290012c19a4004b00090012c03b4004b09630012c186c004b02e50012c14f4004b0b090012c00940097065f0025c0fa4009703350025c138c009704e50025c0cdc009704b70025c1a04009705450025c0724009700070025c040c009700590025c1c14009706530025c193c0097064b0025c191c009706430025c1a7c009706410025c1a0c0097003b0025c01dc009700730025c01d40097042b0025c120c0097045d0025c02ec0097037b0025c046c0097091f0025c04ec1139003b814c800ee012e003b804e81e62004b00290012c19a4004b00090012c03b4004b02e50012c0b9c004b02370012c258c004b06290012c186c004b066b0012c14f4004b0b090012c0714004b01290012c009400770007001dc040c00770ab7001dc02bc007708e9001dc0acc00770077001dc01cc00770075001dc04f40077013b001dc1d5c00770859001dc14d40077029f001dc1bb400770099001dc0adc00770095001dc023400770041001dc011c0077020f001dc00ec009705d10025c1774009706510025c0854009706550025c0a240097077f0025c267c009707fb0025c155c0097066d033f401060612004181878010612de0624801dc011c0077021f010740096038a0025829e80096062e002584d080096096a00258259800960ca6002582a2800960cda0025833f800960ff60025800780096027a00258524800960132002583108009605660025803b80096056e0025804a8009608da0025820580096148a0025830b81ec2001f01150007c1844001f01250007c04341311) (ReplayFast.packedGroup 3 0x68300cfc1904033f01bd00cfc28f4033f066d00cfc19fc033f07fb00cfc1dfc033f065500cfc1944033f064d00cfc1924033f01b500cfc02a4033f029100cfc0004033f000500cfc0604033f05df00cfc0a0c033f013b00cfc0f8c033f045300cfc2acc033f05c900cfc11f4033f020d0426405a6037a016980da805a615aa01698067805a601a209e4809dc28f40277025d009dc0994027707a7009dc233c02770239009dc08ec02770253009dc0944027705f5009dc17ac027705ff009dc0b54027702c7009dc0a4c0277007f009dc04bc02770add009dc1b9c02770341009dc0f4c027707bf01e14046e037a011b80da8046e013e011b81508046e05be011b80d48046e1402011b831d8046e05ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19f81738067e046a019f83138067e0cd6019f82a28067e036a019f804f8067e0a7a019f816f8067e021a019f83c38067e016a019f805b8067e15b6019f80b48067e033e01a584fa8069610fe01a580068069601a201a585048069601be01a5806e80696004201a583d4806960a7601a584058069600fe01a582b7821d2033f009d00cfc2b0c033f) (ReplayFast.packedGroup 1 0x19f80508067e05ca019f804e8067e01aa019f84078067e037a019f851e8067e0cda019f833f8067e0ff6019f83bf8067e01ae))))
def a13 : List (Nat × Nat) := [(4,0x3f81f80f907903341800a20208080032011), (7,0x1c08d5e16004001fc0fa06102f0140040019), (18,0xa083f01f20f207803301800a204001fc0e0060028813c0900410180080032011), (20,0x55407c83c01c20cf06603241080700260064022009), (27,0x2aa04780fe05e02780f804001f00c804401a004), (29,0xaa80c004202000a004f02281040780380180080022008), (32,0x3c017c09303800d805c028), (37,0xd5e0e406001fc0fa07103701840bc05002080c0040019), (87,0xe205041f80f907903c01980a204001fc0fa070030013c0900410180080032011), (98,0x5040fa07803901800ac054024010407602000e806402c012), (106,0x38a11007903c01980c805101c009e0480180080032011), (107,0x1ac02380f0066030014408403f81f40e005002781140820300100074032011), (134,0x6b008803e41e00cf066032414409204201c00c0050027813008a0300100064024011), (141,0xa083f01f20e805c02000fe07d027813407c03b01c0080032016), (157,0x5f81f20f207803a01c80e106a033c1920a2049022010808003f81c00c805402780f807402c00e004800c004), (180,0x14107f033c18008003f81f409e04d022810407c03b01c00c0040011), (207,0x1c50a083f81f20f207803301800a204902000fe07d03801800a004f024010407c0300100064024011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78300e5c198c0397066100e5c14f4039701bb00e5c21f40397087500e5c0a5c039706f900e5c0a7c0397033f00e5c0e040d4501bb8132806ee0ff601bb83bf806ee0caa01bb8328806ee0c9a01bb8324806ee0cc201bb829d806ee11ae01bb82dd806ee05b601bb82d9806ee0cc601bb82ee806ee0fea01bb8332806ee0a7a01bb8150806ee052201bb8002806ee000601bb80c0806ee050601bb83d3806ee152a01bb841f806ee047601bb849b806ee042601bb8108806ee0bfe01bb8165806ee12ee01bb84a9806ee052601bb858c806ee017201bb82e4806ee138a038e80d8c19140363066100d8c235c0363066700d8c198c036302df00d8c0dc40363077700d8c0d040363035300d8c1a840363069500d8c1a0c0363010d00d8c1a8c0363027900d8c08a40363079300d8c06c40377087500ddc0a7c0377007b00ddc20d40377089500ddc184c0377018100ddc0734037701f90465406c6052201b18002806c6000601b180c0806c60c7a01b182e4806c603f2095280d2c0b6c034b066300d2c1774034b07a300d2c199c034b01ad00d2c0694036305e300d8c17140bb501a581b88069604ca01a480d6c172c035b05cf00d6c257407dd01a5816d806960cc601a582ee806960fea01a583d1806960cce01a585538069606a601a582f0806960b9e01a582ed806960b7e01a582de80696105a01a581418069612ba06a480c3c19b4030f067f00c3c1fec030f077f00c3c1954030f04ad00c3c0f54030f036100c3c1104030f067300c3c192c030f064700c3c190c030f069f00c3c1904030f010d00c3c0e6c030f01f10581405a60cc20169846b805a60cce01698331805a605be01698268805a607c2016981b6805a60d2e01698255805a6089a01698327805a60c9601698323805a60c860169834f805a60c8201698341805a6021a01698509805a603e201698580805a6015e0169843e805a610ea0169814b8196a015f02910057c0014015f00030057c26b4015f063d0057c1724015f01f904a9400a6037a002980da800a601460029804f800a60cd200298332800a60a7e002983c1800a60fea00298333800a60cc60029829e800a605be00298252800a6063e00298262800a6097e002981ed800a6097600298336800a604ca0029833f800a60ff6002983bf800a60d0a00298327800a60c9600298323800a60c860029834f800a60c8200298341800a6021a00298509800a604f200298114800a6015e00298014805a60f26016980b48061e06ce018780f182bd202d3009f00b4c028402d3066500b4c14fc02d3066100b4c14f402d302a500b4c27a402d3018700b4c160402d3091f00b4c15bc165d00af81ed802be098a00af83fa802be051a00af8057805a606ce016982e28035a021b06650086c06a4021b06610086c0a84021b09c50086c263c021b04f90086c00e40e8100d783338035e0cc600d7813c8035e03e200d7858c8035e105600d784ee8035e03c200d78137817aa015f00a10057c1994015f053f0057c1984015f053d0057c0a94015f09e90057c061c015f05810057c274c0ebd00258004800960a7a002581508009616120025814c80096004a00af8171802be038200af8263802be09b200af81f3802be066200af80c2802be096a00af8199802be01d200af8132802be00b200af8382802be0ca600af8327802be0c9600af8323802be0c8600af834f802be0c8200af8341802be01aa00af804e802be149200af829f802be0a8600af8332802be06f200af8172802be05ce00af8335802be046a00af812e802be0f6600af8578827ca004b053d0012c2c24004b00250057c2924015f06230057c14fc015f05450057c150c015f02b70057c1e0c015f00950057c024c015f04a10057c1364015f03790057c19ac015f03b30057c2bcc0901002580048009616120025804e80096004a00af80578035e098e00d781f38035e066200d780c28035e066600d7802c8035e0e0a00d783298035e0c9e00d783258035e0c8e00d783218035e0d3e00d783208035e0d0600d5806a8035e13ea00d7843d8035e0006092a806ac004c01ab000d006ac2bb401ab0759006ac000410fd00af8584802be001200af8012802be036a00af804f802be013a00af8050802be0a8a00af80578035605ca00d583358035601aa00d784078035e02d200d7815b8035e012a00d780498035e011a00d780488035e034a00d780868035e0ffa00d784b98035e065a00d781798035e061200d781898035e01ae01ad857981dda034b051100d2c0cac034b031f00d2c0bc4034b030700d2c0c44034b09ff00d2c2bcc05d5010d81728043605ce010d806a80436046a010d8407804360c4e010d8335804360a8a010d829e8043605be010d8086806960f0e01a5805a80696016e01a5856d80696158601a58341806960c8201a580d2806b6000a01ad8583806b614a601ad84fa806b6001a01ad8067806b601a201ad8504806b60fd201ad841d806b60a7601ad80d3806b610ea01ad82b7801fa034b020f00d2c011c034b05d100d2c030c034b05f500d2c067c034b077f00d2c1954034b065100d2c1934034b01ad00d2c1924034b061700d2c2914034b020900d2c24840301019f833e8067e0ff6019f83498067e0cfe019f82c5819b2021b04c50086c0434033f066d00cfc1dfc033f067f03fd405a60cd601698173805a605ca016980de805a6036a01698055805a601520169804e805a60a7a0169816f805a6033e0169814d805a606420169817b805a60f0e0169805a805a6016e016980b480696156201a5856d80696156601a5818980696061e01a581808069612ea030880cfc0284033f02e500cfc0274033f00d500cfc203c033f01bd00cfc28f4033f066d00cfc19fc033f07fb00cfc1dfc033f00d700cfc19ac033f009f00cfc14f4033f02df00cfc067c034b055300d2c13c4034b032b00d2c0c7c034b07df00d2c0bac034b078700d2c05a4034b029100d2c0014034b0adb00d2c0c44034b02fb00d2c0bfc034b0ac500d2c0a0c0f4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b85248006e036a001b80048006e057e001b80148006e1402001b82d98006e0cda001b833f8006e0ff6001b83bf8006e0caa001b83288006e0c9a001b83248006e003601d385668074e0b7601d3816d8074e0a7601d385568074e037a01d380568074e015601d380518074e013e01d3804e8074e014201d383318074e0bba01d383c18074e0fea01d383308074e054201d3816f8074e02d201d380c38074e034a01d380e58074e10ae01d3834e8074e10d201d3816e8074e126e01d384bb8074e137e01d385958074e12ba042080e5c14f4039707f500e5c1e0c0397066500e5c14fc0397009f00e5c028c039700a500e5c06d4039701bd00e5c2ab403970a0100e5c14ec0397053900e5c16cc0397066d00e5c19fc039707fb00e5c1dfc0397065500e5c19440397064d00e5c1924039702df00e5c061c039701b100e5c1984039708d700e5c16ec039705b900e5c02740397066700e5c198c039701cb00e9c190403a7096d00e9c1a0c03a7010d00e9c074c03af0b0500ebc21f403af087500ebc1dac03af0b2f00ebc22d403af029700ebc0a7c03af007b00ebc255403af033f00ebc225403af02d700ebc056403af038f00ebc0e2403af090b00ebc1b6c03af07eb01ca4074e052201d380028074e000601d3831e8074e047601d383d38074e050601d381f78074e071201d380f882c0a039707fb00e5c1dfc0397065500e5c19440397064d00e5c19240397064500e5c14ec0397066500e5c06a40397) (ReplayFast.packedGroup 0 0x1b85848006e0a7a001b80128006e0cd2001b83328006e0a7e))))
def a14 : List (Nat × Nat) := [(13,0x3f81f80f9079030014408003f81f40e006002881200820300100064024011), (18,0x7f03f01f20f206002880fe070030013c0900410180080032011), (20,0x14107e03e41e40f006803301800a204001fc0fa07003001380980480208080032011), (87,0x17e0aa80f906482dc15a08400c8044012006), (106,0x554088014009e04d0180080032011), (107,0x3880f207083601a00cf04f8274128092), (134,0xafc1c40bf05f023c11804902000fe07d03c01c80c004801f00f007002000f8064024011), (180,0x35807102fc17c08f04602200f9078033814409204001fc0fa072038018009c04801f00f0070030016008003801900a004802200c), (195,0xe205f82f811e08c03c81e00cf064028812408003f81f40f0072038018009003e01e00e005802000e0064024011), (207,0x1c0c1e40f007303900e0064), (210,0x17e83880f907803401920c005102140ea070030010406002c0100070032011), (214,0x1c4078030014a08503a81c00820300160080032011), (216,0xbf41c40bf05f025011e08c03e41e00cf064828813809204202000fe07d03901c00c004801f00f0070030016009004001c00c8050024011), (221,0x7402d387102fc11e08c03e41e00e1067832414409d04201fc0fa075038010405802000c8048022009), (229,0x38814107f03f01f20f2078038419e0a204202000fe07d038018009a04802080c005802000c804802200c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x718003801c60cd200718332801c60a7e00718524801c6013e007183ef801c61636007180de801c6036a00718056801c601460071804e801c60142007183c1801c60fea00718331801c60cc20071814c801c60382007180d4801c6040600718093801c6140200718078801c60a76007182d9801c611f20071843f801c611c20071846b801c60cda00718006801c600260071837c801c600fa0071833f801c601720071849b801c60fc2007182be801c60c5a00718291801c600e20169835882312024f06670093c1994024f06630093c26c4024f04c50093c12fc024f04bb0093c19b4024f067f0093c1fec024f06570093c2624024f09c50093c1604024f03a10093c0d9c024f02790093c08a4024f01f10093c078c024f05e30093c2c64024f0b030093c2be4024f01e10093c09bc0d3500cd829e8033601d600cd80668049e098e012781f38049e0662012780c28049e0666012782fe8049e00b2012783328049e0e0a0127829f8049e0ca6012785248049e0c9e0127804e8049e0c960127806a8049e0c8e012783418049e0c860127834f81902019b00eb0066c001c019b02bb0066c14f4019b02990066c1514019b0a490066c0274019b009f0066c29dc019b07df0066c0094019b02e50066c17f4019b078d0066c1e74019b04c50066c0f6c019b06830066c19b4019b06410066c19fc019b069f0066c1fec019b06430066c1dfc019b06470066c1a14019b064f0325400960a7a002582a2800961492002580de80096036a0025804f8009603820025815d800960cc200258331800960cca002583c18009603520025851e800960c76002583368009600fa00258470800960a76002585008009616220b0c800dc14f4003702a1000dc2c2400370299000dc009400370669000dc198400370665000dc1fd400370783000dc14fc00370a49000dc027c003700a3000dc006c019b02e30066c0704019b04d90066c0f9c019b03310066c0614019b04b50066c1354019b02650066c0974019b00590066c1c14019b06530066c193c019b064b0066c191c019b06430066c1a7c019b06410066c1a0c019b01270066c0de4019b0af10066c0ecc019b09e70066c09dc019b00390066c0b2c019b08750066c146c0e19001b829e8006e004a001b83348006e0cca001b829f8006e1492001b80de8006e014e001b80518006e013e001b804e8006e0f06001b83fa8006e0cce001b83318006e0cc2001b80048006e1612001b816f8006e003600cd82638033609b200cd81f380336066200cd80c280336096a00cd826a8033604ca00cd812e8033600b200cd8382803360ca600cd8327803360c9600cd8323803360c8600cd834f803360c8200cd834180336024e00cd81bc80336034a00cd846b80336026600cd80d68033602d200cd822d80336036200cd83f380336112600cd83ac80336000600cd849e80336019a086c80d8c14940363052900d8c10a40363063d00d8c0a0c036301cd00d8c08ec0f4d01ad8146806b60b8a01ad83a4806b601ae01ad81d9806b6100e077a80d2c12d4034b04d900d2c0974034b033100d2c1384034b029d00d2c1474034b00d700d2c0ecc034b09c500d2c263c09f101698321805a611ae01698057805a610fa0169843a805a6052e065a800dc14f400370025000dc19a400370665000dc14fc00370a49000dc06f4003701b5000dc02b4003700ab000dc027c00370783000dc198c00370661000dc0024003702a1000dc2c24003701a9000dc00a400370a01000dc16cc003705b9000dc19b40037067f000dc006c02d3051300b4c145402d3098300b4c0c5402d307df00b4c1db402d3062d00b4c001402d3078100b4c0bec02d305b100b4c1fb402d30283054a4006e004a001b83348006e1612001b80048006e0a7a001b83328006e0a7e001b85248006e0052001b80da8006e1402001b829c8006e03a6001b82d98006e0cda001b833f8006e0ff6001b83bf8006e0caa001b83288006e0c9a001b83248006e0b76001b816d8006e0a76001b85568006e0036016980de805a6015a01698055805a601460169804f805a6014201698331805a60bba016983c1805a60fea01698330805a605420169816f805a602d201a580c380696034a01ad80d6806c610ae01b1834e806c610d201b1816e806c6126e01b184bb806c6137e01b18595806c612ba042080d6c14f4035b07f500d6c1e0c035b066500d6c14fc035b009f00d6c028c035b00a500d6c06d4035b01bd00d6c2ab4035b0a0100d6c14ec035b053900d6c16cc035b066d00d6c19fc035b07fb00d6c1dfc035b065500d6c1944035b064d00d6c1924035b02df00d6c061c035b01b100d6c1984035b08d700d6c16ec035b01a900d6c0274035b066300d6c072c035b001300d6c0034035b013300d6c1a0c035b064100d6c06ec035b087f00d6c2c14035b087500d6c0a5c035b06f900d6c1dac035b08b500d6c0a7c035b06bd00d6c0cfc070101a5816d806960cc601a582ee806960f4601a5833380696034a01ad80d68075e04ba01d781b88075e0bc601d782e28176a03a700190565405a60a7a01698334805a60cca0169829f805a614920169804f805a60cc2016980da805a614020169829d805a611ae016982d9805a6155a016980de805a601460169804e805a60f06016983fa805a607c20169834b805a60c9e01698325805a60c8e01698321805a60d3e01698320805a60d0601698099805a6159a01688099c004c0267000d03ac400a6094a0029825f800a609760029812e800a200370025000dc19a400370665000dc06a40037053d000dc14fc00370a49000dc06f4003701b5000dc02b4003700ab000dc028c0037009f000dc1e0c00370009000dc2c24003702df000dc0afc00370029000dc2804003705b3000dc16e4003705bb000dc19b40037067f000dc006c026705130099c1454026705590099c1574026709830099c1f7c026700550099c1db40267062d0099c00c4026708b50099c1e04026709610099c04cc03a705b100e9c22f41019) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x71855c801c61492007184d8801c6098a0071809e801c6001e00718336801c60cfe07fa800dc00240037053d000dc2c24003702df000dc006c00e300070038c033400e306690038c198400e306630038c199400e306670038c1e8c00e307f50038c1e0c00e3053f0038c292400e3009d0038c027c00e307df0038c01c401e304c70078c136401e303e70078c061401e300f100b4c016402d308f900b4c21fc02d3070500b4c0a5402d3000d00b4c006402d3001300b4c005c02d3029700b4c194c02d3045b00b4c0de402d3064f00b4c179402d3064b00b4c191c02d3064300b4c1a7c02d3065b00b4c190402d308e100b4c1a0c02d3029d00b4c088402d3080700b4c259402d301e300f2401c60a7a) (ReplayFast.packedGroup 2 0xe301c50038c03b400e301290038c01c4019b04c70066c0f9c019b03310066c0614019b03330066c0164019b07050066c194c019b064f0066c192c019b06470066c190c019b069f0066c1904019b06830066c0354019b01390066c0494019b08a10066c1844019b01010066c042c137d00718094801c6038a0071829e801c60a8a))))
def a15 : List (Nat × Nat) := [(13,0x1fc0fc07c83c81800a203f81c00c00410180080032011), (18,0x1c407f03f01e40f006001fc0fa078030013c0920410180080032011), (20,0xa083f01f20f207803301800a204001fc0fa07003001380980480208080032011), (56,0x3f01e40f0066030014407f038018409e0410180080032011), (147,0x71023c11c07903c01980a204902400fe07d03801800ac0540270130040019), (153,0x554026804401a006), (233,0x3880c003f81f409a04101800b4048011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33811a800ce008e00338107800ce0ba200338061800ce033e003382fa800ce0efe003380ef800ce0caa06508016c1514005b00a10016c2aac005b01bd0016c0274005b02e50016c0b9c005b00b50016c1e1c005b00e90016c0704005b00750016c01cc005b00770016c0acc005b002d0019c1e34006702f70019c0c24006706250019c0c04006702ed0019c177c006702830019c1724006705e50019c207c0067084d0019c1e2c006701f30019c0a44006702950019c0c3c00670aaf0447400b6037a002d80e0800b6147a002d8336800b60cfe002d8173800b605ca002d805b800b6016a002d83c3800b60bfa002d82a2800b600ea002d8039800b600ee002d8159800b60a7a002d8044800b601e2002d8082800b60c4e002d8407800b6046a002d8019800b6093e002d801681012006702b30019c0414006702350019c02dc006700b50019c04240067002d0019c11f4006704530019c124c006706170563400b6037a002d851e800b60142002d8555800b6036a002d8051800b6013e002d804e800b601d2002d816f800b60216002d8019800b6005a00c980678032601a200c9850480326107600c9829d80326101600c980d3803260192010f85978043e054e07ba8085c042c021f00010087c0084111d010b81418042e147a010b809d8042e0522010b83848042e111e010b81498042e01be010b806e8042e042e010b84468042e00fe010b82b98042e0ada08588064c06f401930a3d0064c06d40193009f0064c0274019300e90064c0b7c019300c90085c0004021700210085c21d4021708790085c223c0217056f0085c033c021700d10085c2cbc021701a7041d4042607fe010981f78042607f20109830b82b1a020b04410082c102c020b046d0082c122c020b04990082c07f4020b01f30082c089c0ea100f18050803c6155600f18051803c605ce00f18172803c6016e00f1805a803c60f0e00f182fe803c6002a00f18059803c60c4e00f18407803c6046a00f180788041608420105823e8041607560105824f804160c2e0105830a80416045607b08078c028401e30aab0078c028c01e300150078c02cc01e300f10082c03ac080900f18050803c6155600f180de803c6036a00f1804e803c601d200f18078804160a760105850480416020a01098000804260042088e8082c0a0c020b0a3d0082c04ec020b02910082c1c24020b088f0082c0a4c020b00df0082c0374020b02170082c2234020b019b003f403c6014600f1800a803c6013e00f1846b8032201d7034b0075c0e2401d7008b01fc40326037a00c9851e80326013e00c9816f80326050600c9809d80326052200c983848032610ea00c9843c80326052600c982b780326116a00c9859780326020a00c9808780326034e00c98064803ae025a00eb848e82502016704ad0059c11b4016703610059c12640167039b0045c08ac15e5008980de8022603820089851e802260a8a00898050802261556008980da80226015a0089805180226013e008981738022605ca0089805b80226016a008983c3802260bfa008983d080226035200898500802260c760089829d802260a62008980448022e011600b38157802ce0a4600b38287802ce016600eb8073803ae0ca600eb84e0803ae0c9e00eb84d0803ae0c9600eb8313803ae0c8e00eb84d1803ae134a00eb830b803ae135a00eb830a803ae03e608328073c1fec01cf01c10073c1c1401cf0a070073c2a3c13f100b3800a802ce033200b3846b802ce150a00b38373802ce02b209548058c19ac016302e70058c0b94016301c10058c15140163053d0058c26c40163031f0058c1314016304bf0058c0f6c016303210058c104c016304710058c1114016307050058c19b4016305c90058c19fc016307fb0058c1dfc016306850058c193c0163064b0058c191c016306430058c1a7c016306410058c1a0c016300710058c1294016300b10059c02cc01cf0a8f0073c2bb401cf00e70075c1bb401d700990075c269401d702b70075c023401d701f30075c126c01d701fd03a84039e01d600e780038039e136200e780e08039e0a7a00e7804e8039e013e00e780de8039e163600e785038039e13f200e784478039e093600e7814a8039e03fa00e782f081cf200e305df0038c0b9c00e302e50038c097400e302830038c189c00e3080f0038c08d400e3081f0038c213400e306170038c185400e307b30038c07dc00e307090038c08fc00e305f50038c093c04ad002f80e0800be0a8a002f803a800be00e6002f803b800be0566002f829e800be0542002f816f800be0cc2002f8331800be0cca002f8333800be0f06002f8480800be0dda002f82ee800be0352002f804f800be01ce002f80da800be037a002f831d800be147a002f80cc800be0336002f803e800be0e82002f8038800be01d2002f8500800be0236002f829d800be11c2002f846b800be10ea002f843b800be005e00f1845a803c6021200f1830e803c601c600f18597803c6062a00f1814180bea01c700c90071c04b401c500718066801c6082600718238801c6088a0071810b801c603e6007183b7801c603fa0071816c820c200370009000dc14f400370b09000dc006c00e301c50038c01c401e306690078c199401e307830078c1cc401e3013d0078c03c4021704c70085c0614021700f30085c2aa4021700590085c0494021709bf0085c044c02170101044e403c60cd200f183c1803c60a7a00f180e2803c60cca00f18398803c6037a00f180da803c6027a00f18055803c6013e00f1804e803c60a7e00f18331803c60bba00f18330803c6059a00f1842b803c6132a00f180d4803c607e200f18401803c6137e00f18066803c6153600f18500803c601e600f1808c803c615f600f1829d803c60b6600f182dc803c60ee600f180ac803c611ae00f18336803c6025600f1833f803c60f0200f183f5803c60eda00f18289803c6008600f18367803c610da00f1843f803c6001a08c48066c26c4019b04c50066c2624019b066d0066c19fc0ff5) (ReplayFast.packedGroup 3 0xb090016c00bc005b02e50016c0b9c005b066b0016c02c4005b05fd0016c1e1c005b002d0044c1bb4011300990044c0adc011300950044c0234011300330044c0104011301050044c2aac0113011f0044c189c0113080f0044c08d4011301b30044c1fa40113020f0044c011c0113066d0044c17440113067f0044c030c011307fb0044c17d40113077f0044c077c011306550328400b60566002d803b800b600e6002d803a800b60bfa002d8044800b60f0e002d82a2800b60142002d801680326155600328044c0a6c0113032b0044c0c54011302ff0044c0c1c011302fb0044c172400e100338173800ce05ca0033815b800ce012a00338046800ce012200338059800ce008200338313800ce101e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2983fa800a60a7a0029814c800a60052002f8101800be163601268016c0704005b05450016c006c005b00750016c01cc005b00770016c0acc005b00090016c14f4005b) (ReplayFast.packedGroup 0 0x2980e0800a60a8a00298334800a60cc200298376800a601460029804f800a60142))))
def a16 : List (Nat × Nat) := [(13,0xfe07e03e41e40c005101fc0e00410180080032011), (20,0xfc07c83c81e00cc06002880fe07d038018009c04c0208080032011), (22,0x3f81f80f9079030014407f03e81c00c004f0208080032011), (25,0x38a0f907903c019e0b005101fc0e0064030012008203f01700b005001c), (56,0xe283e41e40e106783241600af0548290144092), (69,0x1c20cf05d82bc13e09d), (89,0x1e00cf06401c00c004801d00b803c01c), (102,0x7903c019807002d01580a804c), (113,0x14e06701fc0b6050027813408c00e), (115,0xe806af0bf01fc0fa06402a013c08203b), (117,0x1e00e106782ec15007001700a003c01c), (130,0x3c019e0c805801c009003a01b00b8058028), (132,0x3c81e00e406783141760b0054028812407001b00b8058028)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f834f8013e0c82004f83418013e04ca004f812e8013e0f66004f80278014e05660053803b8014e00e60053803a8014e0856005382418014e08ba005382e4801c2009f04c90027c03a4009f04e50027c1514009f053d0027c0354009f00530027c0274009f0aab0027c025c009f037b0027c0b8c009f06330318400b61612002d8003800b6066e002d819a800b607d2002d8271800b60cbe002d8340800b600b2002d8382800b60ca6002d8327800b60c96002d8323800b60c86002d834f800b60c82002d8341800b609ca002d82a2800b60012002d8264800b60a7a002d816f800b60532002d8330800b60cc6002d8332800b60cce002d83c1800b60bba002d80168013e059a004f80798013e0232004f80e48013e10ae004f83a38013e013e004f809e8013e036a004f808a8013e11b2004f844e8013e137e004f81628013e0206004f83ae8013e096e004f829d8013e05b6004f846b8013e126a004f80998013e0f1e042a8016c1e0c005b06670016c198c005b03370016c0cd4005b03e90016c138c005b065f0016c1a04005b00590016c1c14005b06530016c193c005b064b0016c191c005b06430016c1a7c005b06410016c1a0c005b04e50016c1514005b04c90016c14f4005b02990016c136c005b002d0027c10ac009f00430027c026c009f002f0027c0284009f04d70027c2aac009f037b0027c178c009f004f0044c09e4011302290044c07c401130b190044c078c01130b030044c078401130af90044c09a40113026f04db4013e0146004f804f8013e0f06004f83308013e0a7a004f81da8013e071a004f801c8013e04ee004f843a8013e0a3a004f828d8013e137e004f83868013e0afa09668021c0acc008700730021c01d4008704830021c00a408b9002f829e800be0136002f804e8006a005b04db0016c1e0c005b06670016c0cdc005b03350016c0fa4005b04e30016c197c005b06810016c0164005b07050016c194c005b064f0016c192c005b06470016c190c005b069f0016c1904005b06830016c14f4005b02ad0016c01dc005b095d0016c026c005b004f0016c0274005b037b0016c006c005b04d70016c00b4005f008b0017c07c4005f04830017c2a04005f0b03022e400b6014a002d804f800b61326002d8051800b6000a002d803b800b60f06002d8330800b609c6002d819a800b60a7a002d81da800b6071a002d801c800b610ea002d828e800b60a36002d8599800b60e1a002d82be8259a003700e9006a4001e0012000785848001e05be0007800d8001e05660007803b8001e00e60007803a8001e000e002d8166800b6038a002d8016800be098e002f80c2800be0666002f8214800be0902002f822d800be00b2002f82ef800be0052002f82e4800be0e0a002f8173800be0cd6002f82fe800be1382002f825a800be0c4e002f8141800be103e002f8426800be03ee002f80f9800be0e12002f8121800be0482002f811f800be0bea002f8127800be0e66002f83bc800be0bda09088016c001c005b01c50016c0b34005b001b0016c01d4005b00730016c01dc005b02b30016c0024005b0b090016c1514005b002d0017c0b94005f02e70017c19a4005f066b0017c03b4005f01290017c00bc008701190021c17f400870a050021c1dcc008701b70021c0adc008700950021c0234008700910021c1fa4008700410021c04140087066d0021c189c0087080f0021c08d40087067f0021c083c008700470021c1fec008705d10021c1dfc008700c30021c1954008705f50021c194403bd002f82a2800be038a002f829e800be1362002f8262800be0826002f8238800be088a002f8336800be0cfe002f83fd800be001e002f809e800be0dda002f804c800be091e002f815b800be011a002f80f9800be0936002f80fe81d42005b05450016c0b34005b08570016c0714005b06610016c198c005b06650016c1e0c005b06ed0016c1774005b01a90016c027c005b00ab0016c04f4005b01b50016c06f4005b08030016c0fc4005b09950016c0334005b09bf0016c2a6c005b01190016c2bec005b0a010016c040c005b07e90016c059c005b01590016c14ec005b066d0016c19fc005b07fb0016c1e04005b09890016c1db4005b06530016c010c005b064f0016c2684005b064b0016c115c005b064704d64001e00360007803a8001e00e60007803b8001e0566000780048001e161200078003800b6098e002d826c800b60666002d8214800b60902002d822d800b60bbe002d82e4800b60052002d8335800b60bfa002d8038812d2005306630014c199c005301f30014c089c005301fd0014c242c005308310014c1dc4005305f7040e4001e00360007803a8001e00e60007803b8001e0566000780048001e0a7a000785848001e0a8a000780e08001e005a000783348001e0cc2000783318001e0cca000783338001e0fea000783c18001e0dda000780508001e013e000780518001e0156000780568001e036a000780de8001e0052000785568001e14020007829d8001e0b66000782dd8001e0cda0007833f8001e005e0007800380226040600898470802260fbe0089814f8022600fa0089801c80226126e0089816580226011200cf80588033e019200cf858e82caa019306d3045e402c601d604208044c13440113036d0044c2c64074d002f8584800be0b66002f8336800be0cfe002f83fd800be0efe002f832a800be0ca2002f8326800be0c92002f8334800be0cc6002f816f800be005e00898044802c6019200b1817d802c2019302db0064c198c019305dd0064c1994019306610064c0a84019302830064c2a54019307e10064c0b64019300c90067c20fc019f08690067c099410ad00c98141803260cc600c982ee803260cc200c9810880326103e00c98427803260b9200c982e6803260e1200c9821a8032603b60a268058c199c016304210058c0604016300eb0058c190402190089818a8061a005f05dd0017c12ac005f04790017c1134005f041b0017c07cc005f05c90017c0a0c103d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f82fe8013e1382004f80748013e096e004f83138013e009e0073826d801ce0232007380e4801ce00a600738159801ce00ee00738039801d600ea008982158022609060089822e802260bbe00898141802260c2a0089830b802260b92008983d880226103e0089842680226056e008980fb802260e120089812080226047e008983b9802260bea0089812780226059607788029c03a400a7053d0029c035400a7009d004b4013e005a004f81728013e05ce004f80038013e1612004f80048013e0992004f82fe8013e096e004f811a8013e0cd6004f83348013e066e004f819a8013e07d2004f82718013e0cbe004f83408013e00b2004f83828013e0ca6004f83278013e0c96004f83238013e0c86) (ReplayFast.packedGroup 2 0x780048001e161200078003800b60992002d832f800b607d2002d819a800b609c6002d8272800b6066e002d8340800b60a8a002d802c800b60e0a002d8329800b60c9e002d8325800b60c8e002d8321800b60d3e002d8320800b60d06002d80168013e05ce004f83348013e0cd6))))
def a17 : List (Nat × Nat) := [(3,0x3f81f80f907903001440700208080032011), (13,0x2aa044009e04d0180080032011), (20,0x1c407e03c01980b805802bc15a0a9), (23,0x155018004f026810407c03c0180080032011), (33,0xe203f81f80f006602e015207e0380104062011), (41,0x1550180080027813408203c0180080032011), (88,0x1e00cf05d82a00e006001700a003c01c), (100,0x72030017c0b405602a013803c012)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x661000bc2544002f0035000bc03d4002f018f000bc027c002f009d000bc1e0c002f07f5000bc14f4002f0179000bc1ce4002f00d5000bc005c00fb0069003ec01dc00fb0029003ec290415bd0077832e801de14a2007783bf801de0caa00778328801de0c9a00778324801de060600778353801de078a00778341801de0d3e06408034c197400d30a510034c1dfc00d306550034c194400d3064d0034c192400d301370034c0ef400d306a50034c1a0c00d3069f03204005e03860017803c8005e0cca001783308005e12a2001780c78005e0e86001780ae8005e0cba001780de8005e0f060017851e8005e0ce2001780bc8005e0e5a001783958005e01ea001780528005e013e0017829f8005e0fea0017829e8005e0532001781568005e000a001785858005e1326001780a48005e0f1e001780a08005e026e001783d78005e11ce001782b48005e165e0017800b801a61372006981c980df2006b065d001ac2944006b077f001ac06f4006b018f001ac02a4006b0665001ac14fc006b0783001ac1fd4006b0735001ac199c006b0663001ac1984006b01c3001ac01e4006b053d001ac26c4006b04c1001ac0f74006b0323001ac132c006b0685001ac1c14006b0671001ac193c006b064b001ac191c006b0643001ac1a7c006b0641001ac1a0c006b003d001ac266c006b0075001ac26b4006b00350034c11d400d3017b0034c1fbc00d30a230034c1f1c00d307810034c29fc00d307170034c146c00d3052d0355400d60646003581ee800d60cba00358528800d60efe00358342800d60c9e00358325800d60c8e00358321800d60d3e00358320800d60d0600358265800d60ce2003584d8800d60e0a003580de800d6031e00358053800d601460035804f800d60cce00358332800d60cc600358330800d6044e00358014800d6089200358008800d600ee00358392800d60f02003580b6800d60fe2003580ab800d600d200358458800d60a6e00358417800d611060035803e800d6006a0874803bc0c8c00ef03dd003bc197400ef0a51003bc1dfc00ef0685003bc193c00ef064b003bc191c00ef0643003bc1a7c00ef0641003bc1a0c00ef00a7003bc028c00ef0087003bc021400ef019d003bc252c00ef0369003bc259c00ef008b050940046059e001182958004602be00118390800460c2e0011844980046055e0011804180046002200778490801de12ce007780ee8284a00eb01bd003ac029400eb009f003ac1e0c00eb0665003ac198c00eb0661003ac070c00eb0079003ac14f400eb02ad003ac001400eb09d9003ac2c2c00eb08fb003ac050400eb0781003ac05b40fd9003d832e800f614a2003d83bf800f60d0a003d8327800f60c96003d8323800f61362003d8382800f6037a003d80c7800f60156003d8053800f6013a003d8332800f60a7e003d83c1800f60e6a003d8333800f60cc2003d80e1800f600f2003d829e800f601de003d80bc800f61106003d8442800f605ae003d803a800f6135a003d801e801de089200778592801de00520a40801ec164c007b00ef001ec297c007b0157001ec2b4c007b0725001ec0664007b05a5001ec0214007b0081001ec252c007b003d03ac401d601de007580e1801d600f2007580c7801d602f200758442801d61106007582c9801d6037a007583c1801d60cca007580a0801d61616007583f681e02009f00790027c1994009f01c30027c1984009f09510027c06f4009f01b50027c063c009f009f0027c14fc009f06630027c1774009f07830027c14f4009f02a10027c06a4009f09270027c0dd4009f07250027c013c00eb00f5003ac058400eb0a01003ac186400eb0955003ac1d2c00eb053b003ac14e400eb05b3003ac16ec00eb02d3003ac05ec00eb01d3003ac19b400eb0a95003ac1c8c00eb0937003ac25dc00eb0989003ac194c00eb064f003ac192c00eb0647003ac268c00eb09af003ac00a400eb0a9104d64013e05be004f829e8013e00f2004f83c18013e0cca004f80e18013e0cc2004f84a88013e037a004f804f8013e031e004f80da8013e06ea004f80128013e0352004f83928013e124e004f80548013e0cce004f83318013e1362004f8027801d600e60075803a801de0562007780bd801de0e26007784eb801de0f8e007784ea801de0e160077800f801de150e00778001801de0a360874803ac01e400eb0665003ac070c00eb0661003ac254400eb01bd003ac06d400eb018f003ac029c00eb009f003ac14fc00eb0663003ac177400eb0077003ac03e400eb00750044c16cc011304730044c1f24011300290044c058c088d007583c1801d60cc2007580e1801d60cca007580d4801d60e4a00758493801d60cce00758336801d600ea008983918022605a6008983bf802260c0e00898375802260d0a0089816b802260c9e0089832582c9200ef0783003bc01e400ef0665003bc070c00ef0661003bc254400ef01bd003bc06a400ef0725003bc06d400ef0927003bc029c00ef009f003bc0b7c00ef0ac9003bc0a0c00ef0075003bc155c00ef055b003bc16cc00ef05b50593401d61362007583c1801d60cc2007580e1801d60cca007580d4801d60e4a00758493801d60a7e00758331801d60bba0075829e801d6054200758336801d60e46007583bf801d60d0a00758327801d60c9600758323801d6134600758014801d6135e007580b1801d61252007583e4801d613ca0075836f801d60dba0075854a801d6162a09368014c083400510073820a801ce135a00738336801ce0c8e00738391801ce0c96007383bf801ce0d0a064e8027c0ab41651002d84cd800b6097a002d83bf800b60cda07228012c1e0c004b00790012c1994004b01c30012c1984004b09510012c06f4004b01a90012c1c94004b01b50012c249c004b018f0012c027c004b053f0012c198c004b053d0012c0a84004b00ef0012c05e4004b00250016c28f4005b063b0016c2214005b02170016c2c2c005b019b0016c01f4005b07030016c2304005b07410016c13dc0da9) (ReplayFast.packedGroup 4 0x137065d004dc29440137077f004dc195401370651004dc193401370649004dc1a9401370423004dc03d401370079004dc1994013701c3004dc198401370951004dc06f40137018f004dc02ac01370783004dc1fd401370735004dc199c0137053d004dc05cc01370725004dc0664013707b7004dc1cac0137057b004dc169401370275004dc02040137034d004dc00e40137008b050940266077a0099832e8026614a2009983bf802660caa00998328802660c9a00998324802660d4a0099834f802660c82009982168026608460099829e8026600f200998332802660386009983308026612a20099804f80266026e009980de80266031e00998051802660a7e009983c1802660fea0099839a802660cce00998394802660b2a009980a2802660b32009983c4802660d56009981a6802660a3a00998045802661426009984e280266131e04f88044c03d4011300790044c1994011301c30044c1984011309510044c06f4011300ab0044c0294011300a30044c027c0113009d0044c14fc011307830044c198c0113053d0044c0a84011302990044c0ab4011300050044c2c2c011309930044c23ec011301490044c1e3c011301370044c21fc0113000d0044c004c011309df0044c01f4011309c70044c1ac4011308c50044c05ec011307ef0044c1c2c0dfd007d828f801f60a420894800bc01e4002f0665000bc070c002f))
def a18 : List (Nat × Nat) := [(8,0xba055409604781e40cf05f02ec15e0a905102480e206501f00f007603701800b4032011), (11,0x7101fc0fc07903c01980c005c02880fe07c03c01c40c004f0208080032011), (18,0x1c407f03f01e40f006001fc0fa07803881a80c004f0208080032011), (20,0xe203f01e00cc05c02bc15a0a9), (22,0x79033819806a033019009c04c), (26,0x38814107f03f01e40f006602e014407f03e01c40c004c0208080032011), (30,0xe805540e205041fc0fc078033017007f03e01c409e04c0208080032011), (39,0xe203f81f80f907903c01980c003f81f40e20600208080032011), (52,0x2aa84601f80a805102480f80380140080032011), (57,0x79033015006a0330190098028), (58,0x3a01bb438814107f01fc0e20410148080032011), (59,0x15541f80ac05102480f802c), (62,0x25003801800a4046008), (68,0xe203f81f80c003f81f00f0071030013809a0410148080032011), (76,0x7101f80cf06002bc1500a203f81f00f0071032818009a0410140080032011), (77,0x1c407f03f01e40cf06002bc1500a203f81f00f0071033818009a0410140080032011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f80278026600ea009984c4802660ca600998327802660c9600998323802660112009984d18026603e6009980148026601d609ae8044c05ec01130a230044c1c2c144900758089801d60202089c8027c063c009f00a70027c1cd4009f07290027c0574009f05950027c1664009f08830027c1aac009f00ad0027c05ec009f051d0027c2624009f06530027c193c009f064b0027c191c009f09a30027c00a4135d003d832e800f614a2003d807d800f600f2003d8332800f60386003d8330800f612a2003d809e800f6024a003d80de800f6036a003d8052800f6013e003d804e800f60a7e003d83c1800f60fea003d829e800f60532003d809b800f6153a003d8080800f603d2003d84c4800f60c82003d8329800f60d06003d8327800f60c96003d8323800f6135a003d8002800f60c6a003d83c7800f60a0a02208008c2c24002300090008c001c002300790008c1994002301c30008c1984002309510008c027c002300a50008c04f40023018f0008c06d4002301bd0008c005c002302cd0008c215c0023001f0008c197400230a510008c1dfc002300fb0008c0494002300a70008c028c0023053f0008c198c002305dd0008c1e0c002307f50008c1cd4002306670008c14f4002309b10008c0f74002303230008c132c002306850008c1c14002306710008c193c002300750008c192c002304170008c191c002306430008c1a7c002306410008c1a0c0023003d0008c266c002300350008c11d4002302270008c07cc002300290008c1124002300110027c287c009f09890027c265c009f01010027c2c6c009f02910027c2274009f04a70027c254c009f02a90514400d60cca003580e1800d60cc2003584a8800d6037a003580c7800d601520035829f800d60f0600358331800d602f6003583f7800d61446003583a5800d6110a003582c982b4a003f0665000fc14fc003f0663000fc1774003f0783000fc070c003f0079000fc14f4003f0375000fc0fc4003f001f001ac058415f5001f83c18007e0386001f807d8007e024a001f83328007e0a7e001f84ca8007e1542001f83308007e0352001f83928007e124e001f803c8007e0a7a001f84d88007e0d0a001f84c48007e0c9e001f83918007e0c96001f83368007e141e001f82d98007e13c6001f83f48007e02f6001f84668007e026a001f84d18007e088e001f801482a72002f0007000bc01e4002f0665000bc070c002f0661000bc2544002f01bd000bc063c002f00ab000bc02a4002f009f000bc14fc002f0663000bc1774002f0783000bc199c002f0009000bc14f4002f0b09000bc0b7c002f004f000bc1974002f0035000bc03d4002f0017000fc0224003f00a1000fc0264003f00cf000fc026c003f017b000fc288c003f0713000fc275c003f07c7000fc007c01d309d50074c1c2c01d3072b0074c1d2c01d3015d0074c2b4401d307030074c1b9c01d3051b04704033e00f200cf80e18033e0cca00cf83308033e12a200cf80c78033e014200cf807a8033e0cba00cf85288033e0efe00cf832a8033e0ca200cf83268033e0c9200cf80de8033e015600cf80538033e013a00cf829f8033e0f0600cf83fa8033e0e6a00cf83338033e0cc600cf829e8033e03e600cf80148033e019e00e98074803b601d600ed84d7803b608aa00ed8353803b600ee00ed8323803b60c9600ed8327803b60ca600ed8569803b602e600ed8392803b6033200ed8395803b6010e00ed82d2803b6033a00ed8040803b6154e00ed801c803b601160a128075c03d401d700790075c059401d700190075c02b401d706190075c21b401d702a90075c0b4c01d702910428403a6089e00e98567803a602ca00e980b98220a019f065d0067c2944019f077f0067c1954019f06510067c1934019f06490067c01e4019f06650067c070c019f06610067c2544019f01bd0067c063c019f00a70067c028c019f009f0067c14fc019f07830067c1fd4019f07350067c199c019f053d0067c1614019f05870067c1ca4019f015d0067c1654019f01450067c1664019f07890067c1aac019f05110067c1474019f00ad0067c1154019f06a70067c113c019f03550067c1a7c019f008b0067c1904019f0a130067c2714019f098f027c402b600320892804dc001c01370079004dc070c01370665004dc198401370951004dc063c01370b09004dc002401370663004dc17740137004f004dc00d4013700a1004dc0b7c01370017004dc03d40137065d004dc29440137077f004dc195401370651004dc1934013701bd004dc02ac0137053f004dc1e0c013707f5004dc1cd401370667004dc14f401370adf004dc268c013706a9004dc25ec0137047f004dc192c01370643004dc193c01370653004dc13a40137009b0056c2b4c015b01730056c1c94015b01990056c1edc015b072b0056c15ec015b00870056c1694015b019d0056c1d8c015b00810056c0d6c015b09870056c0a7c015b00390056c187c1425009b81e68026e0cba009b85288026e0efe009b832a8026e0ca2009b83268026e0d52009b83218026e0d3e009b83208026e1346009b83258026e0616009b823f8026e090a009b803c8026e0cca009b80e18026e0cc2009b84a88026e037a009b80c78026e0146009b804f8026e0a7e009b83c18026e0fea009b839a8026e0a7a009b816f8026e0e52009b82ca8026e028a009b82cc8026e0f12009b83398026e0d56009b81ad8026e04ca009b812e8026e053a009b828e8026e01ae009b85098026e138a009b84c7813e201330089004cc01e401330665004cc070c01330661004cc25440133009f004cc1e0c013307f5004cc199c01330663004cc14f401330137004cc107401330069004cc0264013703fb004dc27540137017b004dc275c013707c7004dc007c01370a7f004dc092c0137051b043a40266135a00998323802660c9600998327802660ca60099803c80266038600998332802660cc2009984a880266031e00998050802660cba0099804c8026e01360ad28050c05b40e59) (ReplayFast.packedGroup 3 0x4f804580d22007b0669001ec03bc007b02e5001ec01e4007b053d001ec0a64007b0005001ec294c007b078f001ec0504007b087f001ec01f4007b04fd001ec0074150d001f814c8007e15b2001f81fb8007e0f3a001f8002821fa002f0217000bc1514002f01a9000bc27e4002f08af000bc237c002f012f000bc1c8c1311001180038004603860011803c8004600120011829e80046161200118330800460cc600118332800460f06001184a8800460bba0011829f80046013a0011804f80046014a001180538004601520011809e80046031e001180da80046037a0011800b80046059a0011807d80046024a0011842b80046003e0011832e8004614a200118008800f60142003d8554800f6007a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f81728013e036a004f83368013e002e004f80548013e1366004f83288013e0c9a004f83248013e0cd6004f80398013e135a004f83528013e0822004f82018013e0c4a004f817c8013e0772004f83db8013e027e004f82d28013e0d3e004f80988013e01ba004f82048013e0c82004f81c38013e114a004f84078013e0d06004f83548013e00be) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4f829e8013e1492004f804e8013e014a004f83348013e01de004f80e18013e02f2004f80c78013e110a004f84418013e02a6004f80ad8013e037a004f83858013e007a) (ReplayFast.packedGroup 0 0x13e1362004f82a28013e00f2))))))
def a19 : List (Nat × Nat) := [(8,0xe203f81f80f9079030014407f0208080032011), (11,0x3ab1abc2fc17c04001fc0fa06e03501a40c804f022810407c03b), (15,0x2200cc05702a0144050027813008a0300170080032011), (26,0x76a35787101fc0f006001fc0e205002080e006002f), (30,0xd5e1c509404401e40c003901c40d4069032010407c03c0148080032011), (39,0x1c507f03c81980c005402880fe07d038818009804101f0080032011), (58,0xb002000c20550280134040019), (68,0x3b507102fc12e07f02000fe07103501900b405602a00f806002f), (80,0xb802000fe0710358134060011), (86,0x9601b009a03c01800b4048011), (117,0x9604401800b80548298100071026810407c03c01c00b4040011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b7006ec1a7401bb0919006ec1e9c01bb0943006ec08e401bb0197034d401960cba00658528801960efe0065832a801960f0e006582fe801960cd2006580bc801960cd6006580e18019600f2006583018019601420065816b80196013600658327801960ce600658329801960c4e00658407801960e0a0065852a801960c2e00658522801960d16006583388019612420065833d80196041200658100810fa00c3065d0030c294400c302e70030c0b9400c300b70030c02d400c305fd0030c268c00c30adf0030c037400c3064b0030c006c00c30aed0030c04a400c3064f0030c2bfc0ca50045802280186069a00618203801860802006181fd8018607e6006181c58018603c6006182e88018603fa02228022c03bc008b00050022c011400c3018b0030c062400c3018d0030c04dc00c309f50030c294c00c308950030c01f400c308970030c003400c306b70030c1694121d00458077801160c06004584428011601a200458002801160282004585398011613ea004580228018600ca0061843a80186112a006182b7801860a06006184878018600c20914806ec0b9c01bb02e5006ec0c3401bb047f006ec11bc01bb035b006ec0e5c01bb080f006ec08d401bb01f103d6402360a7a008d80038023600f2008d8008802360cd2008d800f80236007a008d832e8023614a2008d83bf802360caa008d81738023605ca008d805b802360f0e008d82fe8023602f2008d8077802360cd6008d80e18023605be008d804e80236013e008d805280236031e008d80de802361586008d830180236110a008d8050802360e72008d816b8023601a2008d816980236009e008d85718023613ea008d843d802360522008d814b80236003a008d80138023601ba008d856f80236017e008d8025802360e06008d8168802360f6e008d815b80236011a00ed8076803c6013600f18339803c60c4e00f1830b803c60bea00f18490803c6040200f18104810fa01db01370076c18940495004b81de8012e078a004b82ef8012e0b92004b810682132007b01c3001ec1514007b0161001ec2924007b018f03a14007e000e001f80088007e0cd2001f80bc8007e01de001f83358007e05ce001f81728007e0386001f803c8007e0012001f829e8007e1612001f84d88007e003e003d8166800f60252003d855b800f610ae003d855a800f60c4e003d8407800f6046a003d8025800f60cba003d8192800f607ba003d8191800f614a2003d83bf800f60d0a003d8327800f60c96003d8323800f60c86003d834f800f60c82003d8341800f600be003d801e803b6149200ed8311803b60a7e00ed815b803b6012a00ed8049803b6012200ed81d1803b6145a0474801ec01e4007b00ef001ec017c007b0369001ec2adc007b0129001ec2ad4007b01c3001ec0a64007b009d001ec04f4007b0ae1001ec1e64007b093b001ec1844007b0295001ec13f4007b0005001ec0b14007b02c9001ec2a34007b0417001ec24d4007b0abf001ec174c007b05d9001ec1e5c007b03a3001ec07b410c1001f80038007e0022001f83348007e02f2001f83358007e0386001f803c8007e0012001f829e8007e05be001f800f800f60cba003d8192800f60982003d81ee800f60646003d8528800f60efe003d8342800f60c9e003d8325800f60c8e003d8321800f60d3e003d8320800f60d06003d801e803b6149200ed8311803b60a7e00ed82a1803b6012a00ed8049803b6093a00ed81b4803b6074600ed8045811d2007b00ef001ec0b94007b0299001ec0274007b018f001ec2b84007b079d001ec2214007b04fd001ec27f4007b087f001ec0b4c007b04a7001ec0a44007b0001001ec203c007b07a7001ec08ec0c79001f83348007e02f2001f80778007e0cd6001f81738007e05ca001f80e18007e00f2001f829e8007e0a8a001f85248007e013a001f804f8007e014a001f80c78007e037a001f84418007e110a001f816b8007e02c6001f80a98007e02b6001f801e8007e056e001f804a8007e0126001f80468007e009e001f800f803b6013600ed8327803b60d0a00ed83bf803b6013200ed8074803b60e4600ed8336803b60aa200ed82ab803b60ab60a1c8074c193c01d306850074c1ff401d309b30074c0b4401d3013f0074c19cc01d306270074c203c01d306170074c17d401d306150074c1bcc01d309210074c082408750099823980262003f09b3000fc1944003f064d000fc1924003f001f0074c1a9401d304110074c100c01d306250074c0be401d303b90074c0fb401d303870074c1a7c01d305e10074c07f401d3008b0074c190401d30a370074c2a9401d30683002f4013e02f2004f80778013e000a004f85298013e0fbe004f84fa8013e10fe004f803e8013e09fa004f800e8013e01ba004f805f81bfa007b01c3001ec19a4007b0179001ec03bc007b0079001ec14f4007b0545001ec2924007b018f001ec220c007b015b001ec054c007b0163001ec0b5c007b0885001ec06f4007b01b5001ec027c007b009d001ec26cc007b09b1001ec19ac007b02e5001ec1c2c007b0217001ec19b4007b0017001ec013c007b003d0074c0ac401d3009b0074c193c01d306850074c1dfc01d307fd0074c1c8c01d308150074c0b4401d308af0074c04fc01d3012f0074c037401d302e10074c19cc01d30a1d0074c21fc01d306270074c203c01d3051d0074c158c01d302910074c185c01d305f50074c185401d308770074c0a7c01d300cf0074c17fc01d3024f0074c082c108d00cf80fa8232a0137064b004dc2c94134d003d84d8800f6013a003d8052800f60cd2003d8077800f600f2003d80c7800f6110a003d801e8026e0152009b804c8026e0e26009b85608026e004e009b83dc81c0a013300ef004cc063c01330883004cc0b5c01330885004cc0274013302e5004cc0a6401330ad9004cc10cc01330465004cc0f2401330ae1004cc1e74013305e1004cc172401330295004cc27f401330819004cc11a401330703004cc081401330627004cc0b440be9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x56f04fb403060b1a00c1843f8030601ca00c1800080306018200dd8359803760d7a00dd848a80376116a0876806cc21ec01b30ae3006cc007401b300d9006ec1acc01bb06bf006ec1af401bb0891006ec22a401bb0555006ec245401bb08b5043b4036e0cba00db85698036e126200db83298036e138200db803b8036e0c2a00db84d08036e0de600db83138185a009701890025c0ab40097065d0025c29440097077f0025c1954009706570025c02dc009700b50025c05e4009700ef0025c0b5c009701550025c03440097009b0025c27d40097087b0025c2b8c0097064f0025c19cc009702910025c0074009700db0025c194c009702350025c0a0c0097004b006ec1c1401bb0a57006ec2b4c01bb) (ReplayFast.packedGroup 2 0xdd81568037605ce00dd832780376134200dd832580376013600dd80bf80376134e00dd831380376134a00dd840b803760b8200dd830b80376041a0ac68060c163401830a570060c281c018300d90060c0034018300cb0060c030401bb0021006ec00ac01bb0875006ec21e401bb))))
def a20 : List (Nat × Nat) := [(15,0x7f03f01f20f206002880fe04c0208080032011), (30,0x18007f03e81c409e04d02080e0060020), (34,0xfc05f02f015008003e01c40dc04f026811407403801b00c005c02c012008003c01c00c8050022004), (37,0x17107e03e419e0c505782a40fe07c03881b40d0064030013c09a04802280e806c03001700b0040011), (39,0x2fc12808c044019e08003f81c40d406902781140700300148080032011), (48,0x1c507e03c819e0be057028810007f03e01b80a004f02680c005c02000f0070032011), (50,0xe285c01fc0fc079030017c0af05482880fe07c038813408203a01700b003c011), (70,0xa083f81f80f9079030014407f0208080032011), (76,0x38a141079033015c0a905102000f007103701a80c804f02600e806002e01600a0040011), (77,0xcb80ec05480e805c02c), (96,0xe046af0a7053023011006781fc0f807803701b00ce06002a014009e04d0240114070036018008003c01c00c8050022004), (103,0x67832415e0a904b0238110087), (108,0x298118088033c0f807803601800a8050027813409003801b00c004402000f00700320140090044018004), (109,0x155438a0fc079033c17c0af05482880f806a033019009002c), (110,0x6860e283f01f20f2078033c1980be05782a414404801d00d805c02c), (116,0x197438a0f2067833017c0af05482880e2069033813007402c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c70013c0c14004f06a70013c1a0c004f069f032040086038e0021829e800860cca0021829f800860f06002183a680086031e0021807a8008600f2002180b0800861106002180b780086005e0021830380086036a0021805280086013e0021804e8008605320021857480086000a002183c78008612ba00218529800860fbe0021803e80086001a0021800980086115a002182db81bfa003f053d000fc001c003f0665000fc14fc003f0783000fc1d34003f01b5000fc063c003f00a3000fc198c003f05dd000fc1fd4003f07a3000fc1cd4003f0667000fc1984003f0011000fc197c003f0a51000fc1dfc003f0079000fc0024003f0b09000fc26c4003f0ae5000fc133c003f04cd000fc1c14003f01c7000fc19c4003f0659000fc007c0043099b0010c0084004f00270018c0074006300310022c0b64008b07c10022c05dc008b01710022c056c008b070f0022c16e4008b07d70022c181c008b02e10022c06ac008b00870022c1c9c008b044b0022c0b4c008b01450022c1664008b019d0022c0b24008b05e10022c1724008b04a90022c1aac008b0a290022c0dac008b0a7d0022c0a74008b051b0022c2614008b06910022c176c008b09670022c17ec008b03a50022c1e14008b060f0022c078c008b024d041c400c6056200318010800c6038e003184d8800c60a7a00318332800c60a7e003183c1800c60e9a00318054800c60cce00318330800c60cbe0031803c800c60e960031816b800c602c600318015800c60896003183dc800c60ff2003182f0800c60b920031853f800c6055e00318001800c610320031814a823e2003b04cf000ec071c003b04cd000ec0f7c003b01b5000ec063c003b00a7000ec1994003b053f000ec1e0c003b0667000ec11dc003b001d0018c00a40063044b0018c1f5c00630a1b0018c1bac0063059f038f4009e099e002780108009e0cbe002785288009e0efe0027829e8009e003e002784cd8009e099a002783388009e038e002784d88009e0e0a002783fa8009e15ca002783328009e0a7e002783c18009e0e9a002780da8009e01460027804f8009e013a002783338009e0cc20027803c8009e01f6002782618009e004e0031823b800c60062004583e0801160e1e004583eb80116010e0045822580116033a004581b5801160072004581d28011604ee09d0801cc07c416050031823b800c6038e003183fa800c615ca003184d8800c60a7a00318332800c60a7e003183c1800c60e9a003180da800c601520031804f800c60e6a00318333800c60cc600318330800c60cbe0031803c800c6008a0031801c800c6129e00318036800c60df60031829d800c60c1a003180188012e00f608748022c11dc008b00fb0022c130c008b065f0022c2944008b077f0022c1a14008b064f0022c192c008b06470022c190c008b07f50022c2b94008b053d0022c1994008b053f0022c1e0c008b074d0022c02a4008b009f0022c199c008b06630022c1984008b00790022c1fe4008b005d0022c020c008b07950022c0674008b02970022c29fc008b00310022c0dac008b065b0022c146c10e9003980e3800e6031e0039803c800e6005600398569800e6110e003980e3800e6036a0039829f800e600f20039829e800e60e1e003982dc800e60b3200398042800e60d56003983d5800e60a360a7e8015c054c0057015b05694009e099e002780e38009e036a002780538009e01460027804f8009e0cca0027829f8009e0f06002783338009e0cc20027803c8009e0a7a002780148009e0896002783ee8009e0fb2002780ce8009e06d6002780458009e074a0027801c8009e04ee08748010c071c004309b10010c14f4004306650010c14fc004307830010c1d34004301b50010c02940043065f0010c01e4004304190010c00140043095d0010c272c004309d90010c253c0043014105694007e099e001f80e38007e1362001f83328007e0a7e001f83c18007e0e9a001f80548007e0cbe001f803c8007e01de001f800f800860562002180be80086004e0021837d800860f72002183a58008602b60ad2800fc197c003f0a51000fc1dfc003f0685000fc193c003f064b000fc191c003f04cf000fc071c003f09b1000fc063c003f0665000fc14fc003f0783000fc199c003f0477000fc0074003f016f000fc05d4003f0ad3000fc056c003f07d7000fc2374003f044b000fc051c003f002904d6400760cbe001d8528800760efe001d8342800760c9e001d832580076038e001d84d8800760e96001d84428007605ae001d80b18007602a6001d80ad80076164a001d856980076028204188008c001c002300790008c00240023053d0008c2c24002301c30008c0044003b02e5000ec0b9c003b0669000ec19ac003b00ef000ec05e4003b001f000ec17f4003b00b5000ec02dc003b003d000ec1974003b0a51000ec0234003b0a49000ec188c003b02b5000ec14cc003b0535000ec14fc003b0541000ec150c003b02b7000ec0254003b0093000ec0244003b0045000ec0184003b0065000ec0654003b00dd000ec194c003b0a07000ec2aec003b065d000ec2944003b02e5000ec0b9c003b00b5000ec281c003b0a57000ec2984003b00b7000ec0624003b0ac3000ec064c003b0191000ec062c003b00ef000ec05e4003b0061000ec17f4003b02df000ec0074004300c10010c03640043000d0010c032c0043004b0010c00840057002b0068c21d401a308790068c15bc13ed004b843f8012e01ca004b80008012e0d72004b830e8012e0ad6004b82b8821da003b065d000ec2944003b0705000ec1a74003b02e5000ec0b9c003b00b5000ec281c003b0a57000ec2984003b0189000ec06fc003b077f000ec1954003b00b7000ec1e1c003b05fd000ec05e4003b00ef000ec0b5c003b0155000ec0344003b004b000ec026c003b00db000ec27d4003b087b000ec2b8c003b02d3000ec19cc003b05a1000ec0a44003b001d0076c1b1c01db07a70076c08d401db08b30076c08e401db091b0076c0b1c0f09) (ReplayFast.packedGroup 3 0x69d0017c259c005f003905094009e038e0027829e8009e0cca0027829f8009e0f06002783a68009e031e0027807a8009e00f2002780b08009e1106002783038009e0b3e002780da8009e0156002780528009e013e0027804e8009e0532002780028009e1616002783c78009e12ba002783ef8009e10fe0027803e8009e13be002780068009e0026002784a78009e0d8608be8010c071c0043053d0010c19940043053f0010c1e0c0043074d0010c063c004300f50010c01e4004301610010c220c004300a70010c0274004307f50010c198c0043065f0010c29440043077f0010c1954004306510010c1934004306490010c00bc0043017d0010c2b9c004300210013c00a4004f01f30013c03ac004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64f0017c194c005f07050017c2ba4005f065f0017c2944005f077f0017c1954005f06510017c1934005f06490017c1a94005f00f50017c063c005f01610017c181c005f01b50017c028c005f07350017c199c005f06650017c1984005f070f0017c16e4005f07d70017c1664005f00870017c1c9c005f03f50017c1aac005f01190017c146c005f) (ReplayFast.packedGroup 0 0x17c26b4005f06470017c192c005f))))
def a21 : List (Nat × Nat) := [(8,0x3f81f80f9079030014407f0208080032011), (14,0x38814107f03f01e00cc06002e015207e038814009c04c02080e006002e), (15,0xe203f81f80f9079030014404c0208080032011), (16,0x1c407f03f01e00cc06002e014407e03e81c409e04d0208080032011), (19,0x3880c005401f80fa071027013408202e0148080032011), (21,0xed46af03e81c40da066), (23,0x38814107f03c819e0a8051027412408003f01f40e206502680f807803801800a0032011), (28,0x1c4079038419e0ad051027c13a092)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x180778000605ca0001832f8000614a2000183bf8000600f20001829e8000605320001826780006064e00018342800060a8a000180e38000615ca0001832780006012e0001832580006013a00018054800060c8e00018570800060f3a0001827e8000614ee0001843f80006095200018148800060002000d800280036101e000d83ac80036135a000d8546800360c7a000d8225800360b92000d80578003612a6000d8248800360556000d80fa8003608ee000d80478003602fa08d28001c0044000700070001c01e4000700090001c14f4000702a10001c2c24000706630001c1994000707f50001c1e0c000705dd0001c14fc0007074d0001c02740007009f0001c029c0007001f0001c03d4000700030006c004c001b03eb0006c0ce4001b063f0006c139c001b066f0006c0164001b07050006c194c001b064f0006c192c001b06470006c190c001b069f0006c1904001b06830006c00bc001b0a7f0006c1224001b000d0010c00a4004304610010c0594004300190010c02b40043082f0010c20440043006703ac40036013a000d8017800360cca000d829f800360f06000d829e800360532000d8218800360442000d800681e3a002700070009c01e4002707830009c19940027053f0009c007c002700f50009c000c0027053d0009c1d340027009d0009c198c002705dd0009c0044002700090009c2c24002700210009c009c002700230009c29fc005d0003829e8000e002600038001823e2005f087b0017c21fc005f000100994008e038e0023829e8008e0cca0023829f8008e0f06002383a68008e031e0023807a8008e00f2002380b08008e1106002380b88008e0562002383038008e0b3e002380da8008e12aa002385568008e027a002383fa8008e0cbe002380178008e15a6002383298008e1356002383278008e0c96002383238008e0c86002385538008e007e002383418008e0c820023834f8008e0a3e002382908008e0a46002382c88008e1376002383cf8008e004600458509801160072004585348011600ea0045854d8011601fa0a24801fc154c007f0559001fc157c1449002f803c800be038e002f807a800be031e002f80b0800be0c0e002f8332800be0a7e002f8556800be036a002f8051800be0fea002f839a800be0cce002f832f800be14a2002f83bf800be0caa002f8328800be0c9a002f8324800be0c8a002f829e800be0b0e002f8387800be0b72002f80a2800be0b32002f8350800be149e002f8043800be0e4e002f8531800be0d56002f8533800be0232002f8288800be053a002f8534800be0d06002f8132800be04ba002f806b800be0c82002f8351800be004609608013c001c004f00110013c007c004f0b090013c0024004f06630013c1774004f00210013c009c005f02ad0017c071c005f053d0017c1994005f053f0017c1e0c005f074d0017c063c005f00f50017c01e4005f01610017c220c005f06070017c167c005f01b50017c034c005f009f0017c1984005f02df0017c00bc007f003f0022c160c008b094f0022c16bc008b053b0022c16ec008b0a930022c235c008b08c10022c04cc008b01510022c23e4008b06050022c000c008b077d02a4400fe1612003f829e800fe0012003f8003800fe0022003f8331800fe0bba003f800f800fe038e003f8010800fe004e003f8017800fe0cca003f829f800fe0f06003f83a6800fe031e003f807a800fe00f2003f80b0800fe1106003f8303800fe0b3e003f8556800fe036a003f8053800fe0146003f804e800fe0fea003f839a800fe0cce003f8330800fe0cbe003f8528800fe0efe003f832a800fe0ca2003f8326800fe0c92003f801f801160052004580f98011601d6004581e380116135e0045822f801160d4e004581ab8011608a200458323801160e3e00458325801160e1e004582dc80116028a004582cc801160c9e00458043801160e4e00458339801160d56004583298011602320045814e801160a3600458382801160d3a004584b38011604ca0045812e8011601ae0a12801fc063c007f00f5001fc0584007f0883001fc181c007f059f001fc06d4007f00a3001fc1cd4007f0667001fc1994007f0661001fc197c007f0a51001fc121c007f047b001fc0f3c007f09a3001fc0d74007f071f001fc192c007f070f001fc16e4007f07d7001fc1664007f064f001fc021c007f0727001fc10dc007f06ab001fc194c007f0119001fc146c007f0705001fc1a74007f0967001fc00e40731002f8332800be0a7e002f83c1800be0e9a002f8053800be013a002f83fa800be0cc6002f832f800be14a2002f83bf800be0caa002f8328800be0c9a002f8324800be15ce002f8014800be03e6002f8075800be078e002f8182800be0d4e002f8341800be0d3e06408013c071c004f053d0013c1994004f053f0013c1e0c004f074d0013c063c004f00f50013c01e4004f01610013c220c004f06070013c167c004f0aad0013c1fd4004f02df0013c009c005f01710017c00c4005f041f0017c2ba4005f042f0017c0efc005f034f0017c2a5c005f002f0381400c600f2003180e3800c601ea0031829e800c60cca0031829f800c60f06003183a6800c6031e003180b0800c60c0e003180da800c6015600318052800c6013e0031804e800c6053200318002800c61616003183c7800c612ba003183ef800c610fe0031803e800c613be00318006800c6002600318456800c60b6e06fe8013c071c004f053d0013c1994004f053f0013c1e0c004f074d0013c063c004f00f50013c01e4004f01610013c220c004f06070013c167c004f02d30013c06d4004f09550013c2ab4004f00ab0013c027c004f07f50013c1cd4004f06630013c1984004f065f0013c2944004f02a10013c0b7c004f00270018c26b40063041f0018c2ba40063034f0018c191c0063064b0018c193c006306530018c00bc00630ad30018c253c0063053b0018c16ec00630a950018c2a4c006308d70018c2624006308c10018c00fc0063014f0018c24340101) (ReplayFast.packedGroup 2 0xb01750002c037c000b02d30002c2b9c000b0ad30002c1f94000b087b0002c21fc000b09c10002c298c000b0a690002c0a54000b00190002c2824000b02910002c0014001b07a70006c16cc001b0ae90006c1c0c001b023b0006c0d14001b03c70006c17fc001b05e50496400060cd2))
def a22 : List (Nat × Nat) := [(0,0x38a0fe07e03e41980c005101f80e204c0208080032011), (1,0x7101fc0fc07c83c81800a20208080032011), (2,0x1da8aaa1c50be04401fc0f9067828810007e03e81e00e206f03501a40c8060028013c09a04802280f006002e0100070032011), (23,0x554088014009a030010006402200e), (24,0xe2030015007d03881a809a0410148080032011), (31,0xed406a03301900b4013)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1436 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1436 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 8, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1436 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<136) : outRef i%2≠0 → outRef i/2<1436 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<136 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<136 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<136 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<136 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<136 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<136 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<136 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<136 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<136 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<136 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<136 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<136 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<136 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<136 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<136 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<136 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<136 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<136 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<136 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<136 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<136 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<136 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 28, newAt (1408+i.val)<136 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1436) : newAt i<136 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<8104 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<8104 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 8, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<8104 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<136) : outRef i%2=0 → outRef i/2<8104 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H2_R2_H1_R2.H1 := by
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
