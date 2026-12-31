import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x40c10103fc029009c02600900230088021008001f00780e303640cf032c0ca015408a0220086021001d006c01a00600170058014004c012004400f003400b0028009001c006001400400d002f004000200b4028009401c0064015003800c0020003400095b4400cf2431cc5e0004000 else 0x47a91b7199015d0e6816105811e946d85a10478382048812113204cc04344c7130d1b502ac38102b40af02b80770ed00950eb40930ea4395018838f018438b018038900b802c00ac02a0adc0a504740a902a0188061808f041c17a05d8175023408c04181050524046052013f04ec13a) else (if page < 3 then 0x22612744951221483d1ed46e81621ce41630598165063c80f1d2418a488120e46e41241c8c128049c80e044c808044080746e07f002c472202d40b403740e11d3409b1d1809902607431cd00651cbc0641cac0631ca403300c803100c02b912942b016882b312846650ad44a3167d20c else (if page < 4 then 0x489121247c11bd12d87fe12e84b913404aa1fcc4a7257c4a91fc895d12a07f1257128649d9256488d21147bd1bc0e7073a0e8039f0f043b849d522225b496625843830e507330e409650e4c73225803921cc495e25583911cc095525509530b102be1fbc2bd22682c01fac91c0b087ed else 0x2040a044e004c2be804d013804f014006c2c6cb1901a4b122c40b0c00d52c34ad528849e1258489521347c51be456867c24bc68019fc67e251469224f8a7b2504a8b1a689432780670248c669279066c247c66e24849df169c89e1690964169889d258c5a522709624ad128749dd257))) else (if page < 7 then (if page < 6 then 0x44f0c7031acc650b4c36b0da8c6f0da4c6a31a03683190c62317c2650b3c2c82e382cc0b2cbee0b382cd30a42c72e2cb8a0b28beb2fa91c105b01a20684c32066cc284b512154700bec04b815505501532c58afc03dc0f803e40fa045c1162e900e70398b112c38b0d2bec07e01fc080 else 0x1a186851a106833154cb2330c67519dc67919e867430c067632246784cacbc116ac5b016a8bf416b8ca42fc84db1360bb31368c6e2ec84d931b4bb131b132a44f4b5e11644ad32203c50f08b450f10c692d103c3319cb4331983962c78398318cb1d0e5cc612c70c604c892e4477d198) else (if page < 8 then 0x24a492b30d4d2f22888a1229cbfa2294bf820588192ed88182ed4d02205cbb43404d002e6c7f6349c7fc1fe8b981d507572d207562d1ccfd1d54b4633eccfa34447352c887372c84cf71cd8b2033d4cf44cb51403410cff33e46a71c48711340c71033f8cfc1c3ccf833d8cf34b651c4 else (if page < 9 then 0x4b092324878a822a04a8029fccc4331ccc83524cc935fd3854c5d2df4a552314874a7629d4a7429cd3333284a642998a65299d36327ed33232149ec27b896725a496b25a096a25b095931ccc7231c52dd4a0526148bd21b4720c4824cc93224c4d2324a092a30d092c30d892724b4c37 else 0x3994dd13740dcf3738dcd3730dcb3728dc93720e3838800bb02f00bd02f8e2c3884e1d3870dc73718dc53710dc33708dc13700dbf36f8dbd36f0dbb36e8db936e0db736d8db536d003f00f803d00f003b00e803900e003700d91473330ae22b90ae72b94ae82bacd664e193654b812cf)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3c98f213c78f1d384c499126849e127449c38b4e263bb8e29389cedb3890ef53bbc3a30e903a53bd8eed3ba4ee80e14deb3b88dea3b78de93b70dd53750dd337482a70aa02ac0aac2aa385ce1a3860e633988eac05b816f05c0e9f3a48e8e3a34e8039dce6904c013104c8e7539a8e66 else 0x3f1c91424649152458eab3f64fcb398089122588931f8c7e81f94fa337b8f8137b4f7d37b0f7b3764dd8375cdd63db4ec13c2ceb83ce8ebc3aecf063d30ebd3c20f373cd8e89197866219846603a54598167459c166859b39bce6e39c8ee039b4e703b7cf313c94f1c12f04bd12f84bf) else (if page < 13 then 0x3d54fdf403cf3f3f38f3c4018f3e3f350053cf4fcc4010f1b294ca582950f3027fcf103ea0f0d400cf0f3e9d0023c38fa64004ee627549da27589f127dd00e3b6497225d896e25f097125d497b25c097425e897925bc97325e09773ff0ecc3e90ec53b24fca3b20f9f3f68eca3e84ec7 else (if page < 14 then 0x4150ba12e74b9e2e7cba041f507a2e00b8438f0e3b414ce3a414505038e504c412cb322cb8b2f2cc0b314188ddb2c10b002c04b022c0cb2a2ca0b273768f622b64ade2bd0aec2bd8aed2bc4af82bb8af22be4aef2bccaf52bdca843d44f543d3d0103d48f573f84f504044f533f75023 else 0x3c4cf184200c863c10f0141c4f0343350703c090cc41bd0cb31fcee34174ee5432905c3b910c9416d0c83b60c7731d8c7d31d4c7c31ecc7431e8c7931e0ed73b44ed041f0ed43b4d09d3b58ed542b4ecf41e50783b4909a42650ab3a2cc233088e843a0d05a3a09058415ce814159055))) else (if page < 18 then (if page < 16 then 0x3438d063434d0c3414d0b3428d0933a4ce433a0ce73398ce542e90bb42f50db43ccf5c3d78f593d68f613d6d0b33d750d742bcf5f439d0b143b0cb032accaf32b0f443d18f493d0d0a33d150d53d20f423d1d0e642850e53288f353cc90953cd10d04250f33433d0934338c903c50f16 else (if page < 17 then 0x402900c3ffd0d343490d13584d60357cd5e3fe0ffb4445119443cd453510d403504fe53fad0b934dcd3234f8fd23f44fd742a4fc33f190983f150974424fc44259108441cd213480d1d3e68f9d41d0f9c41cd1063e6d07244151043e090603e1105f440cf8341791024404f783420d07 else 0x1a9867b16c44dc12d03c60e642d0068c15c03b8dad40fd04141110fb410904543f104843fd03236a4da8369cda6369503640e503b447d03a40f11213680d9f3678d9c36750ed44710ee43c111b447512644a8d953650d913649027409902a43a8d7c35ecd784054d73401d009402d008)) else (if page < 19 then 0x50254be5008d86360cd6c3550cdb3054bda2ddca4a273090b22207e11f68654163c4900de429e2b84a60279c9e2278538f4e4138e4e350aa30950492c1903e2b81021296900d2770db336acda33660d80359cd4b34fcd2b33c4cca32e8ca03174bfb2edcb9c2d24a95254092e22a07fd else (if page < 20 then 0x503d40e5034afd553554c5521547550d54254f953d54e553854d153354bd52e54ad52a549d5265489521547551c4e893a10b51515545139654480fb4e480824e44051543d47b54394775435473542d47054214665411462540145a53f14f751254f153ad4e5537d42e53654d353314c5 else 0x158d51e958c51e558b51d5589363946d561946c35a146a560d581517957f517157d34b5456515145355e0d16513d44e344156f55b943e55ad56a328d436559d566321d43150c0c80557555c5561557554d5525045410)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0x22201e4010807700ea026c00f807300e201bc036806b00d2019c14c829b053a0a7c04c814500a20074027804d0036012c0248047003201140218041007e09fc1408283050a04a401e81250242005c05f803b017602dc00a8039006e00d40098033006200bc016801104de09c4139827504f203240128059 else 0x236046408b83990156110c20f810703ea0aec149821b0426083410b834d068e0d041a5816903da024c0f281df03d20cb41938321065606cc18a830f063206ac0d2819d035e02f40b980b9016a06d417a82f305de0ba40598023016202bc056832f05ee121422281c5026e03ec0e1805b048e036c06e80d5) else (if page < 3 then 0x8f210644d381ad042a02a41db8109041e082408980531356069c0f380d9034208bc0f081db018e053c364819f085a06640cb8195056a029c10c82110416118c06f805707d20f941ef83eb08be07ac0f181dd128e0f241e283bf079606c41d883ab076a06a40d1819b024e048c08f8397072a0e441c5811d else 0x39e07441788345067e0cec176832505d60c7c18d8263086e10cc173843906260b94186830905c60f9c1f183dd06920d0c19e82a10dee1b5436b86d90dea09841e383c3077a0ca4191831d050e1b4c36586cd0da20ae41d983af07520c5c188830b04ee1b1433b86790d761b0c050805f00ba019402a85cb)) else (if page < 6 then (if page < 5 then 0x9a6129c26884cf094a133426584c90946131c26284c309820f4c2ee84bf0bb217542508547097a150c29f849f097612e425b849d096a12cc25884af09361b1c001813b0c7210bc2158429084e08b4485839307c20f6c1ec83d1071e0f041c683bb0772099421a843107120eb41c383a7074a0e140fd8739 else 0xb9a15243fd897b0cea19b4333867101a61e443c587770f1e195432686470ca21e043b787690ec21db407182d9026600343aa874f0eb218ac312861d0c5e15142a0853d01da18cc00287450e821cec29d80010a7214dc27e8747052e25f40a6826909f612ac27c84f7095213d427984f109de13b427584d5) else (if page < 7 then 0x10261dac3b2875d1016201c40087570ea21d2c4b081670c5a19bc33486570c4e193c31086490c6a187c00386190c2e177c3ec86730cd6196441c8835105220ec329864b0c6e207c40d8815104218c44048803101a18a4311861b0bb6175c2e9808900121fe43fa8799044e0abc1fd89af01ae17442e78179 else (if page < 8 then 0x110e21ec42788851106212c3db88810e0a21fc3748665095a097c35a89a30016210441f883d0fee20ac41288230fe6205c3f88811101e21d44218797100a1e543ff87fd0f261d0c3c487750ee21cfc3b3873d0ebe1d6c4488877108a1bf400787530df61d343a486f9106e20cc413878d0f0e1dcc40e8819 else 0x983131a262c4c3898510fa24dc4618879))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x824209082403e00f003b00e003700d803500d003300c80c2082420903100c3011000002700c102d002b00a4028009802500900220084020007c0190050010003c00e003000b002800908242090824001014003d00e402a009c02300580110034008073416607bc18b06a41590474154 else 0x824209011820908242090824209082415b0824209082420905a4209027404101080b0060c04005dc2090824209082400202ac2090824209005405a004c0580048057014404f013804d01ec0ba028820908240c5082420900e802d082420901a82090824209082418c08242090824209) else (if page < 3 then 0x8242090824180082420901642090824209082406c06d02090824209082420908242090824209082420902a814d0824209082402c082420908242090470209011c209059c2090824209082401a021c0180218017021408001fc07e01f420902d403f082420908240b801e02090824209 else (if page < 4 then 0x824209040420908240770824209082406b025806702c406902540ad01a009402b0209082420908240fe03fc209082420908240480114209082420908242090824056018808e016c0bc017808a02c805d02240af02a005c02200a602940a408242090824209082420908242090824209 else 0x782090824003032c0040014006001c209082414c082410a03d00de07c820908242090824209082420908242090824209010c2090824209082420908242090824209082420902b81160824209061c2090824209082420901d00a101c40bb01cc0a002dc072027c0b608242090824209))) else (if page < 7 then (if page < 6 then 0x8242090824209012c05501500fd014c0f903dc05203c40ee03ac20908242090824168082420908242090824209082420908242090824209082420901d80d208240a3082420906182090824209082420908240e400b802f00c0031053c20901d420908242090824209035c01b007001d else 0x82420908242090824209082420908242090824209082420908242090824209082420908242090824209082407001b40e701bc0fc039806e03ec0e503e8209082420908242090130066018c0da01940f8036406403d80d803d405f033806103bc0cd01800ed03300ec08242090824209) else (if page < 8 then 0x8242090614209082420908242090824209026009b03a809a03a411302640e80448111082420904c81100824209023c0920374091037010e02400db043010b02e408b034408d034010602300cf041010308242090824209082407c02100830450082043c10d020410704141020824209 else (if page < 9 then 0x82420908240bf082420908242090824209082420908242090278209025c20908242090824209082420908242090824209082404901e8209082420908240f003cc10903c810804680a70464118045c209082420901e420908240be082420908242090824209082420908242090824209 else 0x824151052c14905201460514144050c14205042090824209082420908242090824209082414004fc13d04f013a04e413804d813504d013304c012b049c1260494123048812104801f3052814704f813b04dc12d04a0124047c2090824209082420908242090824209082404a0824209)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082417e04b015e04a815d04a415c055415305482090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209 else 0x82420908242090824209082420908242090824209082420908242090698131063c12f063812e0634182060417f0300209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209) else (if page < 13 then 0x82420908240c8032417b069017806c817a068c1b105e41f40824209082420908241a206c0172067416f06b817106701ac05c020908242090824209082411b066c1ab0568196057c1b3058819206bc16106441ad06a816006401a8069c20908242090824209082420908242090824209 else (if page < 14 then 0x8241ce072c1c8038c0df0824209082420908241f508242090824209082420908240e003840e203580d308240d403540a904780ca03182090824209031c20908241f10824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209 else 0x824209082420905d01d807081d705b416a06f816c07541bd082416b074c1bc074816306e016507301b705901ca06d81c90540158076815707581d4055810008242090824209082420908242090824209082420908242090824209082420908242090824209082420908241f70824209))) else (if page < 18 then (if page < 16 then 0x7741dc05f418a07ac189079c1e50824209082420908242090824209082420908241a50824209082420908242090824209082420908242090824209082420907e4209082420908242090824209082420908242090824209082418807801de076c17605cc1c405d41d9070c209082416e else (if page < 17 then 0x7d820307f820007401e208242090824209082420908242090824209082420908242090824209082420907f420907e820908241cf07841ee07b41ec06781a1071c1a00718209082420907a819f07141e907a019706681c106641c0079819806fc1e4078c19306ec19506e81df06501b9 else 0x8242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908042090824209082420908242090824209082420908242090824209082420908242090824209082420908241d10824209082420907fc1fc07ec1f8)) else (if page < 19 then 0x82414e05f02090824209082420908242090824209082420908241b5082420908242090824209082420908242090824209024c20908242090824209082420908082090824209082420908242090824209082420908242090824209082420908242090824209045420908242090824209 else (if page < 20 then 0x8242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209061020902cc20902f420907c020908242090824209082420908242090824207081820908142040820209 else 0x209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x9a02d006802ed00e80340176804401a00b9602b005800e5806c016003ac03600b001cb007802c0075803c016003d803c0160039600d005800eb006802c007b006802c007e00d005800f481240520099202900c8026480a4022009920190088026900c80440134804401200592029004801e900c802400f4804401200783021808c02600b00380100078e027003800e3805c00e0039c02e007001c7007801c0073803c00e003b803c00e0038e009003800e7004801c0077004801c007e009003800e2809400a0038a015002800e2803400a0039401a005001d401a005001c500480140072802400a003a802400a003d004801400746083011800e4c106013001c2820c00a003810108044012005001800800383011804c00706023005800e0c02600b001c1808c00e00383009801c0070600b003800e0c046005001c1804c00a00383005801400706007002800ed34e2c5a54a0a,0xa9c0a6e0a410a1409e609b8098b095d0930090408d608a9087d0852082407f607c8079a076d0740071206e506b80654062605f805cb059d05700544051604e904bd049204640436040803db03af03810354032802fd02ce029f0270020c01dd01ae017f0150012100f200c3009400650036002e0028002000190011000a00020000) else (0x11f08cc7c2230407e02100fc7813c03e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e0160074742331d088c101e808403b1c04e00f004001d00d00500191c04e017007802000e80680291c04e017007802000e80680191c04e017007802000e8050019740b601d00ddb01d807c037d807c03600bb603b00e806fb00f807403719088c60130038010006402c01400446013005801c008003201600a46013005801c006402c01400446013005801c008003201600446013005801c008003201400445812c05600f006002e0120035701b807c02fb807c02e007ae03700c805f700c805c00fb807c032017b504a80d402b5406a015002d501a807402ba807402a005aa03500c8057500c805400ba8074032015a6033009800e9806c026003a6017009800e9805402600382031010804620090018008002200e00600222009002800c004001100700322009002800c004001100700222009002800c00400110060022f813c03e00f9e02f00f803ef00f803c00f7807c01e00b9e02f008803e7807c02200fbc03e011007cf008803c00f7804401e0079e011007802ef008803c0177409a01d006c3011804c00e004001a00a0024d016807401b3405a011006cd00e804401b6807402200d,0xefd0ee70ed10ea30e3f0ddb0d770d130cfd0ce70cb90c550bf10b8d0b290afb0acd0aa00a720a450a2f09cb09670903089f083b07d707a9077c074e072106f406c506970669063c060e05e105b405860558052a04fc04ce046a040603a2033e031002e202b50288025a022c01ff01d101a401760149011b00b70089005b002d0000)) else (if page < 3 then (0x4101880bc05b2f096cbc2532f08fcbc23b2f08ccbc2232e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801dbc05e02b007ef01f80bc057bc05e02b013e202f013803e5a11f9684765a1119602b007803001680a804800c9602b00d803c01800b40540249602b00d803c01800b405400c9602b00d803c01800b404800cd603b01780afb01780ac017ac05e02d015de02d015802fb01780b405729088f103480c40532805400e006002901300900112805401a007003001480980492805401a007003001480980112805401a00700300148090011880a404a009d20290138027380dc05e027dc05e027003e701b80a404fb80a404e007bc052027003ee02f014809ed414a035012e501a809400b9406a02d012ea02d0128017280d4052025d4052025002ea02d0148097180cc046003c602b011800f1809c046003c6025011800f08104042011c2041010806608084032011c204101080760808403a0118202100e80670810404201f8202100f80460808403e0198202100f80763e11d,0xd2b0cfd0ce70cd10cbb0ca50c8f0c790c150bb10b4d0ae90a850a570a2909fb09ce09b809a2098c092808c4086007fc07ce07a1077307460719070306d50671060d05a90545051804ea04bc048f04610434040703da03ab037d034f032202f402c7029a026c023e021001e201b401860158012a00fc00ce00a00072004400160000) else (if page < 4 then (0x9d847e7611d9d8466761119d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401af603b015806fc80e406a019f203901a80a7901a80a4033e408203901ac101c80d403304072035014f901c80dc06bc80dc06a019e406e035014c101c80dc06b37097cdc25b37094cdc23f3708ecdc23337088cd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601f00e006e02600b5b81dc06e017fc06e02700bcd425b3508ffa82d40ea035bd05a80f406b720b501c80d66807401e00e006a0320120052d40ea03500ada81d406a025b501a809402b6a07501e80d6d407a03500ada80f406a025b503a80e406b6a03901a8056d4072035012da80f4072035b503a80d40676a0350198056d406a033012da80f406a033b501c80d4067d80dc06a033e20410188047880c4052011e204101880a6080c4052011e204101880b6080c405a0118203101680a78810406202f820310178046080c405e029,0xc3c0c260c100bfa0be40b800b1c0ab80a540a2609f809ca099d096f0941091308e508b8088b085d08470831081b080507ef07d907c3075f06fb06970633060405d705c105ab057c054d051e04ba048b045c042d03fe03cf03a003710342031302e402b502860257022801f901cc019e01700142011400e600b8008a005c002e0000) else (0xa303180cc056027011c084006ce049023801e8a103a201900a804c0240114084004a203100c8054026012008a042a203100a804c0240114084004a203100c804c0240114084004a203100c80540240114084004a203100c80540260114084004c5026811400b8a0650268117140aa04d022e2812408a005c5032812408b8a05502481171409a049022e3029810c0074109dd0426f41097d0425b41094d0423f4108ed0423341088d0420f40040010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00418208102080c704082031010e08104072031c1040810407b8204101e80c70410204101fe0810407e021c102080fc063fc07e03b01bff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017c101f80ec03f0407e03b017c101f80ec06ff407a03500efd01e80d405be80d405a01dfa04101e80d6080f406a01d8203d01a80b7e80f4076035f407603500efa03b01a80b6080f40760359d84de7612f9d84b676129,0xcac0c480c1a0c040ba00b3c0ad80a740a1009ac097d094e091f08f008c1089208630835081f080907f307dd07c707b1079b0785076f075906f50691062d05c905650536050704d804a9047a044b041c03ed03bf039103630335030702d902ab027d024f022101f301c50198016a013c010e00e000b3008600580042002c00160000)))) else (if page < 7 then (if page < 6 then (0x54c207b60d302d814f5c1a6057029ea834c0aa053a901c80b405602a014c084012d3039814c027a605b029804f4c0e605b029e9815c0a6013d3039815c0a7a605b02b814f4c0aa053009e981cc0aa053d302d81540a7a605702a814ea00d0038014409c04c0240043881840a2011c20510248047881840a2049e205102680470814409a011e206102881378814409e011c20510278047881840a204fa204f02480478814409e049c205102781268813c09a011e205102781370814409e04da784469c0ce03701780a004f025003b3c0de04f007e7817c09e00fcf037817c09fbc09e04b007e7817c0a204fa685069a11da68447081740a204da603300d805c028013409400cda04d0228036e813408a00da204d0228036e814409a045a503280d405a0270130096042a503280b404e026012c08400aa503280d404e026012c08400aa503280d405a026012c08400aa503280d405a027012c08400ab604d025802e7813409600bb604f026812f4812408a009b2049022802748164092045d20510248116c8144092045a303180cc056027012008e042a303180ac04e024011c084006a303180cc04e024011c084006a303180cc056024011c084006,0xdd70dc10d920d630d340cd00ca10c720c430c140be50bb60b870b580b290afa0a960a680a3a0a0c09de09b009820954092608f808ca089c086e0840081207e407ce076a073b070c06dd06af0680066a0654063e061005ac057e0550052204f40490042c03c80364030002d202a402760248021a01ec01be0190012c00c800640000) else (0x16007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c01400410206102f8146040c205f02ec081fc0c205ffe05f027807ff817c0ae01ffe05f02d807ff81840be01fc205f027807ff81840be04fc205f02b807ff81840be057c205f02d807eba153ae03700f806002e81680a804cfa05d0268077e81840ba01dc205d0268077e81840ba04dc205d02d8077e81840ba05bc205d02d8137d816c0a601bb6053025806fd816c0a604bbe05b029806fd817c0b6053be05b029812ee816c0a601bf605d02d814ee816c0a604bbe05d02d814eb2153ac840eb00d803c01800b205602a0122b00d803c01640ac054024006308164092019f206102c815fb815c0a6017ae053023805fb815c0a6047be057029805fb817c0ae053be057029811ec815c0a6017ee05902b814ec815c0a6047be05902b814ea814c08a015ea0550298116e81540a6015ea05d02a814ee81540a6045b20550298057a81640aa053b20550298116e81640aa053a98546a6145a9845ea610d,0xc550bf10b8d0b290ac50a960a670a380a0a09dc09ae09800952092408f608c8089a0884082007f207c407960768073a070c06de06b006820654062605f805ca059c056e0540051204fc04e60482041e03f003c2039403660338030a02dc02ae02800252022401f601c8019a016c013e011000e200b4008600580042002c00160000)) else (if page < 8 then (0x1c40de067017f103781ac05fc40de06b027ff03881bc0d7f40da04d016f1036813405bf40e206d016fd03881b409bc40da06b016f103681ac09bac0c604b015fb035818c057ec0d6063025ef035818c057bc0d6063025fb03781ac0c7b40d6063015ed035818c097ec0da06b031ef03681ac0c7d20710348127881a4092029e903c81c40d3e40e2069014f1034819c053c40d2067024e7031811c04fdc0ce063013f7033818c08fbc0ce063013ef033818c08fdc0de067031e9033818c04fa40ce063023f7034819c0c7bc0d2067031f103681a40cb940c6045012f5032818c08bb40ca063012ed032818c08bd40da065031e9032818c04ba40ca063022f503481940c7b40d2065031d8c2a763081f5838c0d6063e7071819c0c7ca0e3032818ec407203501980c8063021008b8c0e6063011f181ac0c6023e303981ac0c7c6067031808f8c0e6067031f181ac0ce063e3032818c047c6073032818f8c0d6065031f1819c0ca063b08506c2111,0xb650b370b090adb0aad0a7f0a510a2309f509c70999096b093d090f08e108b308850857082907fb07cd079e07700741071306e506b70689065b062d05ff05d105a305750547051904eb04bd048f04610433040503d703a9037b034d031f030902f302c402950266020201d301a401750146011700e800b9008a005b002c00160000) else (if page < 9 then (0x2fe137bf847efe11dbf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe077037817ff81ec0ee05f8103f81dc0bf0207f03b81be040fe07b02fc081fc0f6077be85c6fa14dbe8506fa12fbe847efa11dbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cbd854ef40fa03f01f00f6072035016bf81ec0b603bfe07b03580efe81ec0d603bfe07d03d80eef2161bc03e010007903a01a00b0038bb854eec0f603f01e00ee072033015bf81dc0ae037fe07703380dfa81940aa035fa07502a80d7e81d40ca035f207502a80d7c81d40ca035fa07903a80d79818c0a6033f6073031814fb81cc0c6053ea073031814ee2141b884b6e2129b8847ee211db88446e00f004001c40dc06c0340142e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3881bc0da069fe06f02780bff81bc0ce02ffe06f033813ff81bc0d602ffe06f035813f881bc09e02ffe07103780bff81c40de04f,0xcfe0ce80cd20cbc0c580bf40b900b2c0afe0ad00aa10a720a430a1409fe09e809d209bc09a60990092c08c80864080007ea07860758072a06fc06ce06b80654063e05da05ac057e0550052204f404c60498046a043c040e03e003b2039c03860370035a0344032e02ca02660202019e01700142011400e600b8008a005c002e0000) else (0x56827412208dcb055822c1079609b045820eac13608b041e5823c116083ab047822c1073608f045820f2c11a08b041d582341160839b046822c1071e08d045820fa41920a9044d882a4122089a804c02401120860420023201300900448218108008c805402401120860420023201500980448218108008c90548264113920a9048822724132091044d48264122089c7053821c1078e097043820e9c12e087041e3823c10e083a7047821c1072e08f043820f1c112087041d3822410e08397044821c1071e089043820f1414a085041e2825410a083c504682141074a08d042820e5411a085041e2822410a083a504482141072a089042820e34112085041e1028812408a043021010746093041800e8c116083001c9822c106003a3043820c00726087041800e2c10e083001d1821410600393042820c00716085041800e1c10a083001e042078008002040fc07c03c01c00c1020710308106040fa061020c081f40e20418103f81840830207f0388106040fe07d020c081fc0fa071bf85c6fe161bf8506fe13b,0xc3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a360a0709d80982092c08d608800851082207f307c4079507660737070806d906aa067b064c061d05ee05bf059005610532050304d404a50476044703f103c2039303640335030602d702a80279024a021b020501a101720143011400e500b6008700580042002c00160000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x6d82ec13e09bdb05d8274137b609f04e826eec13e09d04dec02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b8050026412c09400c6c02e014009904b0220031b00b8050026412808800c6c82e4132089d904c8254113b20b904c825f64132097044d0826412e089d904c825c12b3209704a8226fc16e09f04bec835c132097d604f026012e092043005b5816c09804b824810c016d605b027812e092043005b5c16e09f04beb82dc132097d704f826412f6e09f04c825f5013809804a8248108014d505a825410baa0b504e8256d413a095042ea82d4132095b504c825410b6a09d04c82574c166093041e9826c126083d304b824c107a6095049820ec01400910470230110010d0050024411c08c0440043401600a00488238118010d0058028012208e0440043401600a00488230110010d10488234113a209104782268412208f044e8824411e08db1048823c11bde0cf057823f3813c090047822810c00ece057024011e08a043003b3815c09e047822810c00ecf057827c11f9e0af048823f3c13e091047d7827c12208fed06682b411bba0cd04e8236c415a091046e6027012008d0450210019980ac04802341140840066602b013808d04502100199a0ad04e82373415a091046e6827412208d,0xef30ec40e950e660e370de10d8b0d350cdf0c890c330c040bd50ba60b770b480b190aea0abb0a8c0a3609e0098a095b092c08fd08ce08780849081a07eb07bc078d075e072f070006d106a2064c05f605a0054a04f404c5049604670438040903da0384032e02d802a9027a024b021c01ed01be018f013900e3008d005e002f0000) else (0xc105882bc15b7c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f815e0aa053023805dde0bf057823fbc17e0b1057f883b41620adec05e02c015a0aa0520232f01600ad055029011802cec05e02c015a0aa05200b3b01780ad055029011802cb805802a414c0a404400a3a01700b00548298148028e805c02a414c0a404400a3a41720b1054f282d414a085e505a82b414b6a0ad05282179416a0a9052da82a414a085b505682a414bc60b3051820f8c1560a3041f1829c146083e3052828c107010708304143c20c10508247841820a104ce08284132091e1060828413bc20a104e82470414209d048e0828413a099e1060828413f820a104f82470414209f04cf0828413e09dc1050827c13bbc0be050027c1340960476f028013e09a04b023803dbc0be050027c13409600f6f02f814009f04d023803dbc0be050027c12c08e00f4f826c12e08fbc05002741340940460073701780a004e826812801cdc05e028013a09a04600737017809d04d025011801cdc05e028013a09404600737413a095046d0827412a08ddd04e826c11bba09d04d825674136095046d0827413608da104e826c12bf60db05d826efc17609f04dd0827c13a09bba04f0270136092045006b6813c09c04d824811401ada05d0270136092045006b6817409e04d824811401a,0xf900f610f0b0eb50e5f0e090dda0dab0d7c0d260cd00c7a0c240bce0b780b220af30ac40a950a660a370a0809d909aa097b094c091d08ed08be088f08600831080207d307a407750746071706e806b90663060d05b70561050b04dc0486043003da0384032e02ff02d002a102720243021401e501b601870158010200ac00560000)) else (if page < 13 then (0x30417e0bb04fe082fc1760afc105f82ec16ffa0bd05a8277f417a0b5056de82d415a09dfd06082f416b820bd05a82770417a0b5056fe82f41760b5bd05d82d413b7a0bb05a82b70417a0bb05afd02f81780bb05902a81357c0bc05d82c815409a01d7d02f81780bb05902a8075f40bc05d82c815409a01d7d82fc17609bf806002e416c0a804c00e3e41720b504cfc82e416a0a9b905a82a4133f20c105c82d7041720b504ce082e416a0a9f905c82dc16b720b705a8266e416e0b5054e082e416e0b5f605f02e016e0b2053025af81700b7059029812c036f605f02e016e0b205300dbd81700b7059029812c036b905b825c06f7e0b905b80dfdc17e0b905bfa02f01700b50590290129ea0b504a80d7d416a0a501ada829412a035f505e82d406b7a0b504a80d6f416a0a501afa82e416a035b905a825406b720b505280d6f41720b501afa82d4166035b5059825406b6a0b305280d6f416a0b301adc82d4166035bb05b82d4167e20c10588247c41820b1054e082c4152091f105882b4123e20c105882b7041620ad048e082c415a0a9f106082c415f820b10578247041620af054d882bc15a091,0xd460d170ce80cb90c8a0c5b0c2c0bfd0bce0b9f0b700b410b120ae30a8d0a3709e1098b095c090608d708a80879084a081b07ec07bd078e075f073006da0684062e05d805a9057a054b04f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 14 then (0xd1066832c18bd40da06703301960c20256d03381980cb0610228095d40ce066032c18408a0257503681980cb0610228095d40da067032c18408a0257883a41a20c9e106c8344193b00d006483181880880247403601a00c90630220091d20c90628227641920c5044f483641920c5d10648314113d20d10648317641a20c9062e4831c18a089e9064831c18bb20c90638317981ac0ce064031c184046d6067032018e0c2043011b9819c0c8063830810c046e606b032018e0c2043011b981ac0ce063830810c046d7067832418fc80d4066032018a0c20427203501980c80628308089a80cc06403141840840227203301900c50610210089c80d406403141840840227203501980c50610210089aa0cd0628117541920c5022e6832418a045e3069830c1070006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810106082c4083820b10508106020c105c8107041720a1020e082e416204180830417a041c105e8284083820bd0588106020c105f81070417e0a1020e082fc162041c105f82e4083820bf05e8107f817e0ba05b02b813c03eff05f82bc13ffe0bf05b827efc1760af04fff82fc1760b7bf05d82dc13ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057ff830417e0bb,0xf200ef10e9b0e450def0d990d430d140ce50c8f0c390c0a0bdb0bac0b7d0b4e0b1f0af00ac10a920a3c09e60990093a08e408b5085f080907b3075d070706b106820653062405f5059e054804f104c1049204620433040403d403a503760346031702e802b9028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3641ae0c904cf083641ae099e106c835c193ec0de06c035c18c09602b7b835c1a6097d7069831c12fee0d7069831f7c1ae0d304bfb837c1ae0d3df06b834c18fb20d7069825fdc1b20d7069ec835c1a60c7df06c835c1a7e80dc06c035418809402a6a834c18a095f506a834c18bba0d50698257d41ba0d5069ee83541a60c5d906a834c12bea0d906a834f641aa0d3062ee83641aa0d3f206d03581a80d3061024bcc1a6093029ed834c126053f306d834c0a7ae0d3049814fcc1ae0d3029ed835c1a6053d5069824c0a7e60d5069814f6c1aa0d3029eb83541a6053f10708344123e20d10648247841a20c9048f883841a20c9f10688334123c20d10668247c41c20d1066f8834419e091e1068833c123e20e1068833f4419e0c9048f8834419e0c9e1068833c193a20cf0668247c41a20cf066f0834419e0cde106f834419fdc0de068033c1940c60477703781a00cf065031809ddc0de068033c19408e02776833418a08ddd066831411bda0dd06683174419a0c5046f6834419a0c5dd068833418b9a0cb0628237b419a0cb062ee83341960c5,0xcaa0c7b0c4c0c1d0bc70b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f1099b096c093d090e08df08b008810852082307f4079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9025301fd01a701780149011a00eb00bc008d005e002f0000)))) else (if page < 18 then (if page < 16 then (0x7983ac1c6063e7071828c0c7e60e7071818fac1ce0e3031f2838c146063f3072838c0c7d60e5071818f9c1ca0e3031c001c20de06e03601a0060e106f03701b00d00500182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183841ba0d9068f0837c1b20d1e106f83741a3c20df06e8366020ff070837ffc1be0cf04fff837c1ae09fdf06b833c13fbe0db067827ffc1c20df04ff0837c19e09fff070837c19fc20df06b827ffc1c20df06bf0837c1ae0cfe106f836c13ffe0e106f836f841be0db067c041fa0e106efe03801ba0da06a03300b9c00dd06d035019809c02e7e03801ba0da06a02700b9f80dd06d035019809c02e7e837419a09dfd06e835413bfa0e106e8277841ba0cd04efe83841ba0cde106e835413bfa0e106e8357f41ba0db04eee836c19a09de106e836c13bfa0e106e836f841ba0db066f0837c1ba0dbfa06f03701b60ca04d016bec1b60d304ded834c19609bfb06d834c197be0db069826fec1be0db069ef836c1a60cbdd06d834c137f60dd06d834f741b60d3065ef83741b60d3f806c83581a80c804c0163841b20c904cf083641aa099,0xd9b0d6c0d3d0d0e0cdf0cb00c810c520c230bcc0b760b1f0ac80a710a1a09eb09bc098d095e092e08ff08d008a108720843081407e507b607870758072906fa06cb069b064505ef05990543051404e504b604870458042903fa03cb039c036d033e030f02e0028a025b022c01fd01ce019f01700141011200e300b4005e002f0000) else (if page < 17 then (0x3e41ea0e505afe83e41ea0b5f3071834c167f60f3071834fdc1e60e3069fa83cc1c60d38003c41dc0ec07402c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec07403401600708083c41d20b18083c41de0b18083c41de0e98083c41de0edf107783b41d3fc0f007783a81cc0ce0377f03c01de0ea07302b80dde00ef075039819c0ae0377f03bc1d40e606702b80dde20ef06782bffc1e20ef057ff83c41de0cffc07803b41d40e406601b3c01da0ea072033015806ced06682b40dbfa0ed06682b7c41da0cd056fe83c41da0adfd07883b419bd60e306582afec1d60e3055fd83ac1c60cbef075838c157de0eb071832fec1de0eb071f683ac1c60abed075838c197f60ed075838fbc1da0eb071fc03c01d20e607203200d1f00f007483981c80a80347c03a41cc0e406402a00d1ce0e3063829fdc1ce0e3053fb839c1c60c7ef073838c14fde0e7071831fdc1de0e7071f4839c1c60a7e9073838c18fee0e9073838fbc1d20e7071f2838c18a0a5f5072838c18bda0e50718297b41ca0e3062fa83b41ca0e3e9072838c14bd20e50718317d41d20e5071f683a41ca0e3f207503981c80e3061028bcc1c60a3031f5838c146063,0xdea0dbb0d8c0d5d0d2e0cff0cd00c790c220bcb0b740b440b140ae40ab40a850a2f09d90983092d08fe08cf08a0084a07f407c5079607670738070906da06ab067c064d061e05ef05c005910562053304dd04870431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4005e002f0000) else (0x1420219f00fce80766c037320199700bca8056440231e00f8d006c48026020fe07c03c01c00c00404041e20e1060c041fa0e1060c041fa0f1060c041fa0f1070c041fe0e1060c041fe0f1060c041fe0f1070c041fe0fd060c041fe0fd070c001fe0fa07b03b81bc0be8003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fb06f82fffc1f60ef05fff83ec1ee0bfff07d83dc1df0107f83bc17f0107f83dc17f0107f83ec1df0007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83d41da0dd8083f41ea0edfd07d83b41bbfa0fb07a8377f41f60f5076c041fa0fb076c041fa0fb07ac041fe0fd07dff03f01f60f207503680f5fc0fc07d83c81d40ba03d7e03ec1e40ea06d02e80f5fc0fb07903a81b40ba03d7f83ec1b60bbfd07d836c177fe0fd07d82effc1fa0fb06dff03e01ee0f207303580edfc0f807b83c81cc0b603b7c03dc1e40e606b02d80edfe0f706b82dff01f00f507903901a8074f5072835416bfa0f506a82d7f41ea0e505afc83d41aa0b5,0xdc90db40d9f0d8a0d750d600d4b0d360d210d0c0cf70ce20c8b0c5b0c2b0bfb0bcb0b9b0b6b0b3b0b0b0adb0a840a2d09d6097f092808d108a208730844081507e507b50785072e06d70680062a05d305a405740545051604e704b704870457040103ab035502ff02d002a10272024301ed01970141011200bc008d005e002f0000))) else (if page < 19 then (0xf5077e23ff50783e00eac47bfc0f805181f80f1f80f805181f00f1f00a303c01cfe01e00a303c01c3e01c00a303c0183e019c0a303c013be01980a303c0133e01900a303c0123e01740a303c00ebe016c0a303c00dbe015c0a303c00bbe01580a303c00b3f81500a303f00a3e01500a303c00a3e014609e03c007be014609c03c0073e014609803c0063e0146078009fc028c12007800867831418204f0228107141820bb02281040778a0c105b8114082037c505d82dc08a03b01be082ec16e04101d80df9c1c50e0710383ba0dbf103801b6e7833b9e04ee283138a044e0830382040dd82eb7603adb82db6e036808207fc0fffa07dfb03dfb81dfc40e3de06fed036f481a7840c3be05fdd02eec8167440a39a04dcb025e481271c08f7e03fb1018d780beb405b52029,0x9580934091d08f908bd08810852081607da079e0762072606ea06ae0672063605fa05be05820546050a04db049f0456040d03c4037b0332030f02f902e302c002aa0294027e02680252023c0226021001fa01e401ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 20 then (0x19c8cba243ce065b121e6e32c890e42061010b2e19272d191f2418d72318cf1a188719187f1018370f182f0617e70517defc1796fb178ef21746f1173ee816f6e716eede16a6dd169ed41656d3164eca1606c915fec015ac4275f8ad2213848124012ad4557ad0555aac541105d542a0c1408a005540295881e06043001a9508160404200128ad1427f8a068a14068013ac4f74009db3b09ae2779d84d99b04c313acd8262cc425789be6212c658126c4db2c093b27090e2699384899104758e845f12fc74230c60226c4c21cc38212c242078946121046080ff7fc1f4fd03d5,0x6fd06d806b3068e066a0652063a0622060a05f205da05c205aa0592057a0562054a0532051a050204ea04d204ba04a2048a0472045a0435041003ec03d403bc0397037f035b0336031202fa02d602cb02a6028e02690251022c021401ef01d701b2019a0175015d01380120010800e300cb00b3009b0083005e0046002e00170000) else (0x3d4fa83c989ffd41e57ca1dfc4fbe50f03e00ed6279f0076d9e01f0078ed8757139f6c3acf6a3aa89ce7207901cbac1d0c4e3d60e8bd50e83d10e5e26be88731e8072b135f40396cd40ea03573038d899f961c5c4cfca8e2a267e547179981cc066e2c701132f1437f8996640720193801bb77f1baf761b5c4b7bb0db3ba8daf2d03680b5b60d86257db06c5dac6c39581ac056d886af12aec235689565406a0153571a6f561a674d1a1f4c1a174319cf4219c73b19844879d0cbe243,0x5e205d705b2059a0575055d0538052004fc04d704bf049a047604510439042103fc03e403bf03a70383035e0339031402fc02d802b3028e026a0252023a021501fd01e501c1019c0184016c0148012300fe00da00c200aa0092007a0062004a00250000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1329 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5518 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5518 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5518 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5518 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5518 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5518 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5518 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5518 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5518 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5518 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5518 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5518 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5518 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5518 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5518 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5518 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5518 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5518 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<5518 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<5518 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 49, refAt (1280+i.val)<5518 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1329) : refAt i<5518 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he15_18 : i<1152
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
      · by_cases he18_19 : i<1216
        · have h := seedPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<5518, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1329) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5518, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1329
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61900064177e0c2e000e82eec177c001d05db82ee8003a0bb305db00074175e0bb2000e82eac175c001d05d382ea8003a0ba3000302e8c174c001505cf80018173e0ba2000a82e6c000c0b9b05cf0005415260006054982e68002a0a8f05490007415160a8e000e82a1c1514001d054182a18003a0a7f05410007414f60a7e000e829dc000c0a77053d0003414e600060539829d8001a0a6f0003029bc14e4000d04fd8001813f60a6e0006827dc13f4000504f9827d8000a09ef04f90001413d609ee00028279c13d4000504f182798000a09df04f10001413b609de00028275c13b4000504d582758000a09a704d500014134609a600028267c1344000504cd82678000a099704cd000141326099600028263c1324000504c582638000a098704c500014130609860002825fc1304000504bd825f8000a097704bd0001412e609760002825bc12e4000504b5825b8000a096704b50001412c6096600028257c12c4000504ad82578000a000300030000c12b4000104ab8001812ae095600008254c000c095304a900004129e000604a7825380002094b00030252c1294000104a380018128e094600008250c000c094304a100004127e0006049f824f80002093b0003024ec12740001049b80018126e09360000821cc10e400190437821b80032086b04350006410ce0866000c8218c10c40019042f821780032085b00090216c10b40009042b8004810ae085600048214c00240853042900024109e0012042782138001207d703eb000440fa607d2000881f3c0f9c001103e581f28002207c703e3000440f8607c2000881efc0f7c001103dd81ee8002207b703db000440f6607b2000881e5c0f2c001103c981e480022078f03c7000440f16078a000881e1c0f0c001103c181e080022077f03bf000440ef6077a000881ddc0eec001103b981dc80022076b03b5000440ece0766000881d8c0ec4001103af81d780022075b03ad000440eae0756000881d4c0ea4001103a781d380022074b03a5000440e7e0012039f81cf8002a073b000901cec0e740015039b800480e6e0736000a81ccc00240733025f01cc40e5e0012039781cb8002a072b000901cac0e5400150393800480e4e0726000a81c8c002407230391000540e3e0012038f81c78002a071b000901c6c0e340015038b800480e2e0716000a81c4c002407130389000540e1e0012038781c38002a070b000901c2c0e140015034d81a6800120697034b000240d260692000481a3c0d1c0009034581a28001206870343000240d0606820004819fc0cfc0009033d819e800120677033b000240cb6065a00048195c0cac00090329819480012064f0327000240c96064a00048191c0c8c00090321819080012063f031f000240c76063a0004818dc0c6c00090319818c80012062f0317000240c56062a00048189c0c4c00090311818880012061f030f000240c36061a00048185c0c2c0009030981848001205fb0005017ec0bf4000d02fb800280bee05f60006817cc001405f302f9000340bde000a02f7812f80bda05eb0005017ac0bd4000d02f3800280bce05e600068178c001405e302f1000340bbe000a02ef81778001a05db00050176c0bb4000d02eb800280bae05d600068174c001405d302e9000340b9e000a02e781738001a05cb00050172c0b94000d02e3800280b8e05c600068150c097c0541029f812f80a7a053b025f014e40a6e04be029a814cc097c05310287812f80a1a050b025f014240a0e04be02828140c097c0501027f812f809fa04f3025f013c409de04be0276813ac097c04e90273812f809ca04e3025f0138409be04de025f80028097e0012025f812f800020437021b0006408660432000c810bc085c00190215810a80032042702130006408460422000c8107c083c0019020d8106800320417020b0006408260412000c80f6c07b4001901eb80f58003203d301e900064079e03ce000c80f2c0794001901e380f18003203c301e100064077e03be000c80eec0774001901db80ed800320377000d00ddc06ec001d01b98006806e60372000e80dbc0034036f01b70007406d6036a000c80d9c0034036701b30007406c6001a01b180d88003a035f000d00d7c06bc001d01ad8006806b6035a000e80d5c0034035701ab0007406a6001a01a980d48003a034f000d00d3c069c001d01a5800680696034a000e80d1c0034034701a3000740686001a01a180d08003a033f000d00cfc067c001d019d800680676033a000e80cdc00340337019b000740666001a019980cc8003a032f000d00cbc065c001d019580ca800320257000d0095c04ac001d0129809480032024f0127000640496024a000c8091c048c00190121809080032023f011f0006404760002011d808e8002202370001008dc046c0011011980008046602320008808bc0004022f0117000440306001a00c180608003a017f00bf0006402f6017a000c805dc02ec001900b9805c80032016f00b70006402d6016a000c8059c0004016700b30002402c6000200b1805880012015f00010057c02bc000900ad8000802b6015a0004803cc01e400010077803b8000200eb00750000401ce00e600008038c01c40001006f80378000200db006d0000401ae00d600008034c01a40001006780338000200a3005100004013e009e00008026c01340001004b8025800020093004900004011e008e00008022c011400010043802180002008300410000400fe007e0000801ec00f40001003b801d80002007300390000400de006e0000801ac00d400010033801980002006300310000400be005e00008016c00b40001002b8000800ae005600028014c00040053002900014009e0002002780138000a004b002500004008e0002002380118000a004300010010c00840005001f80008007e003e0002800ec0004003b001d00014006e0002001b800d8000a00330001000cc00640005001780008005e002e0002800ac0004002b001500014004e0002001380098000a002300010008c00440005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe8337c19cc001d066d83388003a0cd7066f0007419a60cda000e8333c19ac001d065983348003a0caf06670007419560cb2000e8329c195c001d0651832a8003a0c9f06530007419360ca2000e8325c193c001d064983268003a0c8f064b0007418de0c92000e831ac191c001d0633831b8003a001b000f0006c18d4001906318007818c60c66000c8317c003c0c5f06310006418b6001e062d8317800320c57000f0315c18b4001906298007818a60c56000c8313c003c0c4f0629000641896001e06258313800320c47000f0311c1894001906218007818860c46000c830fc003c0c3f0621000641876001e061d830f800320c37000f030dc1874001906198007818660c36000c830bc003c0c2f) (ReplayFast.packedGroup 2 0x1b56000606f48369c000c0db106d1800181b5a0d9b0003036a41b2e000606d28364c000c0da106c7800181b320d8b0003036541b0e000606c8835dc000c0d8d0679800181b120cef06c30001c001c0007000b0001c1aec00050675833c8003a0ce706770007419c60cea))))
def a0 : List (Nat × Nat) := [(0,0x146093), (1,0xc3), (6,0x1ea095), (8,0xe005), (9,0x16005), (10,0x26005), (11,0x46005), (12,0x16007), (13,0x26007), (14,0x46007), (15,0x2600b), (16,0x4600b), (17,0x46013), (18,0x408084022009002800c004), (19,0x10a005), (20,0x126013), (21,0x146023), (22,0x34012005), (23,0x54012005), (24,0x94012005), (25,0x114012005), (26,0x5401a005), (27,0x9401a005), (28,0x11401a005), (29,0x11402a005), (30,0x11404a005), (31,0x3c012007), (32,0x5c012007), (33,0x9c012007), (34,0x11c012007), (35,0x5c01e007), (36,0x9c01e007), (37,0x11c01e007), (38,0x9c02e007), (39,0x11c02e007), (40,0x11c04e007), (51,0x3c01a00b), (52,0x6c01a00b), (53,0xac01a00b), (54,0x12c01a00b), (55,0x6c01e00b), (56,0xac01e00b), (57,0x12c01e00b), (58,0xac03600b), (59,0x12c03600b), (60,0x12c05600b), (86,0x2a013), (87,0x2e013), (88,0x36013), (89,0x66013), (90,0x74032015), (91,0x6402a005), (92,0x154032015), (93,0x7402a005), (94,0x15403a015), (95,0x15402a005), (96,0x12a015), (139,0x4a023), (140,0x4e023), (141,0x56023), (142,0x66023), (143,0xb4052025), (144,0xa404a005), (145,0x194052025), (146,0xb404a005), (147,0x19405a025), (148,0x19404a005), (149,0x14a025), (202,0xec06e033), (203,0x72033), (204,0x7a033), (205,0x66025), (206,0x66015), (207,0xea033), (208,0x7a039), (209,0x72025), (210,0x72015), (211,0xea039), (212,0x7a025), (213,0x7a015), (214,0xea03d), (215,0x4a015), (216,0xea025), (217,0xea015), (218,0x4d00e803c01c00c8048014), (219,0x172039), (220,0x17a03d), (221,0x1ea075), (237,0x104072037), (238,0xe406e029), (239,0xe406e019), (240,0x1e4072037), (241,0x104072029), (242,0x104072019), (243,0x1e4082039), (244,0xe4052019), (245,0x1e4072029), (246,0x1e4072019), (260,0x10407a03b), (261,0xf407602d), (262,0xf407601d), (263,0x1f407a03b), (264,0x10407a02d), (265,0x10407a01d), (266,0x1f408203d), (267,0xf405a01d), (268,0x1f407a02d), (269,0x1f407a01d), (303,0x43), (311,0x51018806402a013008a004), (312,0x51018806402a012008a004), (313,0x510188064026012008a004), (314,0x510188054026012008a004), (315,0x51018806402a0130090045), (316,0x5100c8054026012008a004), (319,0x51818c06602b013808e006), (320,0x51818c06602b012008e006), (321,0x51818c066027012008e006), (322,0x51818c056027012008e006), (323,0x51818c06602b0138090047), (332,0x52819406a02d013809600a), (333,0x52819406a02d013009600a), (334,0x52819406a027013009600a), (335,0x52819405a027013009600a), (336,0x52819406a02d013809804b), (369,0xae055), (370,0xb6055), (371,0xe6055), (372,0xaa013), (373,0xb6057), (374,0xe6057), (375,0xae013), (376,0xe605b), (377,0xb6013), (378,0xe6013), (379,0x2a407202d01580a8012), (380,0x1aa055), (381,0x1ae057), (382,0x1b605b), (388,0x1740b2055), (389,0x1640aa045), (390,0x1d40b2055), (391,0x1640aa015), (392,0x1740aa045), (393,0x1d40ba055), (394,0x1740aa015), (395,0x1d40aa045), (396,0x15408a015), (397,0x17c0b2057), (398,0x1640ae047), (399,0x1dc0b2057), (400,0x1640ae017), (401,0x17c0ae047), (402,0x1dc0be057), (403,0x17c0ae017), (404,0x1dc0ae047), (405,0x15c08e017), (406,0x1dc0ae017), (413,0x17c0ba05b), (414,0x1740b604b), (415,0x1ec0ba05b), (416,0x1740b601b), (417,0x17c0b604b), (418,0x1ec0be05b), (419,0x17c0b601b), (420,0x1ec0b604b), (421,0x16c09601b), (422,0x1ec0b601b), (450,0xce065), (451,0xd6065), (452,0xe6065), (453,0xca023), (454,0xd6067), (455,0xe6067), (456,0xce023), (457,0xe606b), (458,0xd6023), (459,0xe6023), (460,0x2c407203501980c8022), (461,0x1ca065), (462,0x1ce067), (463,0x1d606b), (466,0x1b40d2065), (467,0x1d40d2065), (468,0x1a40ca045), (469,0x1a40ca025), (470,0x1d40da065), (471,0x1b40ca045), (472,0x1b40ca025), (473,0x1d40ca045), (474,0x19408a025), (476,0x1bc0d2067), (477,0x1dc0d2067), (478,0x1a40ce047), (479,0x1a40ce027), (480,0x1dc0de067), (481,0x1bc0ce047), (482,0x1bc0ce027), (483,0x1dc0ce047), (484,0x1dc0ce027), (485,0x19c08e027), (492,0x1bc0da06b), (493,0x1ec0da06b), (494,0x1b40d604b), (495,0x1b40d602b), (496,0x1ec0de06b), (497,0x1bc0d604b), (498,0x1bc0d602b), (499,0x1ec0d604b), (500,0x1ec0d602b), (501,0x1ac09602b), (531,0xea073), (532,0xee073), (533,0xf6073), (534,0xe6033), (535,0x1f40f2075), (536,0x1e40ea065), (537,0x1e40ea055), (538,0x1f40ea065), (539,0x1f40ea055), (540,0x1d40ca055), (589,0x10e085), (590,0x116085), (591,0x126085), (592,0x146085), (593,0x116087), (594,0x126087), (595,0x146087), (596,0x12608b), (597,0x14608b), (598,0x1840a2049022810c084), (599,0x234112085), (600,0x254112085), (601,0x294112085), (602,0x314112085), (603,0x25411a085), (604,0x29411a085), (605,0x31411a085), (606,0x31412a085), (607,0x31414a085), (608,0x23c112087), (609,0x25c112087), (610,0x29c112087), (611,0x31c112087), (612,0x25c11e087), (613,0x29c11e087), (614,0x31c11e087), (615,0x29c12e087), (616,0x31c12e087), (617,0x31c14e087), (618,0x23c11a08b), (629,0x26c11a08b), (630,0x2ac11a08b), (631,0x32c11a08b), (632,0x26c11e08b), (633,0x2ac11e08b), (634,0x32c11e08b), (635,0x2ac13608b), (636,0x32c13608b), (637,0x32c15608b), (638,0x12a093), (667,0x12e093), (668,0x136093), (669,0x166093), (670,0x274132095), (671,0x26412a085), (672,0x354132095), (673,0x27412a085), (674,0x35413a095), (675,0x35412a085), (676,0x14a0a3), (742,0x14e0a3), (743,0x1560a3), (744,0x1660a3), (745,0x2b41520a5), (746,0x2a414a085), (747,0x3941520a5), (748,0x2b414a085), (749,0x39415a0a5), (750,0x39414a085), (751,0x2ec16e0b3), (779,0x1720b3), (780,0x17a0b3), (781,0x1660a5), (782,0x166095), (783,0x1ea0b3), (784,0x17a0b9), (785,0x1720a5), (786,0x172095), (787,0x1ea0b9), (788,0x17a0a5), (789,0x17a095), (790,0x1ea0bd), (791,0x14a095), (792,0x1ea0a5), (793,0x1e80bc05c02c8148094), (794,0x3041720b7), (795,0x2e416e0a9), (803,0x2e416e099), (804,0x3e41720b7), (805,0x3041720a9), (806,0x304172099), (807,0x3e41820b9), (808,0x2e4152099), (809,0x3e41720a9), (810,0x3e4172099), (811,0x30417a0bb), (812,0x2f41760ad), (819,0x2f417609d), (820,0x3f417a0bb), (821,0x30417a0ad), (822,0x30417a09d), (823,0x3f41820bd), (824,0x2f415a09d), (825,0x3f417a0ad), (826,0x3f417a09d), (827,0x1c80d40660314108044), (828,0x1c80d40640314108044), (861,0x1c80cc0640314108044), (865,0x1a80cc0640314108044), (866,0x1c80d4066032018a044), (867,0x1c80d4066032018a084), (868,0x1cc0d6067031c10c046), (869,0x1cc0d6064031c10c046), (870,0x1cc0ce064031c10c046), (872,0x1ac0ce064031c10c046), (873,0x1cc0d6067032018e046), (874,0x1d40da067032c11404a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9770282c256c0a0b050501344169e0ba205a782e68169e0b4e070380db81c0e03b6070380f281c0e12ce070384ac81c0e0a9a0703832181c0e121207038342809120b4f096302d3c17440b4f05cf02d3c17340b4f054902d3c09040b4f024902d3c19ac0b4f090902d3c1c0c0b4f051102d3c17ac0b4f05ff02d3c1aac0b4f096502d3c08ac0b4f022302d3c087c0b4f097902d3c24bc0b4f096702d3c25a40b4f066302d3c1f640b4f06b502d3c19040b4f064302d3c19840b4f093b02d3c24f40b4f08c302d3c169c0e0b09530382c1c140f6f070b038941c0e1212070384b181c0e0cd6070382e881c0e0b9e070382e681c0e0a92070382f681c0e0bd2070382ff81c0e0d56070384b281c0e04560703811181c0e043e070384bc81c0e125e070384b381c0e12d20703833181c0e0fb20703835a81c0e0c820703832181c0e0cc20703849d81c0e127a0703846181c0e0b4e070384a981c0e0e120703838181c4a08c7066b0231c173c08c705490231c140c08c7060b02f640ae6120e02b980c980ae6031602b984aa80ae612c602b9828180ae60a2a02b9838f814c2056b02b5015cc0ae4082d026982e7809a60a9202698481809a6109a05e88049c1744012705cd0049c06dc012701df0049c18fc12cd008f812f8023e127a008f849d8023e12e2008f84ab8023e0012008f80008023e0056008f835e8023e0d7e008f84b68023e0e8e008f81368023e0ef6008f83f38023e0fd6008f83998023e1226008f83908023e0e6a008f84b98023e1282008f84aa8023e1292008f849b8023e0326008f81348023e0f62008f84ad8023e0426008f80418023e021a008f80738023e01de008f80538023e0126008f80478009204d309730134c25b404d307f90134c1e6404d305cf0134c152404d309770134c1edc04d303f10134c269c04d304910134c19b404d308530134c115404d304630134c0aac04d308ed0134c021404d305e904b14098e127a0263849d8098e04c602698134827e612d609f9835e825b20d6f0009035bc1fe40d6f0969035bc19fc0b1906b584a38250a08bf017d022fc117c0d6b0157035ac06c408b105cb835b8172e0b9606b484d7c1744135f05cd04d7c1d9c135f07690322425861236096183f6825860b9607ee823cc0ee408f303bb023c40ede076e0961821a81162121709030485c17ac121705ed0485c144410a5048982e6812260a92048984af812260c0605e48243c24c4090f092f0243c1744090f05490243c0004090f04a10243c18f4090f054d0243c152c0c6504858223812160912048581178121608ee048581fc81216087a048581cc81216074602f6820fc08bc083f048501be4070e083e01c382438070e01e601c380e1811da0b1b05d102c6c173c0b1b096902c6c195c0b1b066302c6c19840b1b058d0485c249c114106c982e881b260b9a06c9832081b260c8606c983b782242028b091d00a2c1734028b054900a2c05140d9309070364c179412bd022f8223808be045e04748222c076c088b02270222c045404910443822181116088a037a8197c0cbc0d930351017b410660802041981b3811ca07a7090b036440f460b9a03d182a480f4607a203d381e98106612c20419826e8178a07af094101ebc173407af054901ebc25e407af097301ebc25bc07af097101ebc0b3c07af040101ebc106407af041701ebc0f5407af03d704d7c241c135f095f04d7c1794135f063704d7c192c135f093104d7c24e4134509ab80f0826ae03ce09ab8497826ae126e09a284d3c083c134f021504d3c24cc134f093704d3c251413450261849d8098604c2093c84d1c252412850891849282242133f0a4104cdc291c132f0a4f04cac295413230a5904c7c298414b9098385018260a131b0a0104c14262e13fe098284c3c27f41305098584fd8260e04be09838001827e212fb097d04c0c26041307098304c2c2614130f09870443c262c110f098d0443c263c110f09910442c2654110b09970441c266c1103099f043fc268c10fb09a7043dc26ac10f309b304d74003e110e000e843bc2214001d087584418003a108b088100074210e10fe000e8005c21f4001d000780058001e10f600068420c002c108308790003420fe0016083f843b8001a107b000b041ec21d4000d083b84228002a107308430005420de1082000a841ac20fc00150833841e8002a1057083b0005420a61072000a8413c20dc00150825841a8002a104708330005420861056000a840fc20a40015081d84138002a103708250005420661046000a840bc208400150815840f8002a1027081d0005420461036000a8407c20640015080d840b8002a101708150005420261026000a8403c20440015080584078002a1007080d0005420061016000a83ffc2024001507fd84038002a0ff7000b03fdc000c100900098005800261006000883fcc002c0ff30801000441fde001607f783ff800220feb000b03fac1ff4001107f3800581fce0ff6000883f8c002c0fe307f9000441e660016079983fb800220f2f000b03cbc1fd400110795800581e560fe6000883c9c002c0f2707f1000441e460f32000683c7c1e5c000d078d83ca8001a0f170793000341e260f22000683c3c1e3c000d077783c68001a0eeb078b000341dce0f12000683b8c1e1c000d076f83bb8001a0edb0775000341dae0ee6000683b4c1dc4000d076783b78001a0ecb076d000341d860ed6000683afc1da4000d075d83b38001a0eb70765000341d660ec2000683abc1d7c000d075583ae8001a0ea7075b000341d460eb2000683a7c1d5c000d074d83aa8001a0e970753000341d260ea2000683a3c001c0e8f000303a740016000e000583a6800120e8b000703a2c1d2c00090743800381d0e0e92000483a0c001c0e830747000241cfe000e073f83a2800120e7b0007039ec1d0c0009073b800381cee0e820004837ec001c0dfb073f000241bee000e06fb839e800120df30007037cc1cec000906f7800181bf20deb0003037d41b66000606f8836bc000c0ded) (ReplayFast.packedGroup 3 0x9378445824de0d82074683ecc19640fb3066b03ecc24d40fb3093903ecc2514134507b784b181ede0a0a07b782d381ede128207b7800481ede0ba207b782e781ede0b9a07b782a481ede000207b782f581ede0e0a07b7812081ede049207b782ff81ede0d3e07b7835581ede12ca07b7811581ede044607b7810f81ede12f207b7849781ede12ce07b784b481ede0cc607b7835a81ede0c8207b782bf81ede127607b7849e81ede111607b7836081d1a0e0b01db0382c078c0e0b092f0382c257c0e0b09a30382c18241271070382e881c0e0b9e0703812081c0e0492070382ff81c0e0d3e070384b281c0e04560703810f81c0e12f2070384b481c0e112a06608282c06e40a0b02150282c084c0a0b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x22b82e7808ae0b9a022b82a4808ae0002022b82d3808ae1282022b83ec808ae0f6e022b8425808ae109a022b8427808ae1216022b8382808ae0482022b8124808ae0bfe022b834f808ae0d56022b84b2808ae045609378111824de043e093784bc824de125e093784b3824de12d209378331824de0d6a09378320824de0afe0937849d824de127a) (ReplayFast.packedGroup 0 0x22b84b1808ae0a0a022b8004808ae0ff2022b83cc808ae0ba2))))
def a1 : List (Nat × Nat) := [(2,0x1e6093), (3,0x1e60b3), (4,0x1e60a3), (5,0x3f41f20f5), (7,0x3d41ca0d5), (71,0x1c508104001f00de06d03241820a305001e80f006002e013c09401a), (73,0x3e01ec0a304b01e0072019), (162,0x3e01700a303c01c40d2031), (225,0x17107f02dc13c08003f81e80bc03e01b808003e00e), (277,0x5001f00cd051827c10007802080c0058020), (279,0x17e07f02000fe07d0370178076037), (304,0x71409a049), (305,0x1c507c028c0f0055), (308,0x1fa0cd05e02b414608c), (346,0x170078033c100071036017c09e030), (348,0x1f00cf066828c14009f03c01c4082031), (407,0x15203e81e40e406102e81640a8012), (475,0x17c07e02000fa07a03881a40ca03c), (488,0xfe06482e014609903f01e40e2069), (489,0xe606b033818e086), (491,0x5c01fc0f8078038019c0a304001e00d8049), (524,0x17e07f02000fe076038818409e03e), (527,0xfe07002000fe07d03701840bc05c02800ec06e020), (545,0x7c038010007903a01a00c205e02c0140070020), (546,0x14004001fc0c204101e00dc060011), (559,0x4bc1f80ac04001f40f406c01e00c005a02a), (561,0x19a0c1056828c12202c), (572,0xbf03f810007f03d01a40ce03e), (578,0xbf03f80fe07d03901c40cc06402f01680a803e01d80dc044012), (579,0x1b707a03501780a304f827012e014), (580,0x7c03a01820b8057828c0f0028), (642,0x3e019a0ad05181e008203d), (710,0x1fc0fc07c03c81d40c105f028c0f003a), (741,0x3841820be05e02e0160040), (858,0x3881b6), (859,0x7f03f01f00c1051827c0f003a), (868,0xfe07c03c81cc0be05c02dc146036), (875,0x1d40da066032c11404a), (876,0x1d40ce066032c11404a), (890,0x1b40ce066032c11404a), (891,0x1d40da067033019604a), (892,0x1ae0d5), (893,0x1b60d5), (894,0x1e60d5), (897,0x2800fd07c02f01620ad05182000f004101e00e0060020), (898,0xe703e01620ad05181e0082039), (925,0x1aa093), (926,0x1b60d7), (927,0x1e60d7), (928,0x1ae093), (929,0x1e60db), (930,0x1b6093), (931,0xf206d03581a8092), (932,0x3741b20d5), (933,0x3641aa0c5), (934,0x3d41b20d5), (935,0x3641aa095), (936,0x3741aa0c5), (937,0x3d41ba0d5), (938,0x3741aa095), (939,0x3d41aa0c5), (940,0x35418a095), (941,0x37c1b20d7), (942,0x3641ae0c7), (943,0x3dc1b20d7), (944,0x3641ae097), (946,0x37c1ae0c7), (947,0x3dc1be0d7), (948,0x37c1ae097), (949,0x3dc1ae0c7), (950,0x35c18e097), (951,0x3dc1ae097), (952,0x37c1ba0db), (953,0x3741b60cb), (954,0x3ec1ba0db), (955,0x3741b609b), (963,0x37c1b60cb), (964,0x3ec1be0db), (965,0x37c1b609b), (966,0x3ec1b60cb), (967,0x36c19609b), (968,0x3ec1b609b), (969,0x1ce0e5), (970,0x1d60e5), (971,0x1e60e5), (972,0x1ca0a3), (1004,0x73817a0ad), (1016,0x1d60e7), (1017,0x1e60e7), (1018,0x1ce0a3), (1019,0x1e60eb), (1020,0x1d60a3), (1021,0xf207503981c80a2), (1022,0x3b41d20e5), (1023,0x3d41d20e5), (1024,0x3a41ca0c5), (1025,0x3a41ca0a5), (1026,0x3d41da0e5), (1027,0x3b41ca0c5), (1028,0x3b41ca0a5), (1029,0x3d41ca0c5), (1030,0x39418a0a5), (1031,0x3bc1d20e7), (1032,0x3dc1d20e7), (1033,0x3a41ce0c7), (1034,0x3a41ce0a7), (1035,0x3dc1de0e7), (1036,0x3bc1ce0c7), (1037,0x3bc1ce0a7), (1038,0x3dc1ce0c7), (1039,0x3dc1ce0a7), (1040,0x39c18e0a7), (1041,0x3bc1da0eb), (1042,0x3ec1da0eb), (1043,0x3b41d60cb), (1044,0x3b41d60ab), (1045,0x3ec1de0eb), (1049,0x3bc1d60cb), (1050,0x3bc1d60ab), (1051,0x3ec1d60cb), (1052,0x3ec1d60ab), (1053,0x3ac1960ab), (1054,0x1ea0f3), (1055,0x1ee0f3), (1056,0x1f60f3), (1057,0x3e41ea0e5), (1058,0x3e41ea0d5), (1082,0x3f41ea0e5), (1083,0x3f41ea0d5), (1084,0x501), (1085,0x4ed), (1086,0x4d9), (1087,0x4c5), (1088,0x4b1), (1089,0x49d), (1090,0x475), (1091,0x425), (1096,0x1fc0f807b83c81cc0d6), (1157,0x1f80f007503901780b005682a814806c), (1200,0x1c20de06e03601a00c1), (1214,0x3c1), (1216,0x3d5), (1217,0xcec661), (1218,0xcdc659), (1219,0xce065b), (1221,0xce465d), (1222,0xce865f), (1223,0x795), (1224,0x781), (1226,0x76d), (1227,0x759), (1229,0x745), (1231,0x731), (1233,0x7383801b6), (1235,0x7380fa03d), (1237,0x7380f2039), (1239,0x1be0d705f02e016e0a3)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a303dbc1fe40f6f07f503dbc24fc0f6f094103dbc10040f6f051503dbc14bc0f6f05ab03dbc1c5c0f6f05f3042f41ce60f96073983bd81fb20e0b05450382c156c0e0b07b10382c14f40e0b000d0382c24a40e0b00090382c1fe40e0b07990382c00040e0b05790382c15ec0e0b05930382c24d40e0b07470382c25140e0b07cb0382c1ad40e0b093d0382c139c0e0b09410382c268c0e0b09390382c23940e0b08b30382c1fa40e0b091f0382c1ce40e0b072f04284139e094e04e782508139e0a2a04e783948139e0a6204e782998139e0fda04e784758139e09ce070583748137a0ab707b102adc23ec0ab7000902adc1e640ab705cf02adc15240ab7000102adc12840ab7090302adc13fc0ab7026902adc17b40ab705a102adc182c0ab7057902adc15ec0ab7093902adc24d40ab7074702adc25140ab707cb02adc1ad40ab709a302adc24f40ab7094102adc1b1c0ab7072102adc1dec0fd900ed8104803b612d200ed80768156e12b6055b82ad81c1612ba070582bc81c16042a070584bb81c160422070584b181c1611fe070582d181c160b4a070583d881c1609fe070584b881c16022a095482adc08540ab7097702adc08440ab7096302adc03b40ab7095b02adc23fc0ab7010902adc041c0ab7010502adc25c40ab7095502adc25640ab707b102adc13fc0ab7053d02ce4091607f6024583cc809160a92024582e8809160c66024580dd80916001202458444809160b9e024582e680916048a055b80d08156e0422055b81048156e0426055b81168156e055e055b84b18156e12d2055b84ad8156e0486055b83068156e0bfe055b83058156e0a0a055b83048156e0d3e055b84b98156e12ca055b84aa8156e12da055b84af8156e0cc6055b83308156e09ca055b816c8156e11f2055b82bc8156e1152055b84bc8156e12ba055b82f48156e0806055b804a8156e11da055b80538156e01fa055b80b98156e01f2055b80b48156e11ea055b80968156e0c8609668122c0fec048b07990122c1524048b05d10122c18cc048b01bb0122c0024048b08890122c1734048b02410122c076c048b01e50122c259c048b09590122c1544048b06430122c18fc048b09090122c1d7c048b024502adc1a840ae1024182e8809060b9a024181208156e0492055b84848156e07f2055b82728156e12d2055b81108156e043a055b84ae8156e12ce055b82a98190a09cb05d10272c173c09cb09510272c22540cc103fb82e880fee0a9203fb83ab80fee0eb2063281fcc242407f3000901fcc1fd407f3097901fcc089c07f3096701fcc18d40d9102af82e780abe0a9202af80d080abe035202af80d580abe037202af810880abe041202af810a80abe042602af811680abe12c602af84bb80abe12b602af82f680abe0a0a02af82f580abe11da02af827f80abe109202ae8116c084c045b095b0116c0854045b09770116c0824045b09690116c06e4045b05d10116c173c045b09090116c198c045b06610116c15e4045b08950116c2574045b022d04bc40abe12da02af84b980abe12aa02af816c80abe12b602af84b480abe0ba202af82e780abe048602af814b80abe0c6a02af832580abe0c9a02af834e80abe12ce02af84af80abe12b202af833180abe00ba02af82bc80abe014602af84ae80abe01b202af80618035a052f0991014bc25b4052f0973014bc2554052f02d9014bc247c052f0933014bc2514052f06b5014bc098c052f093d014bc24ec052f0261014bc25ac052f06bf014bc2844052f04a1014bc09b4052f09b5014bc26dc052f0799014bc09ac052f0a2b014bc25a4052f0009014bc25d4052f0a4b014bc294c052f0a57014bc2934052f0a45014bc28f4052f0001014bc255c052f09c7014bc1fe4052f07f5014bc12ac052f04a7014bc1bac052f0901014bc1394052f055b014bc23dc052f005d014bc028c052f00d9014bc051c052f02af014bc106c052f00cf014bc035c052f013d014bc050c052f0417014bc0c84052f004d014bc0ee4052f0921014bc26e4052f0a31014bc26ec052f0a37014bc26fc052f0a2f014bc270c052f0a29014bc2724052f0a23014bc2734052f0a1b014bc2744052f0a15014bc2754052f0a0f014bc2764052f0a0b014bc2774052f0a07014bc2784052f098b014bc2794052f09f7014bc27a4052f09f3014bc27b4052f09ef014bc27c4052f09eb014bc27d4052f09e7014bc261c052f09e3014bc2814052f09df014bc2824052f09db014bc2834052f09d7014bc284c052f09d3014bc2864052f0a1d014bc273c052f0a21014bc2894052f0a17014bc272c052f0a27014bc1cf4052f09c5014bc28b4052f0a1f014bc2704052f0a35014bc26f4052f0a3f014bc0a5c07f30a3b01fcc0aac07f306d701fcc0fe407f703fb0382c0d3c0e0b09790382c25bc0e0b09710382c1f240e0b07210382c1b3c0e29055b84ad8156e0012055b82e88156e0a92055b80008156e12b2055b829e8156e0b7a055b83198156e0aea055b82b68156e1162055b82ad81c160b46070582be81d1a09cb09550272c24cc09cb09450272c1ad409cb093d0272c256c09cb09690272c174409cb05cf0272c152409cb04a70272c128409cb08eb0272c1ba409cb00a30272c13940e0b00fd0382c23dc0e0b053d0382c16f40e0b06330382c15c40e0b08b10382c22a40e0b08f50382c168c0e0b06610382c23e40e0b05790382c19f40e0b095d0382c25940e0b0095007c41bae0b9a06eb82a481bae12be06eb82f281bae0dd605e6826ec173409bb0549026ec06dc09bb01e5026ec078c09bb0705026ec256409bb095f026ec13740bcd05a782e88169e0b9e05a782e68169e121205a781168169e044a05a781108169e045205a784bc8169e12ce05a784b48169e12ca05a7831a8169e0c8205a783308169e0bfe05a78461817ea0457091f0115c258c045707f90115c1e64045705cf0115c1524045705050115c08ac0b4f084b02d3c21340b4f095d02d3c242c0b4f070502d3c17fc0b4f024902d3c08a412c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x55b82e78156e0002055b847d8156e0a7a055b82a28156e12b2055b80898156e020a055b80888156e12e2055b84ae8156e12aa055b83d88156e0ab606658382819960b4206658280819960dd20665849e81996128e066584a1819961262066584a281996126a06658347819960cca07b7844b81ede0e8e07b783e581ede0aa605ac8374c25b40dd309630374c25540dd3095d0374c25c40dd309290374c00240dd307f90374c1e640dd300010374c12840dd306c70374c1cd40dd307390374c1d1c0dd307c50374c1fa40dd307ed0374c235c0dd308e10374c23940dd306db0374c1ba40f6f097903dbc25cc0f6f093903dbc0fd40f6f085103dbc22d40f6f089703dbc1e340f6f093503dbc25140f6f) (ReplayFast.packedGroup 2 0x21fe133e0a38843ec26cc13610879843c826b210f7087b04d44213e10fa09a48425c21fc134107b78440826720e0b088304cc41ba6110a09928332c221c131104ad84c0825fa04bf097d04bd4000e000604ac8012c097c0049055b80068156e11fe055b80048156e0ba2))))
def a2 : List (Nat × Nat) := [(1,0xa2049022810c084), (18,0x204022009002800c004), (118,0x7c02f014609403c010407a021), (277,0x39c14007c03b419a0c105e028c10007802080c0058020), (278,0x1f00a303c010407e03d), (288,0xa003f41f00d706282f01700a304001e008a04101e00e0060020), (290,0x2800f806b83141780b805182501000780228104060020), (303,0x75623d), (331,0x1fa0f807803b41980c105e02e01600a304802000f003e01d00e0060024010007002800c), (343,0x2800f8058028c10007802080f4060020), (508,0x3f81f00c105181e008203f), (509,0xd506282f01700a3), (598,0x77e23f), (622,0xe703e01920ad05181e0082039), (626,0x1fe0fd062830417c0bc05d828c08a041), (627,0xe106f037019e0c5051828013e09804882300c0010), (685,0xfd07c02f014609d04a81e0082021), (723,0xf806082f015a0a303c010407e01f), (818,0x81e251), (884,0x8be25f), (885,0x7c032418a0b8058028c0f0028), (898,0x90e269), (924,0x7083701ae0d0064828013e060), (987,0x93626d), (1061,0x95e26f), (1063,0x986275), (1084,0x9d627b), (1085,0x9ae277), (1086,0x9fe281), (1087,0xe36267)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6970397c25940e5f01490397c17a412c5022780048089e0f32022780dd82222031708ff00c5c0024031705d100c5c17340317000100c5c156c0317018b0113c25c4044f01090113c043c044f01130113c0454044f095d0113c256c044f09590113c2554044f02270397c0ae40e5f07b30397c1ed40e5f07470397c25b40e5f054f0397c1cbc0ec7077f03b1c1d7c0ec7096b03b1c09840ec706b503b1c24c40ec7094503b1c191c0ec7064503b1c1a3c1269072f83cc81cbe0942072f839781d8e0ae60763849881d8e09b20763835a81d8e0d8e093c815cc25640573095b015cc002405730001015cc1674057305a3015cc140405730579015cc25b405730935015cc2514057306b5015cc24ec0573093d015cc09840573096b015cc1364057306bf015cc1d1c0573054f015cc1dfc0ae5022784ad8089e0f4e02ca80c5c156c031708ff00c5c1e64031704a100c5c246c0317022700c5c25740317010700c5c04140317010300c5c03ec0317095500c5c25640317095b00c5c1ec4031705a300c5c16740317050100c5c13fc0317096d00c5c258c0317018b015cc1bec0573078b015cc15f405730935015cc2514057306b5015cc24f405730981015cc1b1c0573078303f64062e12b2018b848d8062e0f02018b815c8062e0fda018b83f28062e0fb6018b84968062e11c2018b84728062e12f2018b84b98062e1272018b81fa8062e03160763839781d8e1262076384b381d8e1346076380ed81d8e127e0763812381d8e058a0763820081d8e084a04168397c00240e5f05d10397c15240e5f00010397c191c0e5f06330397c15c40e5f08770397c15440e8d02b984ac80ae60e6a02b9829580ae612d602b982b680ae604c202b9832380ae6126206b48113c246c044f055b0113c23fc044f00090113c0004044f02b90113c089c0e5f07a90397c1ec40e5f07bf0397c25ec0e5f07470397c256c0e5f010b0397c04340e5f09590397c25540e5f07810397c153c0e5f072f03f34089e05720227848d8089e0ab60227847f8089e094e022782508089e044e076384aa81d8e02220763808681d8e12b2076384ad81d8e0f02076382d181d8e0ec607cf82bc81f3e0ae207cf82b981f3e126a07cf832681f3e0ca207cf847581f3e128a07cf849c81f3e09c207cf835a81f3e134607cf849e81f3e128207cf837281f3e0f9e07ec8113c0ae4044f091b0113c156c044f08ff0113c0024044f00010113c089c0fa3010b03e8c256c0fa3059d03e8c168c0fa3050103e8c15e40fa3096d03e8c24d40fa3094503e8c1ad40fa3093b03e8c24f40fa3026103e8c25ac0fa306bf03e8c1cd40fa3073903a34089e12b2022783c08089e0ec6022784be8089e044e095e83b1c00240ec7000103b1c153c0ec7054d03b1c1d1c0ec7093103b1c0be40ec7087703b1c1ad40ec7076303e8c24ec0fa306bf03e8c1b040fa3096b03e8c098412d9022784ac8089e1236022783978089e0ae2022782b98089e0fda022783f28089e0c9a0227826c8089e0fa2022783e78089e125a022784708089e12d602278113825e20f03000903c0c00040f03078104a1c1df40e8d072f84ac81cbe11fa072f848d81cbe0ba2072f82a481cbe0e6a072f83978250e12d6094384b68250e04c20943835a8250e1262094384a28250e0c8e0943849a8250e0c66094382b88250e0d1e0943843b8250e0fc20942815cc156c057308ff015cc1e84057302cb015cc042c0573010d015cc2564057302b904aa40b2e12b602cb82bd8168a057308f7015cc1f14057306fb015cc23f40573091b015cc0ae40597097d0165c257c059702cb04bfc260412ff093d04bfc1ad412ff093104bfc251412ff064704bfc24d412ff068f04a140b2e057202cb83d080b2e0f8a02cb847e80b2e123602cb83f680b2e0fd202cb83c180b2e125a02cb846b80b2e11c202cb847280b2e12d602cb84bc80b2e12e602cb849c80b2e031e02cb811380b2e0a2a02cb82d780b2e0b5202cb82bf80b2e121202cb849a80b2e128a02cb84d180b2e127e02cb820080b2e059609468113c25cc044f018f0113c24e4044f09410113c25bc044f09a30113c1004044f02cb0113c24bc044f022704a3425f611ee097d8328825f609ae057484a3c078c128f03d504a3c091c128f0425020a40ae60f4202b983e280ae60df602b9848d80ae60f3202b982e680ae60a9202b9825080ae60a9a02b9849880ae612ce02b9835a80ae603b602b9849e80ae6130202b983f680ae60fd202b983c180ae60ace02b982b280ae6125a02b9846b80ae611c202b9847280ae612d602b9836380ae612f202b984b980ae6127202b9811380ae6134602b9849f80ae6128202b9820080ae6059602b9815c8251e048e094782128251e082a0947848e8251e07aa094782f18257a0ab708ff02adc00240ab7000102adc03040ab7062502adc00340ab7055b04a3c256c128f010f04a3c042c128f010304a3c0434128f097104a3c2564128f095d04a3c2554128f054104a3c251c12fb06b504bec24f412fb097b04bec25f412ff074704bfc1e8412ff098104bfc1fb412ff056104bf426060f3209818250826060e6a0981839781b1a12ff07a104bfc150412ff097b04bfc1ad412ff093d04bfc003412ff092904bfc1e6412ff04a104bfc1fb412ff07e904bfc1e0c12ff056904bfc239412ff06c704bfc24e412ff09a304bfc250412ff051504bfc14cc12ff05af04bfc1c4412ff0791045a425f612f6097d83cc825f60942097d83be825f60a9e097d82b7825f609b2097d8363825f60f5a097d839781fb212f7000904bdc000412f707cb04bdc1f140e8d094780048251e0ba2094782e68251e0002094784988251e128a094782438251e126a094783478251e0c8a094784a18251e0ece094783e281d1a1287000904a1c0004128705ad04a1c16a41287057f04a1c1d1c1287077d04a1c15bc1287052904a1c1fb4128707bf03f3424de14c20a5e8461c263c14b5088784c88295a110b099505284220e132e0a488440c266c1485) (ReplayFast.packedGroup 3 0x72f80c581cbe12ee072f847f81cbe0ba2072f82a481cbe1236072f824981cbe0212072f808981cbe022a072f84ac81cbe0e5e076383a881d8e0ea60763849e81d8e0c660763835a81d8e0c8e09308397c25540e5f095d0397c256c0e5f09170397c25dc0e5f00090397c17440e5f05cf0397c15240e5f00010397c1d1c0e5f07bd0397c089c0e5f054f0397c14040e5f06330397c16940e5f01b70397c19340e5f06470397c23e40e5f05790397c24e40e5f09310397c259c0e5f09690397c268c0e5f06b50397c08740e5f01950397c25040e5f093d0397c14540e5f07d50397c1c7c0e5f070d0397c16a40e5f05310397c241c0e5f02470397c09740e5f01f30397c07dc0e5f04470397c25e40e5f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x92d007dc1c8401f706cf007dc257c01f70959007dc23fc01f707f5007dc1e6401f70955007dc136401f70573007dc1bb401f7054f007dc247401f7095d007dc20bc01f700fb03b1c236c0ec7086b03b1c25e40ec7052d03b1c14bc0ec704ff03b1c23bc0ec7051703b1c258c0ec7096503b1c061c0ec7040f03b1c04b40ec7024703b1c096402d1) (ReplayFast.packedGroup 0 0x1f7))))
def a3 : List (Nat × Nat) := [(125,0x2020f807083601ae0cf06483001500a304e82500f004f024010407803801b8084030010), (197,0x7e83e01780a303c0104078021), (275,0xfc07c03d41a80a3), (348,0x7c03701b40bc051828013e09404881e0038018), (357,0x1f00dc06d82f01460a004f82500f001c), (685,0x7e83e01780a304a81e0082021), (919,0x7c03741b40bc05182500f006102080f004201c), (960,0xe106d0364146099), (1088,0xe5e26b), (1089,0xe86271), (1090,0xeae273), (1091,0xed6279), (1121,0xefe27d), (1179,0xf2627f), (1187,0x780300100071037014009204101f00f0060029), (1213,0xe106f835014609f), (1214,0x1520a004c8258128091), (1216,0x1c20d40688314146091)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9710232c257408cb09550232c1e0408cb097b0232c153c08cb056f0232c136408cb04d70232c257c08cb02930232c145408cb05130232c250408cb096f0232c119409b7052903f34119612ca046580c08119612ba046584bd811960526046584778119603c604658000811960012046583a3811960ba2046582e681196125a046582328136e127a04db835a8136e125e04db84988136e128a04db81118136e025a04db84998136e126a04db84a58136e0d1e04db81238136e0c8a04db812c8136e111604db80b48136e081e09788232c257408cb097b0232c1e6408cb00010232c12ac08cb04a10232c19e408cb02b90232c268c08cb09390232c1a8c08cb08df0232c16b408cb06b70232c23e408cb095102c140ae6125e02b9849880ae6128a02b9849980ae6129a09348149c0004052704ab0149c16bc052705a90149c23e40527058b02c14034e0c4a00d380608034e11fe00d384ba8034e12ae00d380048034e0ff200d383fa8034e0f3200d380008034e095600d382508034e11ee00d380f28034e022600d380828034e022200d380858034e12e200d384ae8034e12aa00d384ad8034e0a8a00d383a38034e12f600d3817d8034e09b600d3835a8034e127a00d381318034e130200d3815c8034e122e00d382ca8034e0b3600d383d78034e12da00d383638034e04c200d383bd8034e0fce00d384968034e08ca00d3849c8034e134600d3849f8034e128200d3828a8034e0d9e00d382d78034e0b5600d382998034e0a6200d3847a8034e121200d384758034e120e00d381238034e049e00d3806980a4e066a0293819c80a4e05ee029381498139e0dae04e7838b8139e124204e784348139e118204e782f98217a08cb092d0232c255408cb09770232c23fc08cb023d0232c1acc08cb08e70232c237c08cb05310232c25cc08cb09790232c1adc08cb05150232c0fc408cb04470232c25bc08cb04550232c0b1408cb04010232c1194082d02b9849e80ae6130202b984bd80ae60fea02b983cc80ae60b9a02b982a480ae6094e02b9825080ae6057204e783f48139e0e7204e782808139e09ce052b84a0814ae1292052b849c814ae0d66052b8473814ae0a5a052b8475814ae09be052b8480814ae0bca052b848e820c209b70931026dc251409b70553026dc24d409b7068f026dc15e40b5902b983cc80ae6094202b984c080ae60e7206c68055c062c015708ff0055c0024015705d10055c1524015700010055c15cc0157052b0055c1d1c015702270055c18cc015700ab015cc23dc05730113015cc041405730111015cc042c0573063b015cc25c40573095d015cc25540573095b015cc167405730935015cc140405730945015cc25b4057304db035a402ae0ae600ab8295802ae031600ab847f802ae12b200ab831e802ae12ba00ab805580ae611f602b9808780ae6021a02b984b880ae60bc209548055c0004015700090055c15cc0157052b0055c1d1c015705490055c17440157018b0055c089c015706330055c25640157064d0055c24e4015706470055c24c4015709a30055c25040157063d0055c2574015707d50055c1ad40157093d0055c25dc015708ff0055c256c0157059d0055c0ae4015709550055c0454015709710055c02ac0cb70781032dc1c2c0fd9063d82a4818f60ba2063d80c5818f60ae6063d8295818f6044e063d8319818f612ee063d847f818f60212063d8083818f60206063d84aa818f612b6063d82ce818f60a0200aa8295c062c0a5709770295c23fc0a5705d10295c15240a5706390295c1ad40a57092f0295c24c40a5709450295c24cc0a5709350295c08740a57063b0295c076c0a57094b0295c25640a5706470295c18cc0a57074d0295c15c40a57056d0295c15340a57095d0295c04240a5701070295c040c0a5709710295c25540a57095b0295c16740a5704d70295c23b40a5705010295c13fc0a57052b031ec257c0c7b096d031ec258c0c7b07e5031ec061c0c7b011f031ec0fdc0c7b092d031ec091c0c7b025700a9418ee11fe063b8082818ee0216063b84ae818ee12b6063b82bc8168a0c73093b031cc24f40c7306c1031cc1afc0c73096d031cc098412d5057380c5815ce11fe057382e8815ce0a92057382b9818e611f606398087818e6021606398081818e6021a063984b8818e612b2063984ae818e612aa063982f0818e60ea2063983a9818e6127a06398319818e60d6a06398323824c20bc3000902f0c17440bc3054902f0c00040bc304ab02f0c1d1c0bc3022702f0c25ec0bc3054f02f0c18cc0bc3064d02f0c191c0bc3093902f0c24c40bc309a302f0c25040bc3051502f0c16a40bc305af02f0c23e40bc3058b02c1415ce0316057384bb815ce11fe05738004815ce0ba2057382a4815ce0002057384ad815ce0e5e057384b8815ce0f56057383d7815ce0e8e05738113815ce12da05738319815ce01560573847b815ce020a05738088815ce12ba057384aa815ce12f60573826d815ce0d6a05738497815ce1262057384a2815ce0c760573831e815ce126a057382bc816b209b7097b026dc06dc09b702fb026dc1e6409b704a1026dc24f409b70261026dc1b1c09b70981026dc1dec09b707e7026dc1abc09b70939026dc252409b70941026dc145409b706cf026dc03ec09b7065b026dc154c09b70779026dc18e40b5100fb826d803ee0dda00fb82f0814ba015701b70055c0004015700090055c1d1c015702fb0055c25b4015709710055c23fc015707f50055c1e64015704a10055c2564015707810055c1934015706470055c1944015709390055c24c4015709670055c268c015706b50055c24fc015709410055c24f4015702610055c1f1c015706c70055c1b3c015707210055c1f9c0157092d0055c03ec015701070055c02ac0ae702c702b9c25740ae7054f02b9c1de40ae7092502b9c223c0ae708db02b9c22fc0ae7097302b9c16b40ae705a902b9c0fc40ae7057902b9c14640ae7096902b9c25940ae7021d02b9c10140ae7024702b9c1094082d) (ReplayFast.packedGroup 3 0x92d0119c0434046709550119c043c046709710119c25dc046708ff0119c1e64046704a10119c24d4046709690119c2514046706b50119c268c0467093d0119c24e4046706c70119c08cc08cb023d0232c1acc08cb08e70232c237c08cb052d0232c14bc08cb09730232c25e408cb05030232c23bc08cb05130232c111c08cb04010232c258c08cb09650232c052408cb03f30232c117c02d500d3837d8034e12f600d3847e8034e0eee00d383cf8034e0b5a00d384b68034e04c200d3835a8034e126200d384a28034e0d1e09348055c062c015708ff0055c0024015700010055c02ac01a706250069c034c08cb09590232c14f408cb05410232c256c08cb07470232c043c08cb01030232c043408cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8fd0119c23fc046702330232c260408cb093d0232c1ad408cb09310232c251408cb09350232c15fc08cb068f02d6408ce11fe023384b5808ce021e023384b8808ce01a60233837d808ce12f602338085808ce12b20233847e808ce0fda023383f4808ce0ad202338119811960afe046582d6811960d4604658347811961272046584988268a0467) (ReplayFast.packedGroup 0 0x46706fb0119c043c046709710119c25ec0467010d0119c25540467))))
def a4 : List (Nat × Nat) := [(85,0x7c03681780a303c0104078021), (105,0x1f00e106e836c1460a004f82580f0049), (125,0x3601a00c906302e41520a00488238090010), (281,0x7381f80f806d832014609f04b02540f004f02080f004201d), (329,0xde06d028c14009f04e025811c01e), (348,0x6dc18a045), (796,0x1c507c0354146078)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1110089c1f14022707710089c25c40227010f0089c044c0317095b00c5c0b2c0317053d04ac4044601a601118055804460316011184bb8044611fe0111811980446090e0111826d8044612b2011180f28044602260111808880b16021602c584b880b1612aa02c584ad80b160a2a02c5839a80b160a2602c583d180b16128202c584b780b160fd202c584b280b16059602c582d080b16125a02c5831280b1611da02c5828080b1609fe02c5829180b1612da02c584b180b1607ee02c580bf80b16048e02c5835a80b16134602c5849e80b16127202c5837580b1611ce02c5808f80b1612e602c580a980b16058a04e782028139e084604168123c05fc048f092f0123c24c4048f09450123c088c048f09330123c24d4048f01490123c252c048f01550123c095c048d04db82438136e01a604db84868136e031604db80558136e0df604db81138136e0e7a04db847f8136e0fea04db83cc8136e094e04db82508136e09b604e784b88139e0f0604e782838139e021a04e784aa8139e0a2a04e7839a8139e09b204e782738143607a6050d83f6814360dde050d815c814360f3e06768283c256c0a0f053d0283c1e8c059504e7835a8139e127a04e784b88139e0f0604e784868139e0fea04e783cc8139e094e04e7828a8139e0e6a04e7826c8139e128204e781e98139e0fce04e784d18139e0dda04e7849c8139e123a04e783268139e0d6604e784738139e0dd604e78480820ba09b705d1026dc152409b7010f026dc045409b7095b026dc255409b7053d026dc145409b70633026dc250409b7064d026dc191c09b70939026dc24c41345048780558121e01a6048781198121e11fa048780c58121e0df6048781138121e0e7a048784bb8121e11fe048782e88121e0a92048780008121e094e048782d78121e0b560487847a8121e1212048782ae8121e0aae048784988121e12ce0487835a8121e03b60487849d8121e127a0487835e8121e12da048782438136e12e204db82498136e021e04db808a8136e12b604db84aa8136e0a7a04db83198136e0b4a04db83268136e0ca204db84768136e09fe04db84af8136e12c604db808f8136e030e04db81fb8136e048e04db812b8054a090f06b50243c24f4090f093b0243c1af4090f08ff0243c12ac090f04a10243c1e0c090f04650243c1e8c090f095b0243c0434090f09550243c1cd4090f04d90243c14cc090f052f0243c23b4090f050d0283411961236046583f6811960fd604658390811960d46046584a081196127209a28119c23fc0467057b0119c1ddc0467095b0119c043c0467010b0119c0434046709710119c2564046709550119c1e0c0467073503f64034e031600d380558034e0df600d381138034e12ee00d3847f8034e0f3200d382e88034e0a9200d382508034e12d600d381198034e128200d3826d8034e12ba00d383e98034e08ca00d384ad8034e021e00d380858034e021a00d384b88034e12b200d384aa8034e0e5200d3828a8034e01a6048783198121e0c9a048783238121e1262048784b38121e0d6a0487849e8121e0d8e048783cf8121e0fda048783f48121e0ace048782b58121e125a048782d78121e0b52048782998121e0a5e0487847c8121e0afe048782818121e120e048782738258a01a709710069c257401a706fb0069c030401a705250069c034c090f079f0243c121c0a53096d0294c09840d69052583128149612aa052584b88149612ba0525839e814960012052583fa814960ba2052582e6814960fda052583f4814960ad2052582b081496125a05258299814960a5e052582d7814960b5205258483814960a1a052583598149611f2052582bf8149612c6052582738149612ce0525831f814960d2a08908273c25a409cf09090273c076c09cf01950273c091c09cf025d0273c07cc09cf01f70273c111c09cf01490273c25e409cf069704b2411960466046584a0811960156046584b58119609b6046584ae811960fa60465839e811960df60465847f8119608ca04e7829e8139e12b204e780898139e022204e784b88139e12aa04e783d18139e0e5204e783f68139e122a0784826dc062c09b700ab026dc1bec09b70227026dc23fc09b705d1026dc152409b70109026dc041c09b70105026dc040c09b70971026dc255409b70959026dc256c09b707a3026dc14f409b7059d026dc18cc09b70501026dc191c09b7096d026dc24c409b70261035a408ce031602338055808ce0df602338113808ce0ba2023382a4808ce046604db84ae8136e020a04db80818136e12b204db84ad8136e0a7a04db83198136e0c9a04db83238136e127204db84988268a0467096b0119c02ac0467073d0119c1bec046708ff0119c23f404670233026dc23ec09b7057b026dc119409b7053d026dc256409b70113026dc044409b70971026dc255409b7097b026dc1e8c09b705a1026dc140409b7096d026dc098409b706b5026dc24c409b70945026dc24d409b7068f026dc16ac09b70525026dc1fb409b7091503c24119611f6046580c58119601560465837d81196044e0465847f811960ba2046582a4811960c6604658165811960f46046583d28119612e2046584b6811960226046581308119612b20465835a811960c8e09308119c062c046700ab0119c1bec046702270119c1744046705490119c256c0467010b0119c2564046702330232c18cc08cb064d0232c191c08cb09390232c24c4134502338055808ce0df6023384ad808ce021e023384b8808ce12f602338086808ce12aa02338085808ce12b20233847e808ce12d6023380c5808ce044e0233847f808ce0ff2023383fa808ce08ca02338069808ce046604db84b78136e0e5204db828a8136e0fda04db83f48136e0b5e04db82d48136e0ad204db83c78136e0a5e04db83898136e124204db84348136e118204db82f98217a08cb00c10232c1bec08cb097b0232c1e6408cb04a10232c158408cb04870232c1ad408cb09a30232c24f408cb09390232c260408cb06c70232c1e7c12c1) (ReplayFast.packedGroup 3 0x9690076c08b401db01a10076c02ac01db00090076c174401db05cf0076c000401db05790076c197c01db06630076c249c01db08970076c225401db067f0076c1a4c01db07470076c25e401db09390076c259401db09490076c24fc01db09410076c103c01db00d30076c25c401db048f0076c0d9c01db04750076c120c01db02430076c241c01db018103754034e123600d382da8034e0f6200d3839081ce2015700ab0069c085401a700ed0069c156c12ed00ab847f802ae015600d38069804160222010584ae8041602120105808380416020a011380818044e12e2011384aa8044e12b2011384ad8044e0f060113839a8044e0a7a011383d18044e0fda011383c58168a022300ab0088c23fc0223))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x105849980416128a0105835a804160c720105849e804160d8e010581098041612b6010582e7804160a9201058483804160bda010583758041609fe010580c68255201db04a10076c1e6401db02110076c258c01db05050076c082401db09330076c251401db06b50076c18e401db093d0076c1b1c01db02130076c256c01db02150076c25dc01db) (ReplayFast.packedGroup 0 0x1058250804160f32010581088041612c601058282804160412))))
def a5 : List (Nat × Nat) := [(85,0x1f00bc05181e0082021), (105,0x3f41c20d7067832413e09d), (118,0x7c02f01700a304f81e008203d), (130,0x7c02f01700a303c010407a031), (291,0x36e0ac04001b008203c01c00bc05a00c), (562,0x1b607083781b80d806482fc140041), (643,0x1f00e106d82f01460a004f82640f001c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1050119c25c4046708f90119c24cc046709450119c1ad40467093d0119c24ec046702110119c258c046705050119c25b40467022d0119c0684046700ab0119c173c046705490119c0da4046709530119c0b0c046701110119c241c0467018b0119c03d4046700fd0119c094c046702430119c1254046709730119c183c046705f10119c2554046700a70119c23b40bd1018b804f8062e012e018b84b28062e0c0209548088c0824022309690088c084c0223095b0088c15e40223095d0088c0da4022308f90088c0854022309770088c0844022309630088c08b4022301a10088c02ac022305cf0088c1524022305ed0088c17ac022304ff0088c2124022309550088c25cc022301930088c025c022304950088c090c02230253007a4042601da0109800080426001201098104804261266010984a2804260d6a0109831c8042612d20109810a8042612ee010981098042612b601098089804260e8e01098250804260f32010981088042612c60109828280426127a0109836380426127601098116804260156010984a08042612de010984d18042612720109811b804260d3a0109811c804260cf60109834f804260cfa0109834080426048a010984b3804260dd6010984b28042612f20109812c80426025a0109804f80426081e01688082c0004020b00090082c0824020b09330082c2514020b06b50082c18e4020b09690082c0854020b09770082c084c020b095b0082c044c020b07470082c1284020b07990082c0844020b09630082c1414020b093d0082c1b1c020b077b0082c1ec4020b091b0082c08b4020b01a10082c02ac020b05cf0082c1524020b07210082c1f1c020b07ef0082c2584020b04650082c24b4020b08e10082c235c020b09390082c1644020b05c10082c25cc020b09790082c2524020b05ed0082c17a4020b09550082c24fc020b09070082c247c020b02d30082c1004020b02430082c1094082d00ed8000803b6001200ed8104803b6126600ed84a2803b60d6a00ed831c803b612d200ed810a803b612ee00ed8109803b612b600ed8089803b60e8e00ed817d803b6094200ed83cc803b6042200ed84b1803b60a0a00ed849e803b60d8e00ed82e8803b60b9e00ed82a4803b6020a00ed82ca803b60b2600ed82c7803b60bda00ed8076804260cc20109834f804261272010984a480426127e010984a0804260212011183bd804460f8e04648076c085401db09770076c084401db09630076c173c01db05490076c084c01db095b0076c041401db05930076c17a401db08490076c25cc01db058f0076c165401db08f90076c189401db00ed0088c25740223053d0088c2564022300010088c0024022302090088c24cc022309450088c1ad4022306390088c25a4022301130088c1d1c022304a10088c1e64022305050088c24f4022306c70088c08b4022300ab0088c249c022308950088c19740223011100c5c229c0317097900c5c246c0317077b00c5c1fac0317048d00c5c2464031709af00c5c1f1c0317096700c5c25bc031700c300c5c1004031700f700c5c11f408e90105831280416020a018b80068062e0002018b80048062e0412018b84998062e128a018b835a8062e0c72018b84b48062e042a018b84bb8062e0426018b84ad8062e0226018b83a38062e0942018b83cc8062e0422018b84b18062e0a0a018b849e8062e0d8e018b81168062e0356018b80d48062e0342018b80558062e0ba2018b82e78062e0cbe018b83318062e0222018b848d8062e0f62018b83bd8062e0316023384a0808ce13460233849c808ce11ca0233811c808ce0d420233834f808ce0fca02338459808ce0b420233839a808ce0e660233847680a5a0317077b00c5c1ec40317091b00c5c173c0317054900c5c1f1c0317072100c5c1194031707ef00c5c1664031708a702f4404460412011184b480446042a011184bb80446112a011184bc804460c4a011180828044601da011184ae80446000201118004804461266011184a2804460d6a0111831c804460426011184ad804460226011183a38044605f6011180558044612e2011180888062e06d6018b849c8062e020e018b849f82522022705d10089c173c022708970089c15f40cbd0111831280446020a011181088044612c601118282804460426011184ad80446042a011184bb804460412011184b480446045a011180d5804460352011180d0804460156011182e8804460b9e011182a4804460472011180888044e0cc60113834f8044e0bda011382f58044e11da0113827f8044e109202968088c08e4022306250088c03b40223095d0088c0034022302090088c24cc022309450088c1ad40223093d0088c24ec022302130088c256c022302150088c25dc022309690088c0844022309630088c08b4022300ab0088c173c022305490088c23e4022305950088c164c022305ed0088c1acc0223069f0088c182c0223060d0088c17fc022308b90088c1394022309550088c25cc022309650088c249c022309790088c02540223036b0088c100c022300f50088c11f408e9010984b8804260c4a010980828042601da010984ae804260426010984ad804260a7a010984ac80426001a01098104804261266010984a2804260d6a0109849e8042612760109810a8042612ee010984b4804260422010984b180426045a010980d0804260156010982e8804260b9e010981b48042612a601098083804260cc20109832f8042611f2010982ca80426116a0109845c804261092010984968042611d201098121804260d22010981298042612ce01098061803da020f02110083c258c020f05050083c25b4020f09710083c0b0c020f02090083c24cc020f09450083c1ad4020f093b0083c24f4020f026b0083c098c020f02150083c25dc020f09690083c08b4020f01a10083c25d4020f09570083c00ac020f09270083c2254020f09790083c123c020f02430083c0e0c020f04830083c0df4020f04750083c0d3c020f040b0083c101c020f02f70083c0e8c0731) (ReplayFast.packedGroup 3 0x96d0084c084c0213095b0084c0854021309770084c02ac021305d10084c173c021305490084c17b4021305eb0084c0abc021308ed0084c13fc021308a90084c21240213024d0084c2554021306330084c25cc021302d90084c028c0213064d0084c192c021309590084c017412bd01058104804161266010584a2804160422010584b1804160a0a010581098041612b60105810a8041612ee01058116804160356010580d480416034201058055804160b9e010582a480416020a0109849f8042613460109849c80426046e0109834e8042604720109834f804260bda010982f58042611da0109827f80426109202968082c0824020b09690082c084c020b095b0082c15e4020b095d0082c0424020b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2338108808ce12c602338282808ce12da02338055808ce0a920233811b808ce047202338084808ce0d6202338355808ce0c1602338306808ce0bfe02338319808ce048a023384aa808ce12e6023384b2808ce115602338126808ce05b20233804a808ce0b3a023384768029a021302390084c08dc021300ed0084c0844021309630084c14140213) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x23384ad808ce0af2023384ae808ce01da02338000808ce001202338499808ce128a0233835a808ce0c720233810a808ce12ee02338089808ce0e8e0233849e808ce1276) (ReplayFast.packedGroup 0 0x8ce0412023382e7808ce0ba2023384b4808ce020a02338330808ce0426))))))
def a6 : List (Nat × Nat) := [(118,0x3e01780a304a81e008203d), (130,0x7c02fc1780a304d81e008203d), (131,0xfb07c03801800a303c01780ac04f02080f4060020), (132,0xfb07c03041780b005181e008203d), (136,0x3e01800bc058028c136078030813c08203d), (137,0x3f41b60bc05d828c13a03a), (197,0x7c02c415a0a303c013c03e00f), (281,0x7c03041780a304d81e008203d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2338493808ce0ff2023383fa808ce1232023383ad808ce0f8e0233811980af612de02bd824680af6081e02bd84b980af610b602bd815780af60fca02bd8456821c2055f07990157c1284055f072d0157c1ccc0d8d00e384ae8038e12aa00e3804a8038e057600e384b88038e125200e384bc8038e0f3200e382508038e122e00e3807180abe123202af83ad80abe046602af83f280abe091a02af84b980abe0e5a02af839981b1a01c709170071c255401c709710071c257401c702af0071c1fa401c700e3015ec0cec057b0913015ec03d4057b00fd005340aee12f202bb824780aee06d602328157c25d4055f02fb0157c255c055f02f70157c0d7c055f09170157c1e64055f04a10157c25c4055f035d0157c1fac055f09110157c1dec0d8d024384ad8090e12ce024380ed8090e12f2024384938090e01da024380558090e0012024383fc8090e0ba2024382a48090e0002024382508090e12ee024384508090e044e024382458090e05fa024383c48090e0eea024383198090e0182024382a58090e0316024381248090e049a024381288090e048602af84aa80abe012a02af814480abe01ca02af805380abe06b202af848980abe0fd209708144c173c051305490144c23b4051300810144c17b412c5024384bc8090e12ee024382458090e12ce024380ed8090e0316024381248090e08c2024381c18090e04b60243812a8090e04a2024384ad8090e12ea024384ab8090e11e20243811c8090e025a0243812180a2601960289817b80a26060e0289814b80a2612e2028981b580a2606b20289808380a2606fe0289807280a2608aa028981be80a2608060289820780a2605520289848980a26051202e0814bc246c052f098103f44090e1202024380e58090e038a024380cd8090e033e0243821e8090e0286024380a08090e08ae0243817b8090e0066024381d48090e0522024381ad8090e060a0278811cc173404730549011cc257c047304d702f34062e0b9a018b82a48062e0306018b80c08062e12aa018b84af8062e09ae05e68084c259c021301db0084c1ad4021306390084c24f4021309790084c2424021309270084c03b4021300ab0084c0024021307f90084c1744021305490084c23ec0213010900c5c25dc031708a100c5c089c0317048b00c5c1e240317077500c5c18cc031705a100c5c03040317053d00c5c2564031700c300c5c062c04730249011cc05fc04730183011cc258c047304ff04aa4062e12b2018b84bb8062e12ce018b80ed8062e0d6a018b849e8062e1276018b84848062e049e018b812d8062e08c2018b806b8062e01aa018b848a8062e051e018b84b58062e0d7a018b83758062e08ca018b84b68062e025a018b84b88062e0396018b81aa8062e033e04568084c23ec021309790084c249c021300ed0084c02ac021300090084c0004021308970084c1d1c021301050084c062c021302330084c123c02130109011cc25c4047308ed011cc1ec40b41023380ed808ce12f2023383cc808ce094202338124808ce04aa02338083808ce124202338201808ce081e023384b9808ce12de02338116808ce0d8e02338375808ce0e4602338480808ce025a02338437808ce10e20233848e808ce1092023380a0808ce023e09628116c211c045b071d04384062e11f6018b83cc8062e0942018b848c8062e06d6018b84b88062e0f62018b82d08062e0fd6018b83f48062e0ef6018b838581b1a021309290084c23ec021307990084c12ac021304a10084c123c0213048d0084c25c4021309730084c1ec4021305a30084c16840213000d0084c22cc021308490084c1c44021305090084c1b1c021307350084c1dec0fc90107823a8041e090602488082c173c020b05490082c05fc020b01850082c258c020b09730082c21240bd500ed82e8803b60b9e00ed8104803b612d200ed8082803b60cbe00ed8331803b601da0107834f8042201db02110076c258c01db02130076c256c01db02150076c25dc01db00ed0083c0414020f02090083c173c020f05d10083c25a4020f065f0083c08cc020f04ff0083c2554020f08ed0083c2254020f09790083c249c020f00010083c0024020f09330083c2514020f06b50083c18e4020f01130083c1d1c020f04a10083c1e64020f05050083c24f4020f06c70083c25b4020f022d0083c0684020f00ab0083c24e4020f09490083c24fc020f09410083c041c0317090700c5c062c047302c70088408ce0b9e023382a4808ce0b3e02338456817a20317092d00c5c123c0317097100c5c1ec40317077b00c5c1c84031707c703f7404460486011181268044609060111805380446057a0111815d811d2020f02090083c25a4020f02150083c25dc020f05cf0083c1744020f01050083c197c020f08950083c25e4020f02130083c256c020f02110083c258c020f00ab0083c1524020f05ed0083c17ac020f04ff0083c247c020f08490083c2554020f09730083c0b4c020f01930083c1234020f04010083c0abc020f0425020b404160002010580048041604120105849980416128a0105835a804160c72010584b480416042a010584bb804160426010584ad804160226010583a3804160942010583cc804160422010584b1804160a0a0105849e804160d8e01058055804160ba2010582e7804160a920105847c804160af2010580828041e0cc2010781198041e1272010784a48041e127e010784a08041e020e011182f6804460bd6011180888062e0b2e018b82c88062e114e018b84b88062e0ef6018b839081f92020f02090083c25a4020f02150083c25dc020f08950083c25e4020f095d0083c24cc020f09450083c1ad4020f09390083c2524020f093f0083c0dc4020f09410083c0bec020f04a10083c1e64020f02110083c258c020f05050083c18e4020f093d0083c1b1c020f02130083c256c020f022d0083c0684020f09070083c062c020f0107011cc03d40473091b011cc1ec40473077b011cc1c84047307c7011cc094c047307ef011cc24b40485) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9670071c259401c7093b0071c24f401c702630071c18e401c701090071c090c01c708970071c041401c707470071c0aec01c709710071c08cc01c700e3015ec2604057b0297015ec1f9c057b07ad015ec1dec0d8d00e380558038e01da00e384938038e12ba00e380828038e057600e384b88038e12b600e380ed8038e12aa00e3804a8038e051200e3807180af6057a02c383f580b0e0fd202c383be80b0e0ef602c3848980b0e12b202c384b580b0e014e02c3806180b0e016a02c3802f80b0e01b200d6815ec1e64057b05d1015ec1524057b04a1015ec22ac057b07ad015ec18cc057b06c7015ec0304057b077b015ec0394057b07e7015ec03bc057b09130053408ce12e2023384bc808ce12ca) (ReplayFast.packedGroup 2 0x4261276010984a8824f201c709270071c03b401c700ab0071c002401c707990071c174401c705cf0071c000401c704a10071c24cc01c706630071c251401c709090071c1a7401c7067f0071c19ec01c706a10071c1a8c01c7067d0071c1a0401c706b50071c257401c7))))
def a7 : List (Nat × Nat) := [(113,0x3ec1f00c105e02ec1600a304d01e008203a), (118,0x1f00bc05181e008203d), (130,0xfd07c02f01600a303c010406202f), (131,0x7f02000fe07a037017808203e01e00e0060020), (132,0x1c506082ec08203b), (136,0x7f033c18009004001fc0f4050027810407c038018008002200c), (197,0xf805c02c014609903c010406202f), (278,0x8003f41e20ee0678334160070), (284,0x7c02e01600a304c82440f0028), (324,0x7c02f01600a303c007402200d), (331,0x10007083781b80d4062828c140091), (343,0x1e20e106a034418a0a3)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c3845e80b0e12e602c380c280b0e0bf609648122c173c048b05490122c247c048b03f30122c17ac12c501918000806460012019180848064601c6019183c8806461266019184a2806460d6a0191831c806460e8e0191849e8064612760191847c806460156019183cc806460ba2019182e7806460a920191825580646094201918356806460322024581658091612b6024582c2809160b6e024582dd809160b72024584ac8091612e2024584aa80916016a02458161809160a960245812280b660c6602d980c480b66037602d9844480b66115202d982f58258a059701910165c1ab4059701db0165c0424059709330165c2514059706b50165c18e4059700e30165c03b4059700ab0165c0024059707990165c1744059705cf0165c1524059705790165c163c059705c30165c1644059705bf0165c2574059706330165c25c4059709550165c0894059701bb0165c2224059708a90165c0b0c059702490165c17bc0597018904b1406460d5a01918084806461266019184a2806460d6a0191831c8064601c6019183c88064611f201918055806460012019183cc806460ba2019182a48064604a20191812980646032202cb82bc80b2e0b1e02cb82de80b2e0b8602cb84ae80b2e0c6602cb84ac80b2e12e202cb811280b2e018602cb80dd80b2e111202cb807b80b2e112a02cb81b5825e2032308f900c8c03b4032300ab00c8c0004032304ab00c8c256c0323058500c8c16dc032305b900c8c25640323095500c8c02d40323028900754022e0212008b80718022e0cba008b83c88022e11f2008b84938022e01da008b80558022e0d72008b83268022e0c96008b84ac8022e12be008b80c88022e0586008b804580b2e122e02cb816580b66049e02d9812880b6604a602d9823080b6605b202e182bc80b8612b602e1805a803a205b30917016cc246c05b30959016cc076c05b30109016cc24cc05b30945016cc1ad405b30639016cc24f405b3093b016cc03b405b300ab016cc257405b30225016cc030c05b300f7016cc0dac05b30979016cc139405b30977016cc1ef405b30457016cc1af405b301b3016cc25ac05b30063006b40b2e03b602cb807680b2e015602cb82e780b2e0a9202cb816580b660af202d982cb80b6612ba02d9811280b66049202d980c380b660bda09628165c245c0597091b0165c0424059709330165c2514059706b50165c18e40597093d0165c23e4059700010165c12ac059705850165c1eec059707b90165c0b640597070f0165c09a40597018704b14022e124e008b80848022e01c6008b83c88022e0cba008b80c88022e0586008b835c8022e0c96008b84af8022e0c9a008b84ac8022e0c4e008b83128022e1266008b84a28022e0d6a008b849e8022e1276008b847c8022e0b9e008b82e68022e0002008b82558022e0596008b84ad8022e0b0a008b805a8022e011602e1816c80b86030202e180c680b8612ca02e184aa80b860a2605fc816cc256c05b300b5016cc076c05b30109016cc24cc05b30945016cc1ad405b3093d016cc24ec05b300ed016cc02ac05b305cf016cc173405b30249016cc0fe405b30223016cc139405b30965016cc25dc05b305fd016cc146405b30359016cc144c05b3096f016cc03a405b30955016cc0b4405b300ef016cc017405b3028900514022e12b6008b81618022e1236008b80768022e0156008b81288022e084a008b80758022e01d2008b84768022e011602d9814480b6606b202d984b680b6612aa02d984bb80b66116602d9835e80b66112a02d9848f80b66108e02d9838480b6612d602d981eb80b660a2a05308165c076c059701090165c24cc059709450165c1ad40597093d0165c24ec059708f90165c03b4059700ab0165c173c059705cd0165c23ec059705790165c16740597095d0165c0894059700c30165c0b14059702490165c094c059702570165c03e4059700f70165c23bc0597036b0165c25e4059704e50165c25dc059702cb016cc255405b30095016cc17f412c902cb847680b2e09fe02cb828080b2e12c602cb84b680b2e07ee02cb808f8054a058b01870162c0634058b09630162c13fc12a902c3824980b0e091e02c384bb80b0e112a0978815dc12540577018f0124406460d72019183258064612be019183268064612b2019183128064603b60191800080646001201918084806461266019184a2806460d6a0191831c806460e8e0191849e8064611f201918076806460156019184b880646032202bb815d80b0e11f602c382bc80b0e0b3a02c384ae80b0e044a02c3806180b0e057a02c383f580b0e0fca02c3848c80b0e0f9202c3815780b0e01ee02c384bc80b0e12e602c3812980b0e091a02c380c780922057b0799015ec1284057b075b015ec1dec057b07e9015ec1c2c0d8d02bb84b880aee12b202bb847c80aee01da02bb805580aee000202bb825580aee12b602bb82c280aee016a02bb84bd80aee0fd602bb814b80aee122a02bb84aa80aee00ba02bb814480aee019e02bb8078803aa0323097100c8c2564032301db00c8c00040323000900c8c04240323093300c8c2514032306b500c8c18e40323074700c8c24f4032308f900c8c1e64032304a100c8c245c0323023300c8c090c032307e700c8c244c0323070700c8c2604032302af00c8c25b4032306c700c8c25540323097300c8c1c8403230191015dc01740577096f015dc0aec057b095b015ec02d4057b0083015ec03a4057b00ef005140aee122e02bb847c80aee0af202bb83d880aee12ba02bb84bb80aee044a02bb806180aee012e02bb824880aee07e202bb807c80aee08ba04548121c0004048700090121c24cc048709450121c1ad4048706390121c1d1c048708f90121c1fe4048704ab0121c1f2c048707c90121c1614048707b102c6408ce122e023384ac808ce0f3202338250808ce122a023383bd808ce12d602338363808ce00c6023383d7808ce12b60233805a808ce019e02338078803a2021301090119c1ad40467092f0119c252c1261) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5380ed8014e12ea005384ab8014e094e005380158014e0446005381248014e04960053812b8014e08c20053822a8014e08b2005381ac8014e06a2005381aa8014e03620053821a8014e12b60053817b8014e12da005380a98014e02ae005382bc8014e0a7a005382c98014e05fe005381808014e07460053835e8014e0072005380a68014e0296005384ae8014e12b2005384b58014e0732005380448014e004a005380618014e00be0053809b8014e012a0053813e8014a048301910120c022c048302c30120c1abc0483092d0120c076c048300010120c0024048301090120c038c048307910120c24cc048309450120c1ad4048306390120c1d1c0483093d0120c24ec0483065d0120c23e4048309270120c03b4048300ab0120c1744048305490120c1284048308a30120c090405b308e5016cc229405b308e3016cc25e405b303f9016cc094405b30971016cc18cc05b30973016cc030405b302cb016cc100c05b30107016cc246405b3036b016cc0d9c05b3095d016cc25bc05b30579016cc256c05b3054b016cc03ac05b3054f016cc0a2405b305a9016cc145412a902cb83fc80b2e0fea02cb82e780b2e0b9a02cb84b280b2e0bfa02cb82fd80b2e124202cb829082182058701090161c038c0587065d0161c0024058707f90161c1fd4058705cf0161c1734058702c30165c1634059701050165c238c059709650165c17f4059705fb0165c248405970521043040b0e0b9e02c382e680b0e11ba) (ReplayFast.packedGroup 0 0x5384b18014e12ee))))
def a8 : List (Nat × Nat) := [(41,0x1f80f806282ec1580a304d825410007a03c01b00c205602a011408203c01b80c005e020), (69,0x8003ec1f00c105e02ec1600a305001e0082037), (132,0x6082ec08203b), (200,0x3ec1f00c105e02ec1600a305081e0082037), (281,0x3e01c20dd06c835c1a80c505182600f003c01c00a404001a), (288,0x3f41f60f806082f01760b005181e0082037), (289,0x3e01c20df06e83681820be051826c0f003a), (290,0x7c02f01600a303e81e00e206d), (349,0x140038818408203e01e00e0052020), (350,0x4001c20dc06c835c1a80c5051828011a060), (353,0x4041f60f806082f01760b005181e0082031), (354,0x7c028c13a08d03c0104062029), (357,0x7f03e01e00be058028c0f002e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cd84b380b36032a02cd82b780b360ada02cd847a80b360a7a02cd80e580b3612b602cd810380b3601b601f280e8c259c03a3012d00e8c240403a3095500e8c025403a302cd00e8c23ac03a3006100e8c074405b3077f04b540b3612aa02cd84b380b36032a02cd80ed80b3605f602cd805580b36094e02cd825080b36059a02d9827080b660d7a02d983bf80b660dbe02d984b680b660ef202d9847a80b66039602d980e680b66014a02d98152802a2059b09550166c23dc059b00ed0166c02ac059b01d10166c1df4059b07610166c1dfc059b09710166c15d4059b096b0166c0b74059b00c10166c14f4059b00a50166c256c059b00ef0166c036c059b028900754074611ee01d184b380746032a01d180ed8074601da01d18055807460ade01d182b68074611ea01d18060807460a7a01d180e58074612b601d180e880b3601b602cd8144803aa058701050161c24d4058709450161c1ad4058706390161c24f4058709690161c03b4058700ab0161c1fd4058707990161c173c058705cd0161c1524058704a10161c257c058706eb0161c08e4058705e50161c179c0587096b0161c1b1c058709550161c2474058708eb0161c0254058708310161c248c0587022d0161c211c0587096f0161c21c4058702cd0161c1c2c058700a50161c17bc058701f90161c258c0587014900fa409f6020a027d849a809f6128a027d835a809f60c72027d849e809f60fea027d83cc809f60b9a027d82a4809f6094e027d8250809f60496027d84af809f60dd6027d82f2809f60bce027d8363809f6123a027d8475809f61062027d8271809f61246027d8398809f6108e08708125c2574049709670125c2564049700c30125c25a4049701950125c076c049700ed0125c02ac049705cf0125c1524049701910125c04b4049701cb0125c0734049702070125c07d4049701490125c258c049705ed0125c13fc049708ed0125c2554049700950125c01740151008980458022600a600898493802260012008983fc80226036e00898312802260d5a00898326802260d3a00898357802260c6a008983258022612be00898125802260112089a8125c25a4049709670125c0874049709270125c03b4049700ab0125c1cf4049707890125c1dd4049700e30125c04cc049701910125c23ec0b450133847e816b201c700010071c129c01c708f502ab402261256008984b48022612ce0089810e80226032a008984ac80226126a008984a2802260d6a0089831c8022604c6008984938022601da008980558022612ea008984ab802260012008983fc8022600020089844e802260e8e0089817d8022601c600898044804ce12ba013380c8804ce01860133847d804ce0b46013383d8804ce12e20133815d804ce04b60133812e804ce0396013380e3804ce03e6013380998092e124a024b80708092e087e024b822080bda0113018f0044c248c0113092b0044c2564011300ed0044c02ac011308fd0044c1f5c011305ab0044c16b4011308ef0044c23d40113076f0044c232c0113014d0044c25540113005d0044c09040113095b0044c1694011300890125c23b4049702bb0125c09340151024184aa8090612b20241805a8090605120241806b8090601b200a880a6c2484029b07f900a6c1fd4029b051300a6c145410b900e380008038e001200e3849a8038e128a00e3835a8038e0c7200e383a38038e124e00e383fc8038e113a00e384b48038e12ce00e3810e8038e032a00e384ac8038e127a00e380768038e015600e384b98038e029a00e380c88038e11fa00e383eb8038e01c6024182d580906020a024180c68090612ca02418289825520323095900c8c256c032300b500c8c25a40323019500c8c2574032300c300c8c036c032301f300c8c07ec032301fd00c8c07fc032300d700c8c03ac032300f900c8c23ac0323005d00c8c23b4032308ef00c8c14d412a9014d84b98053612ce014d8055805360f32014d82508053611f6014d82d1805360b4a014d8456805360f6a014d83d880536058a014d83638053612e2014d80718053612ba014d8061805360296014d8439805360de6087080a5c25740297096700a5c21540297085700a5c25bc0297096500a5c0da40297009f00a5c04b4029700f300a5c074c039500e384958038e12ce00e3847e8038e0fae00e382d58038e0b5a00e384778038e11ea00e383b78038e119600e384908038e10ae00e384b28038e025a00e380e58038e03b201688045c014c011709350045c2514011706b50045c18e4011709690045c249c011700ed0045c02ac011700090045c1fe4011705cf0045c1734011700010045c12ac011708f90045c1e440117089d0045c160c011705810045c226c011707470045c1624011707d70045c24ac011708d90045c1a34011706b90045c06dc011706250045c18d40117064b0045c259c0117095f0045c06540117021d0045c07cc011702050045c081c0117025d0045c0224011702bb0045c25cc0117008b0071c232c01c709250071c072401c7012d0071c17ec12c9008b84b38022e11fa008b84908022e10ae008b84b28022e0302008b80968022e0396008b80b48022e11ea008b8477816a2011308fb0044c18e40113093d0044c25c4011307b10044c1fac011302bd02ce4014e0012005383fa8014e0ba2005382e68014e0002005380848014e1266005380718014e128a005383c88014e0cba0053835a8014e0c72005383a38014e00a6008984b3802260c6a0089836480226111606408029c000400a700090029c042400a700e30029c1e4400a709330029c251400a706b50029c18e400a707470029c0bec00a702630029c24f400a7093b0029c197400a709270029c03b400a700ab0029c1fe400a707990029c174400a705cf0029c173400a705490029c064400a7008b0029c24b400a706af0029c0b0c00a702410029c25dc00a708a10029c089c00a708df0029c237400a708bd0029c18cc00a709710029c25cc00a702450029c242c00a700530044c17ec12c9) (ReplayFast.packedGroup 3 0x96b009fc0b64027f082d009fc04fc05c302550170c0aec05c3087304b940b66123a02d981ea80b6610e609728166c23dc059b02cd016cc1d840ae9020184808080612d202018076808060156020182e7808060a9202018060808060a7a020184ad8080601b6020180f98080603fa0201810080b6601d602d980a180b6611da02d9808f80b660bda09628032c240400cb08f70032c25a400cb09670032c065400cb01db0032c03b400cb00ab0032c173c00cb05490032c23ac00cb02cd0032c1d8400cb077f0032c15d400cb096b0032c030400cb053d0032c019405b3095b016cc036c05b301f3016cc07f405b30201016cc03ac05b30141016cc23b405b3011f016cc17b412c502cd847b80b3612d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89d0032c226c00cb07470032c236400cb06b90032c242400cb068d0032c231400cb06870032c232400cb068b0032c231c00cb095d0032c259c00cb09650032c076c00cb01950032c041400cb027d0032c0b0c00cb09010032c04b400cb01d10032c0194027f0201009fc18cc027f08a9009fc22ac027f0297009fc25c4027f02cd009fc1364027f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9450032c1ad400cb06390032c24f400cb093b0032c25a400cb09270032c03b400cb00ab0032c002400cb07f90032c1fd400cb07990032c174400cb05490032c000400cb) (ReplayFast.packedGroup 0 0x32c022400cb00530032c24d400cb))))))
def a9 : List (Nat × Nat) := [(41,0xfb07c03041780bb058028c0f0041), (50,0x1f60f806d03041780b005182800f0041), (68,0xfb07c03041780b9058028c0f0041), (69,0xfb07c03041780b0051826c0f0041), (113,0xd605b028c130097), (153,0x1bc0be050027c134096), (165,0x3fc1f00f107782d814609e03c018407c03801900a4040016), (166,0x1e00ef051827c12208f), (200,0x7c02e81600a3050027813809803d01e007c03c01c00dc052020), (288,0x1f00bc058028c13009003c00e006002000e805801c008), (293,0x7c02f01740b6058028c14009e04c01e80f004101f00c005e029), (318,0x2000fd07c03b81780ba05c02d81600a3050027813007a03c010407c02f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35f812c80d7e03ea035f834c80d7e0292035f847e80d7e0b5e035f84b180d7e080e035f847780d7e109a035f842480d7e0d8e035f84b980d7e0dd6035f820180d7e025a01688151c0004054704a70151c259c054702e10151c1a14054708f502ac407c60d3601f1834f807c606a201f184bc807c60d4201f18032807c60f1201f183ba807c60d4601f18029807c6126a01f184a2807c60d6a01f180e8807c60e7a01f183fc807c6001201f18493807c6113e01f184b4807c6011601f18076807c6015601f1834e807c6121201f182e8807c60a9201f18166807c6054601f18319807c6115201f181af807c607ae01f184b2807c6080e01f180a4807c603ea01f184b3807c605c201f18342807c611ea01f184ae807c601b601f180f88102e03fe040b812e8102e01f2040b81248102e012a040b80f18102e0472095480fac076c03eb019500fac092403eb025d00fa4101e0b9e040782a48101e0bd6096281ebc0d7c07af069b01ebc1a7c07af008b01ebc1a8407af006501ebc1dd407af02cd01ebc0d4407af097901ebc1e2407af06a301ebc014c07af093501ebc251407af06b501ebc074407af096901ebc249c07af00ed01ebc02ac07af090901ebc1a2407af068301ebc257407af096701ebc036c07af01db01ebc065407af01f301ebc09740491035f834d80d7e0d3e035f804580d7e0d42035f803280d7e0eea035f816680d7e06a2035f84bc80d7e0f12035f835180d7e00a6035f849a80d7e128a035f835a80d7e03a2035f849e80d7e12d2035f849380d7e01da035f805580d7e0d3a035f848480d7e0b9e035f82e680d7e0316035f84b280d7e0d12035f834180d7e060e035f84ae80d7e12ce035f810080d7e01b6035f80ca80d7e06d6035f80f980d7e03fe035f824080d7e01ea035f823a80d7e11de035f8490817e20547069b0151c1a7c054700530151c24d4054709450151c1ad40547093d0151c1fe4054700090151c249c054703510151c227c054709290151c1a84054700650151c1dd4054706fb0151c1a8c0547069d0151c1e64054704a10151c0034054708b30151c0a8c06bf018b01afc259406bf030701afc211c06bf084901afc1b1c06bf096301afc061c0dd502a3806080a8e0d3602a3834f80a8e011602a3835080a8e00ca02a383ba80a8e059a02a381a880a8e12f202a383c480a8e0d4602a3802980a8e126a02a384a280a8e0d6a02a380e880a8e12d202a3849380a8e01da02a3805580a8e121202a3815180d7e0d12035f834180d7e12ba035f84b380d7e01b6035f80ed80d7e032a035f80f980d7e04ba024881a8c1a1c06a3035101afc076c12cd02a3800680a8e011602a3835080a8e00ca02a383ba80a8e059a02a3847d80a8e12ca02a383c480a8e0e7a02a3835180a8e121202a3804480a8e00a602a3849a80a8e128a02a3835a80a8e127602a384b480a8e124e02a3807680a8e015602a3800480a8e0ff202a383fa80a8e0b9e02a382a480a8e12f202a3844f80a8e112202a380e880a8e125202a3845980a8e123e02a381af80a8e0d0a02a384b380a8e03b602a380ca80a8e049202a3812880a8e04ba02a3821280a8e03ea02a380a480a8e12c602a382f680a8e109a02a3842480a8e11da02a384b680a8e12e602a3807280a8e054603d782018105a06bf093501afc251406bf06b501afc1a8406bf06a301afc25e406bf01d101afc242406bf093d01afc24ec06bf096901afc174406bf05cd01afc257406bf069901afc036c06bf094f01afc18fc06bf08f501afc158406bf035d01afc0dac06bf00f701afc07fc06bf025301afc07cc06bf0197012440d760fd6097081a8c1a8406a3006501a8c1dd406a3078901a8c1a8c06a3090901a8c022406a3008b01a8c014c06a3093501a8c251406a306b501a8c18e406a3096901a8c249c06a300ed01a8c02ac06a305d101a8c152406a3089301a8c1a3406a3068701a8c1a2c06a3097701a8c089c06a3095d01a8c259c06a3096501a8c18cc06a3019501a8c030406a3035101aec0d7406bf02cd01afc14f406bf00db01afc07cc06bf01fd01afc097406bf00e901afc092406bf035901afc124406bf020104b940d76126a035d84a280d760d6a035d831c80d7606a2035d806080d76127a035d83cc80d760b9a035d82a480d760002035d825380d760942035d82a580d760496035d847d80d760b42035d84af80d760dd6035d82f380d760d8e035d847580d760a0204e281a8c030406a3000101a8c128406a3018b01a8c05fc06a3018301a8c152c06a3096301a8c255406a308fb01a8c13fc0b41034f835180d3e12b2034f806180d3e00a6034f849a80d3e128a034f835a80d3e127a034f849d80d3e129e034f80ed80d3e12d2034f811080d3e11fa034f803280d3e0eea034f83c480d3e0112034f804580d3e0c72034f849380d3e01da034f805580d3e0012034f83fc80d3e12f2034f844f80d3e0d32034f80e880d3e0492034f818380d3e0402034f81b580d3e069e035180c680d46030e035180c880d4612aa035184b180d4611f60351827f81682069f092901a7c2564069f08fd01a7c1e64069f05cd01a7c1524069f04a101a7c257c069f06eb01a7c179c069f06c701a7c23ac069f084701a7c035c069f08b301a7c03fc069f000d01a7c03dc069f00db009f40c1e0fea030783cc80c1e12e6030780c780c1e028a0307837580c1e106204888170c174405c305cd0170c259c05c302e1032140c0604b60301812780c0603ca0301811080c06032a030184a780c0601860301806b80c0601aa030180e580c06038e0301801980c0600860301818f80c06004a0301817f80bda05c300090170c1fd405c305d10170c173405c309670170c1a1c05c30891031f40b66000202d9825380b6611ea05588166c256c059b053d009f40b0e123e02c3842480b0e12c602c3808f80b0e029201568100c18e40403093d0100c25c4040302af03f4407460c7201d1849e80746091e01d182468074612e201d184b980746055e07e8809fc168c12b5) (ReplayFast.packedGroup 3 0x69b01afc1a7406bf06a101afc1a7c06bf092701afc014c06bf008b01afc0d4406bf07f901afc002406bf089f01afc019406bf06fb01afc1e2406bf097901afc1dd406bf06a301afc24d406bf094501afc1ad406bf01d101afc07c406bf095901afc079406bf073d01afc0a8c06bf093d01afc24ec06bf094f01afc038c06bf010501afc259406bf068901afc257406bf096901afc065406bf026301afc0bf406bf00ed01afc02ac06bf090901afc25d406bf095701afc00ac06bf025d01afc07cc06bf00db01afc037c06bf013f01afc23cc06010105849a80416128a0105835a80416127a010584bc8041612d20105807680416015601058484804160f320105825080416120a0105808280d7e0492))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6584938019600a6006580458019606a20065803280416126a010584bc80416113e0105837d804160e7a010583c4804160eea010584a2804160d6a0105849d80416127a010580e88041603e2010584ac8041603ca0105815180416129e0105807180416020a034f84b280d3e0d12034f84ae80d3e06be034f81a780f5e018203d7805a804fa06bf) (ReplayFast.packedGroup 0 0x1960d3e00658351801960d420065834e801960d3600658004801960ff2))))
def a10 : List (Nat × Nat) := [(50,0x3ec1f00c105f828c0f0041), (159,0xf806e02f01460a004d02500f001c), (232,0x7142000f806f03701460a004081fc0f0041), (250,0x2e810007a02080f807803b01b80c0054020), (256,0x38a10007c03c41bc0dc05182800f0060), (337,0xf806b030417e0b805182600f0036), (353,0x9603f41f00f1076828c0f003c01d80c005e029), (358,0xf806e02f01460a004d02640f001c), (364,0xd60518278130097), (368,0x7c03581820b805182580f0036), (384,0x2820c506082600e405a02a011408203b01b808804001f00c805002400a), (387,0x3e01e00c506082e01600af05181e0082031), (430,0x10007c03781b80d805182800f0060), (515,0x3e01d80bc058028c0f002c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26b0132c099404fb096d013ec1af412d501bd82e7806f60b9a01bd80e3806f603a601bd823f806f601e601bd8239806f611de01bd8490817e202770977009dc1a2c02770979009dc1a240277095d009dc24d402770945009dc1ad402770639009dc24f402770969009dc2564027701e5009dc01940277069b009dc03b4027700ab009dc1a7c027706a3009dc1a840277069d009dc242402770799009dc1284027708b7009dc22e4027701bb009dc00340277027d009dc0dac0277013b00dec256c037b013f00dec1674037b08f900dec1c44037b00f700dec1b1c037b025300dec1bac037b02c50124404ee12ba013b84ac804ee03ca013b82e6804ee0a92013b805a804ee01b6013b807b804ee01fe013b80de804ee04a6013b806b804ee036a013b8124804ee11d6013b809d80d3e0bce095e813ec1a2404fb095d013ec24d404fb0945013ec1ad404fb0969013ec256404fb01e5013ec1a6c04fb00ab013ec1a8c04fb06a1013ec242404fb0971013ec09f4069f00b501a7c036c069f034f01a8c1fa406a307e501a8c246406a3091501a8c03dc06a300ff006a40d3e0c72034f849e80d3e12b2034f80f280d3e0d36034f807680d3e0156034f834f80d3e0d3a034f848480d3e0f32034f825080d3e055e034f838480d3e1302034f818380d3e0d8e034f84aa80d3e0492034f837580d3e00ba034f81278035a04fb0971013ec24d404fb0945013ec1ad404fb0639013ec24f404fb0799013ec000404fb04ab013ec128404fb095b013ec04fc04fb059d013ec23e404fb0711013ec160404fb06c7013ec1e2c04fb0465013ec1bc40fd1016182238058612ee016184ae80586032a016180558058608d20161823380586091e016180e38058612e2016180e98058601ee0161847c8058601b6016184ad805860f620161845c80586001a013e8050c24d4014309450050c1ad40143093d0050c24ec0143094f0050c18e4014309590050c0794014300650050c1a6c014300ed0050c02ac0143069f0050c1a8c014306a10050c1a74014309090050c0024014300010050c028402c30161013ec081c04fb095d013ec07c404fb095b013ec09f4069f096501a7c1a2c069f097901a7c123c069f048d01a7c122c069f097101a7c25cc069f097701a7c0abc069f07b101a7c0744069f08b901a7c1f94069f000d01a7c1d6c069f013f01a7c1e2c0e8d027d849a809f6128a027d835a809f60c72027d849e809f61212027d83fa809f60f32027d82e6809f60a92027d8255809f6094e027d8250809f6120a027d834c809f60496027d84af809f60dd6027d82f2809f60bce027d8363809f6123a027d8475809f61062027d8271809f61246027d8478809f60e62027d8280809f60a62027d8477809f60a36027d842a809f604fa034f843880d3e12ee034f838680d3e0926034f810080d3e0f9a09708103c18e4040f093d0103c1a8c040f06a10103c0024040f07990103c0004040f04a10103c1a34040f09790103c123c040f048d0103c122c040f09710103c25cc040f09770103c25ec040f02af0103c1f9c040f02010103c1e84040f07ad0103c1d1c040f077b03634058601420161849a80586128a0161835a80586127a0161849d80586129e0161831c8058612d2016180ca8058612b2016180f2805860d36016180768058601560161834f805860d420161834e805861212016184ba8058612ae016183cc805860b9e016182a480586094201618015805860492016180fa8058604b60161812e8058603e60161803a8058602c2020784b28081e0292020780a88081e12c6020782038081e0bda020782888081e12da020783638081e04da020781358081e0dd6020780968081e0496020780e58081e0392020783468081e018a020784bc8081e004a0207821d8081e0742039880b0c242402c3069b00b0c02ac02c300ed00b0c25a402c300a100b0c07d402c3019500b0c256402c301e500b0c092402c3025d00b0c07cc02c3007500b0c23e402c3025b00b0c24d402c3094500b0c1ad402c3093d00b0c24ec02c3094f00b0c18e402c3026300b0c1a7c02c306a100b0c1a7402c3097500b0c255c02c3079900b0c128402c3002b00b0c1a2402c3068b00b0c257402c3097900b0c030c02c301f100b0c038402c3030100b0c072c02c301c700b0c256c02c300c100b0c02dc02c3043d00b0c04fc02c305a500b0c0bdc02c3050f00b0c0bfc02c306c700b0c009402c30131037540286126a00a184a2802860d6a00a1849e8028612b200a180f2802860d3600a1807680286015600a1834f802860d4600a18350802860d3a00a18484802860b9e00a182a480286020a00a184b2802860d1200a181838028612ba00a180f8802860142016184ad8058602c2020780c38081e058a020782f68258a02c3092300b0c18e402c3093d00b0c1e6402c305cd00b0c152402c304a700b0c128402c3095f00b0c1bac02c305e700b0c1b1c02c308eb00b0c143c02c3070700b0c1c3402c304e300b0c21c402c308f100b0c17d40a610105831c80416127a010583cc804160b9e010582a4804160942010580c08041602fe010583758041612c601058203804160d8e01058288817b2014309350050c2514014306b50050c24f40143093b0050c253c014309690050c0654014309590050c07940143069b0050c03b4014300ab0050c1a7c014306a10050c1a74014309090050c173c014305cd0050c23f4014300c30050c07c4014301050050c23e4014301f30050c07fc014302070050c03e4014300f70050c072c014308ef0050c028402c3016101a7c25bc069f096501a7c0c1c069f085902fc407c612b201f18061807c611fa01f184b4807c6032a01f182e6807c60a9201f1847d807c6016a01f1806d807c6032201f180f9807c612be01f180fd807c60bce01f184758035a020b06390082c24f4020b07990082c1734020b05490082c129c020b04a10082c256c020b05a10082c0b14020b095f0082c1bac020b05e70082c1b1c020b08eb0082c140409c5) (ReplayFast.packedGroup 3 0xa1009dc24f40277093b009dc253c02770639009dc098c02770969009dc065402770959009dc079402770065009dc1a6c027700ed009dc02ac0277069f009dc1a8c027706a1009dc1a7402770909009dc25d402770957009dc002402770799009dc0004027704a1009dc00ac02770965009dc1a240277068b009dc257402770979009dc030c02770447009dc112c0277044d009dc25dc02770161009dc04ec037b026b00dec0bdc037b03a300dec0e64037b043b00dec071c037b01bd013ec096c04fb0919013ec0dc404fb036b013ec092404fb096f013ec25c404fb0307013ec1c9c04fb07a1013ec1eb404fb07e7013ec1d1c04fb077b0363409ae06de026b821e806f204cb093d0132c24ec04cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1bd8127806f604b601bd80e5806f6025a01bd84af806f60dd601bd82f2806f60bce01bd84b5806f60d8e01bd848e806f6106201bd8475806f609c601bd8068806f601ae01bd8398806f6122a01bd8198806f6018201bd80d9806f6016a01bd84b8806f60c6601bd84ad806f60fca01bd83d88222202770935009dc2514027706b5009dc09940277) (ReplayFast.packedGroup 1 0x6f612b201bd8004806f60fea01bd83cc806f60ba201bd82e6806f60a9201bd8253806f60942))))
def a11 : List (Nat × Nat) := [(80,0x1f00c105f82e814609803d01e0082037), (130,0x38a0f805e02e01600a303c010406202f), (157,0x1f00c105f82e814609803c010406e02e), (176,0x2000fa07c02f016c0a3050027810207f03d81e008203e01d80e006e016), (222,0xa084001f00d406282f01700b6058028c14009803c00f807003701900bc040016), (248,0x7c02e81700b0051828013007a03c00f807803801b808003e01d), (259,0x1c507c030417e0a304f82040f0041), (306,0x1c507c028c0f0065)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16784928059e12b60167806d8059e0296016780748059e0202016780fe8059e04a20167823d8059e01ea016781248059e08e6016780b3805b6032e01f680a5c245c0297035900a5c22e412ed00a1834d8028601da00a18055802860d3e00a18351802860d4200a1834e80286121200a184ba8028612ae00a182e8802860b9a00a180158028612b200a180f2802860142014b84978052e12ce014b81518052e0d6a014b83428052e0cf6014b83418052e0d0e014b817d8052e0df2014b849d8052e127a014b81318052e04ca014b84ae8052e12d2014b84b28052e12f2014b80828052e018e014b80a78052e0296016d8247805b606d6016d8124805b6049e016d8129805b60906016d80b6806f611ea01bd831f806f6124a01bd823b806f608e601bd8225806f6089a01bd8206806f605ee01bd81d180e6202db00f700b6c03cc02db00e100b6c037c02db009d00b6c0bdc02db02ff00b6c009402db003300b6c00ec01ad014f82e88053e0b9a014f83af8053e0ec2063e80a5c25c4029701e500a5c1e64029704a100a5c1f9c0297035d00a5c244c029702af00a5c26040297070700a5c25cc0297095500a5c1b1c0297048d00a5c0254029706eb00a5c09240297005d00a5c0934014900c782e88031e0b9a00c783b48031e0ece063e8050c2564014301e50050c01940143069b0050c03b4014300ab0050c1a7c014306a30050c1a840143069d0050c2424014305d10050c173c014300010050c12ac014300a10063c0424018f067f0063c19ec018f067d0063c1a04018f065f0063c2574018f09310063c2594018f09790063c23e4018f00c30063c1ad4018f01050063c031c029701d300a5c096c029700f700a5c09240297091900a5c0dcc0297048b00a5c07440297097100a5c25dc029707a100a5c1ec40b0900c784988031e0d6a00c781318031e127600c784b28031e020a00c784ac8031e12ba00c780618031e03ca00c780768031e015600c784ba8031e12ae00c780638052e033a014b80a58053e0492014f81278053e04a6014f806a8053e01ae014f807b8053e122a014f81478053e06da014f81b58053e06de014f819a8053e067202f680a5c2594029700c700a5c06740297093100a5c1ad40297063900a5c24f40297010500a5c25640297095d00a5c030c029701e500a5c02ac0297079900a5c12840297048f00a5c12340297048b00a5c25c40297097300a5c25dc029702af00a5c04ec029706c700a5c1bac0297012d00a5c07140297046d00a5c11ac029700f700a5c03fc0297017900a5c035c0297016900a5c23ac0297005d00a5c23bc0297052f04aa404ee108e013b83d6822da018f09310063c1ad4018f06390063c24f4018f01050063c2564018f095d0063c030c018f01e50063c03b4018f00ab0063c1e64018f04a10063c06f4018f01cb0063c071c018f02490063c04b4018f046d0063c123c018f06eb0063c03dc018f06c70063c03fc04d500a184ac8028603ca00a18032802860d3600a1807680286015600a1834f802860d4600a18350802860d3a00a184848028612ea00a184ab80286005600a1849a8028612d200a184a280286032a00a1835a80286127600a1849e8028604c600a1831c80286129e00a180508031e04ca00c7809d8031e020a00c780a58031e0d1a00c781038031e12f200c781248031e089600c782268031e04b600c780de8031e018e014f817b8053e0746014f81cc8053e026e014f821d807220297093500a5c2514029706b500a5c04140297090500a5c18e40297093d00a5c24ec0297096900a5c06540297095900a5c0794029700ed00a5c02ac0297090900a5c1e64029704a100a5c25740297069900a5c030c0297092b00a5c06f40297024900a5c026c0297014f00a5c25b4029706c700a5c09b4029706eb00a5c04b4029701cb00a5c0734029701cf00a5c075c029701d900a5c052c02db097100b6c05b404fb0973013ec124404fb0977013ec09f4058b01fb0162c244c058b09810162c2554058b00950162c01740149027d831c809f6127a027d84ac809f60012027d8000809f6122a027d83bd809f601a2027d83a3809f600ba027d83d0809f60f86027d814b8255203f7000900fdc000403f707e700fdc1f9403f7079d00fdc1f240e8d016d84b8805b612b2016d82e8805b60a92016d8000805b60942016d8399805b602da01fb8494807ee044e01fb8319807ee018201fb82a5807ee01aa01fb806b807ee122a01fb8475807ee00ba01fb83f2807ee12aa01fb82cd814b202db092300b6c241402db095700b6c00ac02db097700b6c125c02db02c300b6c126402db040700b6c21c402db002500b6c052402db092100b6c027402d9014b82498052e092a014b84bb8052e12e6014b81618052e029601fb8438807ee0dc6087280a7c2564029f01e500a7c24d4029f094500a7c1ad4029f010500a7c03b4029f00ab00a7c25a4029f019500a7c24f4029f063900a7c030c029f01bd00a7c0924029f093b00a7c1af4029f096b00a7c053c03f7049300fdc125403f7033100fdc25dc03f7097300fdc211c03f708b700fdc101c03f707b500fdc052403f7095b00fdc02d403f700db00fdc035403f701fb00fb4053e127a014f849d8053e0d7a014f84b58053e04ce014f81328053e12b2014f80a7809f6039e027d80ea809f604d6027d8480809f6025a027d8031809f60286027d80d78035a04d709710135c24f404d7093b0135c1af404d706390135c256404d707f50135c1e6404d705cd0135c152404d7095f0135c179404d705e70135c247404d708310135c23ac04d702af0135c034404d700d70135c245404d700b50135c1f9404d707af04ad4053e032a014f84ba8053e12ae014f83fa8053e0f32014f82e68053e0a92014f80158053e0396014f80e38053e0792014f80968053e026a014f84af8053e004a014f82f28053e0742014f824c8053e123a014f84188053e0732014f84918053e08920496804dc053c013700df004dc026c04d701f70135c07fc01f1) (ReplayFast.packedGroup 3 0x167833d8059e0d06016783438059e12ba0167849a8059e12d2016784b28059e12f2016784a28059e0316016782478059e06d60167835a8059e12760167849e8059e0c72016784a78059e02ce01bd83a3806f605c201bd847a806f602da01bd807b806f611f201bd806d806f612b601bd8166806f60a7a01bd83d3806f6044e063280b6c062c02db05cd00b6c152402db00fd00b6c094c02db024900b6c078c02db095f00b6c1bac02db023900b6c179c02db096b00b6c255402db08eb00b6c025402db02dd00524059e12ba016784bc8059e06d6016782478059e12d20167847b8059e01da016780558059e0ba2016782e68059e029e016782a88059e0ae20167831f8059e0182016780068059e0a7a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c582a48071612be01c5837580716047201c582f38071612d601c584aa8071611d601c5816e80716014601c581be80716051201c5848b80b32037b05d100dec173c037b0109032f4059e0142016780328059e0d36016780768059e01560167834f8059e0d46016783508059e0d3a016784848059e0012016782e88059e0a92016780008059e0d0a) (ReplayFast.packedGroup 0 0x1c5848d807160b9a))))
def a12 : List (Nat × Nat) := [(77,0x2e813c03e01e00ec06402f010007c02c00b), (80,0x3e01820bf05182600f0041), (99,0x1be0d705c02dc146036), (157,0x8003f41f40f1070833417807c), (165,0x2000fa07c03d01780a303c01840ba01d), (167,0x1b20d705c02dc146036), (179,0x7c030417e0b705181e00c2041), (182,0x8f83e018a0b8058028c13208003c018408203e01e00bc04001f), (222,0x3e81820bc05d828c134041), (226,0x2c011007c03141780b8058028c14009a04c82000f006102f00c0050020), (253,0x10007f83841b00d4068028c140060)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cf82478073e06d601cf80a88073e02da01cf807a8073e125201cf84778073e013e01cf804a8073e12de01cf84aa8073e026e01cf83638073e038a01cf838f8073e116e01cf8387814c2038b071100e2c1c240a6101378392804de09b2052e809ac0334026b0167009ac24c4026b06b5009ac18e4026b093d009ac259c026b01db009ac246c026b00a1009ac0194026b069b009ac03b4026b00ab009ac1a7c026b06a3009ac1a84026b069d009ac2424026b0799009ac1284026b0109009ac0654026b0135009bc2574026f013700e2c25e4038b068b00e2c2594038b018b00e2c0544038b01d100e2c0714039f049500e7c0924039f025d00e7c0e0c039f01f700e7c0524039f096300e7c101c039f084d00e7c25b4039f06c700e7c0b54039f06eb00e7c0df4039f091900e740716125201c584b2807160c7201c5849e8071601da01c58055807160f3201c582508071612e601c580e280766116e01d9820380766029201d980fb80766040601d981028076603a601d98363807660e0e01d9843880766124201d9842a8076602d601d9804f825ba03a7090300e9c24f403a7093b00e9c1af403a706eb00e9c25b403a7011f00e9c055c03a702a900ac407160f3201c5825080716038a01d384248074e0d8e01d384b18074e0dd601d380a48074e058601d38101807da03a3096700e8c076c03a3093100e8c1ad403a3063900e8c062c03a3015100e8c24a403a3019500e8c24f403a300ed00e8c02ac03a3079900e8c000403a304ab00e8c128403a3091700e8c22dc03a301c500e8c25b403a306c700e8c0d5c03a302ad00e8c1bac03a302cd00e8c160403a3078b00e8c073c03a302bb00e8c25cc03a302c300e8c212403a3020300e8c258c03a3014900fb4073e12ce01cf80968073e123e01cf84bc8073e032a01cf80ed8073e04ae01cf812d8073e084a01cf81618073e039201cf84b98073e124a01cf824a8073e082e01cf84908234a038b084700e2c2134038b097300e2c258c038b049500e2c0524038b024900e2c097403ed01518076805460156015182e8805460a92015184bb80546044e01518249805460c66015181248054601820151829e8054604a2015184ad8054606b200e8809bc059c026f0967009bc0654026f0109009bc0334026f0931009bc1ad4026f0639009bc0284026f069b009bc03b4026f00ab009bc1a74026f0909009bc1744026f0549009bc04dc02a3097700a8c089c02a3044700a8c18cc02a301f300a8c030402a3053d00a8c07f402a3095b00a8c0d6401d101378484804de02120137809a804de02ce01378495804de0d32013784ae804de06d601378247804de12ce013780ca804de019a01378498804de0d6a01378131804de127a0137849d804de03b601378050804de00ca0137834d804de01da01378055804de0d3e01378351804de0d420137834e804de12ea013784ab804de00560137809b805460d7a015184b58054604ce015180648054604920151818380546108e0151820380546030e015180c480546047209548064c0654019302530064c0974019300f70064c03d4019301f30064c07dc019300cb0064c032402a3007100a8c113402a302f700a8c0bfc004901378494804de12ba013781b5804de091e0137831c804de04c60137849e804de12760137848d804de11ee01378076804de0156013784ba804de12ae013783cc804de0942013784b6804de0d8e01378130804de0dd60137809b8054612e6015180a880716117601c5845b80716080e01c5800680716122e01c580c380716049201c5812980716070601c5807b8071606fe01c5847a80716122a057080a8c246c02a3091f00a8c212402a3096300a8c061c02a3011f00a8c092402a3025700a8c0e0c02a3015300a8c0a9402a302a701be404de06d601378247804de12360137815d804de05aa01378129804de04ba013781c1804de06fa013781bd804de01ee013780f9804de067e0137848a804de064201378199804de067202f6809ac059c026b0967009ac0654026b0109009ac0334026b01db009ac24c4026b06b5009ac0284026b069b009ac03b4026b00ab009ac1a7c026b069d009ac2424026b068d009ac1a24026b0207009ac25e4026b0965009ac062c026b0249009ac0974026b0425009ac07cc026b01f7009ac111c026b0149009ac25dc026b0963009ac101c026b091f009ac2124026b084d009ac25cc026b096d009ac100c026b02d5020b4033602ce00cd8498803360d6a00cd80508033600ca00cd834f803360d4200cd834e803360d3600cd847c80336037a00cd84b48033601ba00cd806d8033612ba00cd8346803360d1200cd84bc80336019a0964806ec18e401bb093d006ec23dc01bb0009006ec1e6401bb05d1006ec152401bb0001006ec12ac01bb04a1006ec256c01bb02cd006ec14f401bb0633006ec169401bb01bb006ec222401bb08b1006ec23b401bb050f006ec1e9c01bb0407006ec1b1c01bb0747006ec240c01bb077f006ec142401bb04d902b640336091e00cd84958033612ce00cd84b480336032a00cd8498803360d6a00cd81328033604c600cd80ed8033611ee00cd807680336015600cd84848033612ea00cd84ab80336005600cd848280336031600cd812480336049a00cd812c8033604b600cd81c1803360d3200cd847e8033601ba00cd81a38033606c600cd817b80336060600cd81d180336019a013580e5804d6038e0135809b804d608de013581cc804d602a201f48066c2414019b08f50066c0334026b013500e2c011c038b01c900e2c11c402d100dd84828037612ce00dd80ca8037611f200dd8498803760d6a00dd81328037604c600dd849e8037611ee00dd84ba8037612ae00dd801580376038a00dd809680376039600dd80e48037611ea00dd819680376087600dd80e78037601ba01d1817b80746060601d181d180746019a01d181cc80746008e01d18204805a2039f091b00e7c23dc039f095b00e7c0b34039f053d00e7c245c039f057100e7c245406fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d183be80b82039f023900e7c23c4039f08fd00e7c25c4039f01c500e7c14c4039f040700e7c23b4039f013500e7c1404039f050300e7c047c039f014900e7c25bc039f095b00e7c0564039f009f00e7c0dc4039f00db00e7c057c01e9016784988059e128a0167833d824d2026b0729009ac1e64026b04a1009ac0fec026b06c7009ac1c3c026b0297009ac1f94026b07c103c040336014200cd8032803360d3600cd807680336015600cd834f803360d4600cd8350803360d3a00cd8484803360f3200cd82508033602ce00cd84988033612ce00cd835a8033603b600cd849e803360c7200cd8066804d6026a01cf84b48073e0cfe01cf833e8073e0d0201cf84ae8073e12ca01cf84bc8073e0316) (ReplayFast.packedGroup 2 0x25b84b48096e01da025b80558096e03fe025b81298096e0492025b80cb8096e03ee025b80f98096e0292025b82238096e12c6025b82038096e109a097680e7c23bc039f009500e7c073c12a9020382468080e0916020384b98080e0276097680ecc23e403b300db006e4074611fa01d184b88074601ea01d1807c80746123201d1847a807460fce))))
def a13 : List (Nat × Nat) := [(100,0x14105d02780fe07202f015007c03c01d80dc04402000f8068024004), (102,0x3e01820bf05181e00c2041), (110,0x7141f00bc05c02c01460a004d02640f001c), (154,0x100070833c1900c505e02e01460a004c824411a060), (155,0x6783241600a004c824411c010), (168,0x1f80f806a02f01700a304c81e00c204101f00e006001a), (179,0x6dc1820bf), (226,0x76833418a0b0050024411c010), (231,0x4001f00d0066832018a0bc05c02c01460a004c81fc0f006001f00f0076030017808003e00f), (232,0x11e08003e01a00c105c028c14009903c018007c036010007c03400e), (233,0xe284b01f00c905c02c014607801e00c005a02a), (236,0xe283e01780b8058028c14009903c00ec03e01b), (257,0x4001f40f807083341780a304081fc0f0041), (301,0x47c1f00cd05e02e81600a304001fc0f004101f00c005e01a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1908050c0194014300a10066c2594019b01850066c05fc019b01830066c25cc019b09630066c2554019b08e70066c19ac019b05c9035c402860fea00a183cc802860b9a00a182a480286014200cd84b980336031e00cd80a28033612be00cd8244803360bce00cd8274820c2014300650050c2414014305cd0050c173c014305fd0050c17ec014305210050c0284019b02370066c08c4019b023d0066c08ec019b00090066c1fe4019b07f50066c239c019b08570066c25e4019b06b90066c19ac019b066d0066c19bc019b06570066c258c019b095b0066c25dc019b058d0066c061c019b01890066c111c019b09550066c144c019b02390066c2574019b01f10066c1b2412cd00a1847780286095600a18253802860b7600a182e48147a00cb09750032c255c00cb07990032c173c00cb05cd0032c128400cb002b0032c242400cb069b0032c1a7400cb06a10032c1a8c00cb069f0032c02ac00cb00ed0032c0194014300a10066c033401bb0971006ec059c01bb06b5006ec24ec01bb093d006ec098c01bb0639006ec04d401bb0965006ec1a2401bb0683006ec19f401bb068b006ec257401bb0967006ec25a401bb0979006ec076c01bb0195006ec076401bb00dd00c5c25ac031706c700c5c099c0317020300c5c062c040b01cf0102c2464040b00c90102c0924040b03070102c0814040f04470103c07cc040f01ff0103c1204040f00f50103c11d4040f08ef0103c24840bf10205809d825da0317069b00c5c1a8c0317006500c5c03340317097100c5c04d40317096500c5c1a2c0317097900c5c12840317079900c5c059c031706b500c5c24f40317063900c5c0374031706c700c5c080c0317093b00c5c25ac0317026700c5c1a74031706a100c5c1a7c031700a100c5c1a240317095d00c5c19f40317096900c5c07640317068300c5c259c031701db00c5c098c031700ed00c5c02ac0317090900c5c25d40317095700c5c00ac031702af00c5c1c6c0317030700c5c25bc0317024900c5c0dc4019100dd834d803760d3a00dd8350803760d3e00dd80508037602ce00dd835a80376026a00dd84b2803760d1200dd84ae803760cfa00dd84b48037603b200dd83418037612ce00dd80ed803760d1600dd84bc803760c7200dd813180376127a00dd849d80376019a00dd84b88037601da00dd8055803760d4600dd84848037612ea00dd84ab80376005600dd835e8037612da00dd81368037601ba018b81578062e0e42018b84b98062e060e018b84b78062e091a018b81b88062e01920248806ec24f401bb093b006ec1af401bb096d006ec25c401bb0783006ec1bac01bb095d006ec25a401bb01d9006ec18e401bb08f7006ec03b401bb00ab006ec002401bb0001006ec12ac01bb07e7006ec1f9401bb079d006ec245c01bb0747006ec160401bb07c7006ec1da401bb00dd00c5c25bc0317057100c5c15bc031708fb00c5c0304031704d900c5c03a40317095500c5c03bc0317018d00c5c0b1c0317028900c5c025c014d013580b3804d60d6a0135831c804d6127a0135849d804d6019a013584b8804d601420135847b804d600ca0135834d804d601da01358055804d60d3e01358351804d60d420135834e804d6001201358000804d603160135809a808160d7a020583c18081612da020581028081e0fce020783f28081e12f6020783ce8081e122e020784ae8081e0e8e020783e38081e0ed2020784b78081e0ae2020782b78081e013e020780608081e0a7a020784758081e09b2020784ad8081e12aa020781448081e058e020780528081e01de00e48102c1e0c040b08f70102c244c040b09810102c1c84040b06e50102c2554040b096f0102c15b4040b00990102c0304040b000d0102c14f4040b095b0102c0a24040b00a70102c03bc040b00e50102c245c040b035b0102c22e412ed0135834f804d60d3a01358050804d6031601358482804d602ce0135835a804d60c720135849e804d6019a013584b8804d60d3601358076804d6015601358351804d60d4201358484804d60f3201358250804d60d8e0135809a8081612ba0205833f808160d1a0205834280816040e020584bd8081612d2020584bc8081612ce020580ed8081604920205812c80816039e020581578081613020205838d808160e12020584b98081612aa020584b780816080e02058201808160132020580a4805aa039f07e700e7c1fa4039f079f03c0404d60942013583cc804d602ce0135835a804d60c720135849e804d60d8e0135834f804d60d3a01358050804d6031601358066804d612e201358032804d60d3601358076804d6015601358351804d60d4201358484804d60ba2013582e7804d611fa0135809a8073e039e02058084808160cf602058340808160cbe020584b38081612f20205847c8081603b602058101808160492020581298081601ea0205848c8081606e2020584b7808160e36020583f3808160fd2020583cf81e02039f069b00e7c1a74039f06a100e7c1a8c039f069f00e7c0284039f00cd00e7c059c039f06b500e7c24f4039f04a100e7c1e64039f063900e7c1b1c039f013500e7c23f4039f018b00e7c2414039f097100e7c03b4039f090900e7c25a4039f01d900e7c073c040b09670102c1a64040b01950102c0744040b02af0102c1c6c040b07090102c25cc040b096f0102c101c040b04050102c0524040b016b0102c081403ed01d180fd807460f0201d183cf807460f8607e8809ac25c4026b08ef009ac027c026b0095009ac25bc026b0955009ac1c7c026b013502984073e0d3601cf834e8073e0d4201cf834f8073e014201cf80b38073e0d6a01cf84b48073e03b201cf82508073e0f3201cf831c8073e127a01cf83638073e031601cf849d8073e019a01cf84b88073e00ca01cf80768073e015601cf83518073e121201cf83438073e129e01cf84bc8073e040601cf812d8073e03a201cf804a8073e039e026b84c08255203a308fd00e8c25c403a301d10135c03d404d7071b0135c0dc412dd) (ReplayFast.packedGroup 3 0xa5009ac1ebc026b02c704b64037612ba00dd81b880376018600f28066c03b4019b00ab0066c057c019b02530066c0924019b048b0066c080c019b09770066c22ec019b096d0066c22e4019b091f0066c2124019b07b10066c258c019b095b0066c047c019b008700a94028600ca00a18004802860ff200a182e7802860b9a00a182a480286047600a1811e80286046200a1811b80286014200cd8310803360d5a00cd8326803360c6a00cd83258033612ce00cd84af80336030200cd80c380336031a00cd80c78033612ca00cd82fd8033612c600cd82038033612aa00cd84b9803360bfa00cd842b803360bda00cd827f80336109200cd82898033612f200cd84bb803360b1a00cd8223803360212))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcd831380336036e00cd805080336123600cd800480336000200cd81578033610ae00cd84bc8033607f200cd8066804d601ba013584bd804d60a26013583f3804d60fd2013584aa804d6122a0135802e804d6026a0145847a8051602660145847c805160eee0145811981d1a026b0955009ac2564026b00d1009ac0904026b00d9009ac256c026b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcd8477803360c6a00cd8498803360d6a00cd849e803360c9600cd84af8033612ce00cd83268033612b200cd83108033601da00cd805580336011200cd8357803360d5a) (ReplayFast.packedGroup 0 0xcd803280336120a00cd82e6803360b9e00cd82fe803360bf600cd82908033612de))))))
def a14 : List (Nat × Nat) := [(50,0x1f00c105f828c0f0041), (80,0x7c03841820b005181e0082031), (102,0x3e01e20e106a03041720b0057828c0f0041), (110,0x8f03e014609e03f81e009e03e01b808003200e), (231,0x10007083781a00cd0518280132060), (232,0x2000ff07083501a00cd0518280132060)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1358085804d6016a01358124804d6049e00ce8066c25dc019b04470066c24ac019b093d0066c258c019b09010066c05e4019b00cd009ac25cc026b02cb009ac100c026b03f3009ac2414026b012d009ac0524026b045f00b740336127a00cd848d80336124600cd815780336040200cd8386821b2011f00a10047c0194011f07990047c1284011f01b70047c1884011f06ad0047c1934011f06af0047c18d4011f064b0047c0224011f00ab0047c03b4011f09590047c24c4011f09670047c257c011f06b50047c24f4011f008f0066c2594019b02230066c04b4019b00cd009ac04d402d3091500b4c035c02d3017300b4c05a402ef096b00bbc1b1c02ef006300bbc080c02ef024900bbc093c02ef025500bbc033c02ef01af00a1405a600ca01698357805a60c4201698044805a6019a0169831a805a6014201698356805a6015601698326805a612b201698325805a612be01698498805a60d6a0169849e805a6011e016984b3805a612ca01698111805a6025a0169809a805a601ae016980b9805a61256016980b4805de11de01778076805de036e0177848d805de0012017783fc805de0002017783bd805de0de2017783a3805de01c6017783f4805de0eee017783d0805de0f46017782d8805de037a017784bb805de0b1a017782238064202e708cf04bc405a6014201698356805a60d5e01698310805a6015601698326805a612b201698325805a612be0169831a805a612620169835a805a6127a01698047805a612ce016984b2805a6044601698096805a6019a0169809a805a6122a0169849d805a601da01698044805a6036e01698032805a6001201698000805a602e6016984a9805a602f601698490805a602d2017780bb80616028a018584758061600ba018580318061612aa018584b5806160e520185829680616052e018583bd8061611da0185848b806160e8e018583d18061612b60185805a8039202f7091b00bdc002402f7000100bdc05ec030b077b00c2c1b6c030b072100c2c1d1c030b071500c2c1dcc0fd1017b848a805ee1236017b83cc805ee0942017b8363805ee0f0a017b838d805ee0eba017b83f4805ee0e02071480bcc1fd402f3079900bcc247402f306e70416405ce12b2017384af805ce12620173835a805ce127a017384b3805ce12ca01738096805ce026a0173806b805ce122a017384b7805ce02e6017980a2805e602d201798490805e6081e0179846a825e202e7093100b9c1ad402e7093d00b9c256402e7000900b9c000402e708eb00b9c017402e7006300b9c255402e7096b00b9c1dec02e7074700b9c038c02e7029700b9c12ac02e704a700b9c1f8c02e7052f00b9c146c02e7077700994051602f6014580ba80516019e014580d78050a026b0965009ac246c026b0799009ac1284026b035d009ac1f9c026b0913009ac0abc026b0981009ac1c1c026b0973009ac2554026b06c7009ac0174026b0721009ac25bc026b0405009ac0264026b0169009ac05cc014900cd831a8033612ce00cd83258033612be00cd80478033612ca00cd809680336044600cd8498803360d6a00cd849e803360c9a00cd84ac803360c4200cd8055803360d5e00cd8356803360c4a00cd80db80336014200cd800480336000200cd848c8033612f600cd84ae80336018600cd8066804d6026a014583a3805160f8e014583e48051612de014584bc80516081e0145804f8051602d2014580bc803ca026b097b009ac2574026b0959009ac246c026b0771009ac1e2c026b07c1009ac1f94026b013f009ac25bc026b0981009ac027c026b0955009ac0174048100cd831a8033612ce00cd83268033612b200cd84bd8033612ba00cd806180336123200cd80478033612ca00cd811180336126200cd835a8033604c600cd849e80336127600cd83258033612be00cd83108033601da00cd805580336011200cd8357803360d5a00cd831280336036e00cd80508033612ea00cd84ab80336001200cd800080336005600cd848a803360fba00cd83ad803360e8e00cd83c2803360f8600cd83c5803360d7a00cd84bc80336037a00cd809f8033612da00cd84b480336049600cd81368033601b600cd80b080336019202488047c18d4011f09310047c1ad4011f093d0047c1884011f00890047c1abc011f06ad0047c246c011f00650047c0024011f05cf0047c1734011f00010047c12ac011f04a70047c2414011f05fd0047c17ec011f08ef0047c1484011f00cd0047c0b2c011f092b0047c023c026b051f009ac2604026b01fb009ac035c026b08cf009ac1f24026b07c303a34035e001200d783fa8035e124a00d783af82232011f00650047c2414011f00cd0047c0b2c011f092b0047c25cc011f05cd0047c173c011f05fd0047c17ec011f05210047c25bc011f09210047c23bc011f06350047c24c4011f06b50047c24f4011f064b0047c257c011f09670047c1934011f09590047c1884011f00ab0047c0224011f06af0047c1ab4011f01b70047c0284011f091b0047c0024011f07f50047c1e64011f04a10047c25ec011f05130047c233c011f09550047c2494011f005d0047c0b4c011f088d0047c0294011f02fb0047c1cf4011f076f0047c1d7c011f00d90047c051c011f01cd0047c0934011f02c10047c04cc011f035d0047c1f9c011f08f90047c1c1c011f06c70047c023c01af0241006bc035c026b095b009ac0674026b0579009ac071c026b021d04b44023e0c6a008f84988023e0d6a008f849d8023e127a008f83568023e0d5e008f848d8023e06ba008f83f38023e0e0e008f84b68023e04da008f81308023e122e008f84b78023e04c6008f84b38023e0c9a008f84ac8023e0c42008f80768023e0156008f83258023e036e008f84ba8023e12ae008f80158023e018a008f809a8023e019e008f819a8023e066e008f819c8023e004a008f817b8023e052a008f804780516068a02be809ac257c026b01af009ac02d4026b0143009ac256c026b01c1009ac1ec4026b0249009ac124412ed) (ReplayFast.packedGroup 3 0x1358110804d612aa013584b7804d601020135804b804d6014e0135807e803e2019b09350066c2514019b06b50066c24f4019b09690066c25dc019b09630066c246c019b00090066c1fe4019b09670066c035c019b01db0066c0874019b00cd009ac25e4026b0173009ac232c026b0927009ac2274026b0921009ac1dd4026b07e9009ac0804026b0297009ac244c026b0973009ac2554026b0491009ac0fcc026b010d009ac105c026b0425012440336043a00cd80ed80336094200cd83cc80336127a00cd83638033612ee00cd848a80336123600cd83fa803360b9a00cd82a480336091600cd8066804d612be013582f2804d60bce0135848e804d611d601358418804d6055e013580e7804d612b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcd83368033612b600cd83358033612c600cd833780336037200cd848a80336014200cd848d80336001200cd83cc803360ba200cd82e680336000200cd8250803360d8e00cd8066804d6129e013580a7804d60c86013583a3804d60f0a0135847a804d60a9a013583cf804d6039e013584ae804d6052e01358489804d60e3601358081804d601b6) (ReplayFast.packedGroup 1 0xcd803280336011e00cd835c803360cae00cd849a80336128a00cd835a80336127a00cd849d8033612d2))))
def a15 : List (Nat × Nat) := [(71,0xf807083501820b9058028c0f0041), (102,0x10007c03841bc0d906a03201820b005182800f0041), (107,0xf807b836416c0a3), (162,0x4bc15009802c00e00600290130080032008), (188,0x1f00e906c83141500a3)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9814b803660b3a00d984898036612aa00d980608036600be00d980678036601b200a48066c0284019b09450066c1ad4019b06390066c023c019b06a50066c02ac019b06b30066c1aac019b06b10066c241c019b091b0066c24f4019b00650066c0024019b07990066c1744019b05cf0066c1734019b00010066c1284019b01090066c198c019b06610066c23e4019b07910066c1d1c019b00e90066c23dc019b01e50066c040c019b00cd007fc245401ff075b007fc1d7c01ff0761007fc1dec01ff07e9007fc0a5c01ff0645007fc25ac01ff06c7007fc244c01ff0955007fc259c01ff005f007fc1c6c01ff096f007fc034401ff08fd007fc15e401ff05a9007fc256c01ff08ef007fc02d401ff00a5007fc0364019d00d180f28034611ee00d184ae80346018600d1811280346012e00d18068803fe01fe00f88066c0284019b09450066c1ad4019b06390066c023c019b06a50066c1aac019b00650066c173c019b05d10066c0424019b06630066c1984019b093d0066c1ac4019b06b30066c1e44019b00e90066c23dc019b01030066c0794019b00010066c0024019b07470066c23e4019b00ab0066c241c019b091b0066c02a4019b00cd0085c0abc021709730085c0d74021709190085c25ec021707c90085c2574021709790085c0fe4021700f10085c030c021700f70085c12340217025301244040e0012010383cc8040e0ba2010382a48040e01da010383198040e0376010384558222201db00010076c128401db00c10076c16540a9500e98000803a6001200e983a3803a611f200e9848d803a60f3200e98255803a6094200e984ac803a60efa00e98066803a601d200ed81ae803b60e0e00ed8363803b60dca00ed82b6803b60ade00ed82ca803b60a9e05848074c000401d300090074c1d1c01d3077d0074c23e401d304ab0074c25ec01d307690074c161401d3053d02b840336123600cd83f380336048607e48050c24cc01430109049a4023e0152008f804780282015301b900764023e011e00a98074802a6019a00a9847f802a6015600a98315802a60cda00a9832b802a612b600a9849a802a6021600a98086802a6128a00a984ac802a612aa00a9835a802a60ae200a9849d802a6127a00a984c0805da0143008f0050c03a4014300cd0050c0284015300650054c1fd4015307990054c1734015305490054c129c015304a10054c02a40207062b0081c1a9c020706570081c24d4020709450081c1ad40207093b0081c24f40207010300bdc23dc02f7057100bdc15b402f708eb00bdc05dc02f702af00bdc260402f706e500bdc138402f7090100bdc179402f7091d0418405de11ea01778047805de01d201778066805de123601778032805de000201778253805de03f6017783f3805de01e2017784bd805de0ed2017784a781552020700650081c02840207008f0081c03a4020700a90081c195c020709350081c2514020706b50081c24f4020709690081c19bc020709770081c19b40207095b0081c1a9c020700cd0081c246c020709590081c07940207010300bbc255402ef098100bbc07ec02ef07e700bbc25e402ef03f900bbc03c402ef097b00bbc111c02ef01f104ae4040e00ca010380508040e011e010380748040e0152010383368040e12b60103805a8040e03ca0103832b8040e12d2010383358040e12c6010383538040e019a0103848d8040e010201038081805de02ee017b8075805ee01ca017b806d805ee122e017b84ae805ee12f6035c80bbc019402ef00a100bbc023c02ef00e900bbc02a402ef066d00bbc256c02ef066b00bbc258c02ef008100bbc23c402ef066f00bbc25dc02ef06a700bbc033402ef091b00bbc03bc02ef025100bbc028c02ef091300bbc07ec02ef097900bbc0fe402ef048b0124402a60b9e00a982e6802a60d7200a982e1802a60b7600a982e3802a60b9200a984ad802a612ba00a984ac802a612aa00a9809a802a6016a00a98144802a601d600a98077802a6020600a98054805de11de0177804a805de0bfa09648081c1734020705490081c23ac0207005d0081c179c12bd00f18004803c60fea00f183648259a01d300a10074c019401d300090074c1fe401d307f50074c1e6401d305cf0074c152401d3092d0074c1aa401d308e50074c239c01d308df0074c02ac01d300ed0074c25dc01d309730074c0b2c01d309790074c0fe401d3058d0074c091401d304470074c042401d3090b0074c258c01d301490074c07d401d306c904b340336011e00cd848a8033601e200cd80508033600ca00cd84ba8033612ae00cd800480336000200cd8015803360d7200cd8066803a6037200e98335803a60cda00e98337803a60cae00e9848c803a612f600e983f0803a60eb600e984b1803a612b600e984bb803a6126a00e984b4803a612ba00e983a3803a6128a00e9806d803a6044200e98081803a60f8600e9835a803a612f200e9849d803a6127a00e98131803a6091600e98223803a602d200e980b9803a601d201778075805de06b601778476805de007201778040805de12da017784aa805de0d7a01778296805de0f0a017782b2805de047201778170805de03c6017780648092202e7019d00b9c069402e701f300b9c09740491016980fe805a604a2016980f9805a6032e02488078c019401e305cd0078c152401e308ff0078c1a9c01e305c30078c16ec01e305c70078c172401e300ed0078c256c01e3095d0078c256401e309550078c079401e300b50078c0a2401e301350078c03ac01e300f100b4c033c02d308eb00b4c017402d305e704af404d60ba2013582e7804d611f20135806d804d60cc609688066c023c019b00a10066c0194019b06b90066c06e4019b066b0066c19b4019b066f0066c195c019b09630066c256c019b09770066c24d4019b09450066c1ad4019b093b0066c24f4019b00cd009ac1af4026b06eb009ac1e0c026b096d009ac047c026b0959009ac0fdc026b0087009ac0d6c026b0153009ac042c026b00b5009ac057401c9) (ReplayFast.packedGroup 4 0x1b300cd006cc028401b30945006cc1ad401b30639006cc023c01b306a5006cc02ac01b306b3006cc1aac01b306b1006cc246c01b3093d006cc02a401b30799006cc000401b304ab006cc128401b308f9006cc036401ff0959007fc1e0401ff0783007fc1e2c01ff0777007fc25ac01ff06c7007fc080401ff07e9007fc0a5c01ff0973007fc1c6c01ff0709007fc1c2c01ff096f007fc03a401ff00ff0081c161c020708fb0081c14f40b3900ff84aa803fe0f1600ff848d803fe0eee00ff83f4803fe122600ff83c8803fe11f200ff8483803fe0af600ff8283803fe010200ff807f8040e0146010380538040e00c20103804c8040e12be010383018259201ff0903007fc002401ff0799007fc174401ff0549007fc03bc01ff015b007fc03ac01ff00c1007fc06bc01ff01b3007fc18cc01ff0153007fc222401ff03f3045b403a60b9e00e982a4803a60bd20962806cc245401b300cd006cc028401b30945006cc1ad401b30639006cc023c01b306a5006cc02ac01b306b3006cc1ac401b30907006cc246c01b3093d006cc019401b308f7006cc079401b300d90074c1cf401d3078b0074c1ddc01d307850074c1bc40fd100d9847b8036611f200d9848a80366123600d98004803660f3200d9800080366095600d98250803660e8e00d982c1803660b0200d983ad803660ec200d983bd8036611f600d9847e8036612d600d98363803660b5200d983d78036611de00d9815e803660fd2))
def a16 : List (Nat × Nat) := [(71,0x7c03841a80c1058028c0f0041), (80,0x6ec182041), (84,0xf805181e008203d), (102,0x3e01c20c105d828c0f0041), (104,0xf805182780f0058027810406e02000d0064022008), (108,0x7c03841b20c1051826c0f0041), (116,0x3e01d80bc05182300f002c), (118,0x1ba0d4051826c130095), (120,0x3f81f00be05c028c0f0036), (154,0x7c02f81780a303c007c03a01b), (180,0x47417408003d010407c03c01d80c004001a), (185,0x2e810007a02080f807803b0180080034015)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cd0068c124401a306330068c248401a300c10068c105c01a3041d0072401760142005d84a2801760d6a005d849e801760942005d83cc801760c72005d8363801760dc6005d804f801761302005d84aa8017612da005d804180176055e005d84b9801761226005d80668017612d2005d8047801760d4a005d8055801760d56005d84838017600ca005d8054801760ba2005d82e680176043e005d810e801760442005d84b28017612ce005d84ae801760bfe005d8244801760c86005d84b180176023e005d82a68017607ea005d80a98017612b2005d80ad8017600ba00a2804fc017c013f00cd004fc25a4013f00a1004fc2514013f06b5004fc18e4013f008f004fc1a94013f00ab004fc1acc013f06ab004fc1ac4013f0907004fc246c013f093d004fc0194013f00a9004fc0024013f07f9004fc1e64013f05d1004fc1734013f0549004fc0004013f04a1004fc256c013f009f0068c1d1c01a300d1006cc0d7401b307e7006cc245c01b30707006cc1ec401b30913006cc0abc01b30981006cc25b401b306c7006cc25dc01b30227006cc25cc01b30955006cc1c8401b30633006cc124401b303f1006cc25bc01b3053d006cc166c01b30853006cc256401b300e9006cc079401b30085006cc035401b30249006cc087401b30221006cc259c01b3095d006cc154c0c8500d5812680356056600d5821280356014e00d5815580356056e04168068c000401a300090068c028401a309450068c1ad401a306390068c027c01a307470068c256c01a3005f0068c033401a309690068c023c01a306a50068c02ac01a306b30068c1aac01a306b10068c241c01a3091b0068c098c01a3093d0068c24ec01a300650068c02a401a309750068c255c01a305d10068c152401a3002b0068c246401a3097b0068c1f2401a307c70068c257401a309790068c0fe401a300f10068c25bc01a301db0068c034401ab07e5006ac1ebc01ab07b1006ac25b401ab0977006ac089c01ab026d006ac122c01ab0633006ac092401ab00c1006ac14f401ab00c9006ac256401ab00e1006ac037c060100d184bc80346123200d18055803460c7200d1849e80346015200d1848980346055e00d183ef8034612e600d1824680346080200d1812480346020e00d1821280346124e00d1822380346082e00d184bb80346123e08b6804fc256c013f005f004fc0284013f0945004fc1ad4013f0639004fc023c013f06a5004fc02ac013f06b3004fc1aac013f06b1004fc241c013f091b004fc24f4013f0065004fc02a4013f07a3004fc1f94013f035d004fc0abc013f0981004fc25ec013f0719004fc1e2c013f07c3004fc25cc013f0955004fc2574013f096f004fc0b34013f0979004fc0fe4013f00f1004fc1234013f0097004fc2564013f01db004fc0924013f0253006e4017e0142005f84a28017e0d6a005f831c8017e011e005f83528017e0156005f83598017e0d56005f83588017e120e005f848d8017e127a005f80328017e0152005f80048017e0002005f848a8017e01b2005f802f8027e013e00d184ad8034601a200d583a3803560f4600d583f480356059a00d5809f8035612f600d583e1803560f1200d584ac80356018200d580068035612ba00d584bc8035607f200d580788035603ca00d580618035601aa010381278040e0492010382458040e117209768068c246c01a307990068c128401a3075b0068c1dec01a307e90068c1ebc0d8d009f802f8027e0142009f84a28027e0d6a009f831c8027e011e009f83598027e0d56009f83588027e0d4a009f848d8027e127a009f80048027e0f32009f82e88027e0a92009f80008027e0942009f847d8027e013e00d183f48034601a2010383a38040e0f02010383bd8040e12b2010383638040e016a010383d68040e0a9601038113818ca01a307990068c174401a305490068c000401a304a10068c1e7c01a307a10068c1b1c01a302270068c1e0c01a306330068c03040a95009f80668027e12d2009f80508027e128a009f835a8027e0c72009f80478027e0d4a009f80558027e0d66009f83558027e0d62009f84838027e127a009f849d8027e00ca009f80048027e0002009f848c8027e12f6009f83ad8027e12ba009f83a38027e026a009f81108027e0f82009f83e18027e0f12009f84b78027e12f2009f80788027e129e009f80688027e01ea009f804f8040e012e010384b28040e0c0a09548068c25a401a301950068c076c01a3095d0068c088401a300ab0068c18e401a3093d0068c02a401a307990068c128401a301ff0068c094c01a301f30068c092401a302030068c058401a306c70068c030c01a3078304ac4017e01b2005f848a8017e0142005f84a28017e0d6a005f831c8017e011e005f83528017e0156005f83558017e0d62005f849e8017e00ca005f80048017e0f32005f82e88017e0b9a005f80008017e0942005f84c08017e0dc2005f83f08017e0fc6005f84aa8017e12d6005f83638017e0e36005f83858017e12de005f807f8017e0206005f83a38017e0f02005f83af8017e0ec2005f84ac8017e0266005f83228017e00be00d184ae8034612ce00d1809a80342020700a10081c2514020706b50081c24f4020706390081c2604020709550081c023c020706a50081c1284020707990081c1b84020706c70081c1c240207070b0081c03a4020706b10081c0364020707e30081c03fc020700810081c1c6c0207096f0081c1bfc0207096b0081c0abc020709730081c1f84020709130081c2454020700cd0081c02ac020709070081c0194020704ab0081c129c020702fd0081c1cf40207079b0081c1e14020709270081c03bc0207095d0081c04cc020705ab0081c1534020708ef0081c1474020709670081c029c020706030081c076c020701470081c257c0207011f0081c0184020703d5009e403be11f600ef84aa803be12d200ef8055803be015200ef809a803be044200ef804b803be014e00ef80778040e03f2010380758040e033a01f2807fc168412b5) (ReplayFast.packedGroup 4 0xdf83cc8037e0d8e00df83908037e12de00df802e8037e01a200df80ed8037e01b200df82488037e12ee00df83d08037e0e8e00df82468037e12f200df80668037e12d200df80ca8037e0dca00df83718037e0fbe00df802f8037e0d6600df83558037e0d6200df80328037e0ff200df83fa8037e0ba200df82a48037e120600df84288037e01be00e1831980386037600e1845580386119e00e18466803860ede00e184908038610ba00e182bb80386091200e184ac80386023e00e1805a8038602a600e180df806d201bf0977006fc128401bf0799006fc028401bf0945006fc1ad401bf093d006fc18e401bf06c7006fc1c8401bf096f006fc1b9401bf009f006fc260401bf0955006fc25b401bf0083006fc244c01bf08fb006fc017c01bf00cd006fc023c01bf06b3006fc1aac01bf06b1006fc1a9401bf0907006fc019401bf0001006fc030401bf000d006fc152c01bf08bb006fc23dc01bf056f006fc249c01bf054f006fc03bc12b900d9806a8092201a3009f0068c028401a309450068c1ad401a3093d0068c18e401a309810068c255401a307070068c25b401a300830068c1f7c01a309170068c0abc01a309730068c244c01a308fb0068c023c01a306a50068c02ac01a306b30068c1aac01a309070068c019401a300a90068c002401a305d10068c173401a305490068c000401a309670068c03c401a306410068c24ac01a3088b0068c1d1c01a307a10068c1dd401a309770068c089c01a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdf81578037e12e600df80548037e011e00df84838037e0d4a00df80558037e122600df84c08037e12aa00df848b8037e0e0e00df84b68037e013e00df80418037e0942) (ReplayFast.packedGroup 0 0x37e000200df80048037e014200df84a28037e0d6a00df831c8037e127a))))
def a17 : List (Nat × Nat) := [(46,0xf807083441980c105181e008203f), (47,0x3e01c20d9060828c0f0041), (79,0x3e01c20c105181e008201c), (104,0x1f00e106e83441820a303c01b0082036), (106,0x5041e00cc04802000e206c02e014009e04d018008002200c), (108,0x1e00cc04802000e206c02e014009e04d02080f8078038018008002200c), (111,0x1f00e106e83441820a303c01b008202d), (127,0xf806e02f01460a004d02300f001c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66f0061c195c018700c3006dc258c01b70977006dc25a401b70359006dc039401b701af006dc06cc01b70159006dc07bc08ad00d980f28036603c600d9811c8256201a3005d0068c25c401a300650068c24b401a304930068c125401a309770068c25cc01a3066f0068c18540d7100cd802e8033612e200cd80878033611f600cd805480336036e00cd8310803360c4e00cd8326803360d5e00cd8325803360d5600cd80448033612b200cd84af80336029600cd805a8033601ca00cd80ae8033604a200cd812480336057600cd82498033612e600cd84bb80336117600cd848f80336109200cd84b180336023e0152804bc0174012f0971004bc043c012f08fb004bc0194012f00a9004bc2574012f009f004bc025c019b036b0066c0da4019b09790066c030c019b00d10066c033401b301b7006cc189c01b306af006cc1aac01b30089006cc092401b3014b006cc094401cd00d184b780346123200d1802e8034612e200d180878034611f600d1805080346128a00d1835a803460c7200d1849e80346015200d183cc80346094200d1849680346092600d1824a8034606ea00d181bb8034612ee00d184b98034601ce00d1830a8034610aa00d1839580346056200d181168034610de00d184388034612da00d18363803460dba00d1848f803460e2a00d1848780aaa019b00650066c2574019b009f0066c0174019b09710066c043c019b08fb0066c02a4019b00cd0068c256401a301e50068c02d401a302490068c094401d500cd80328033612ba00cd804f80336018600cd84ba80336014200cd84a2803360d6a00cd81318033600ba00cd84b880336012e00cd81b08033612ae00cd81b28033605ee00cd82288033606d600cd84bc80336021e00cd847d803360c7200cd849e80336127600cd805480336019600cd80f180336049200cd80a88033604a200cd812e80336125200cd82728033601d600cd84b480336033a00cd80b98033603ee00cd84938033607d2044e8065c257c01970611011c4030e00ba00c384b88030e021e00c3847d8030e015200c383108030e0cde00c383528030e12ee00c382498030e06b200c380738030e04a200c381248030e03ca00c380f18030e04720958804fc036c013f0135004fc195c12d1009784ae8025e00ba009784b88025e021e009780548025e012e009f84b98027e092a009f80658027e01ee009f80418027e00ba009f84b88027e021e009f84ae8027e0152009f804b8027e12e6009f824a8027e0196009f807b8027e11ea009f80328027e011e009f80618027a019708fb0065c0404019702530065c03ac019701a501244027e12b2009f82e28027e00ba009f84b88027e012e009f84b98027e092a009f84ae8027e021e009f847d8027e0142009f84a28027e0d6a009f81328027e04c6009f849d8027e0152009f84ba8027e12ae009f80ed8027e0492009f81288027e04a6009f812a8027e01ce009f80758027e01ee009f81a98027e06ae009f80608027e035e009f805d8027e11ea009f80658027e05ee009f82ba8027e12fa009f81828027e11d6009f84af8027e04f2009f81ea804f2012f095d004bc0174012f0971004bc043c012f0065004bc02a4012f0615004bc017c012f0101004bc0944012f00f7004bc23d4012f0083004bc023c012f01db004bc030c012f0249004bc2564012f092d004bc124c012f05c5004bc25dc012f066f035c4023e0ba2008f82e68023e0c8609668041c1934010706350041c2564010700c304b34017e0c2a005f847d8017e01ce005f80758017e06b2005f805a8017e12ee005f84ac8017e0cde005f84718017e0c9a005f82e281ae200bb00a1002ec251400bb06b5002ec18e400bb0065002ec02a400bb0009002ec000400bb091b002ec023c00bb0907002ec1a9400bb06b1002ec1aac00bb06b3002ec02ac00bb005f002ec027c00bb08fb002ec0174010701fb0041c1f9c010707e50041c25e4010703f90041c03c4010709190041c25ec010709170041c1e74010701db0041c2574010707470041c04d4010707c70041c25bc01070083004bc039c012f0101004bc0944012f00f5004bc0924012f00970066c1234019b09550066c185412e5008380328020e0142008384a28020e0d6a0083831c8020e011e008383528020e013e008383588020e00be008383598020e12360083802e8020e0fce008384bd8020e12ba0083809a8020e0d56008380fd8020e01e2008380ed8020e1232008381fc8020e12f2008380668020e12d2008380558020e120e008381318020e1276008380548020e12ea008384ab8020e00560083801c8020e0192008381248020e091a008384b98020e0c1a0083830a8020e12c6008380408255200bb009f002ec017c00bb00cd002ec25a400bb00a1002ec251400bb06b5002ec18e400bb008f002ec1a9400bb00ab002ec1acc00bb06b1002ec241c00bb091b002ec24f400bb0065002ec244c00bb0981002ec255400bb005d0041c0d74010709190041c25ec010707190041c25740107096f0041c04d4010702210041c025c010700f50041c03f4010700a70041c23b4010700810041c020c01a300e90068c1c2412d9005d805080176128a005d835a80176127a005d831c801761302005d84aa80176055e005d84b980176013e005d847d80176011e005d8352801760956005d8250801760e0e005d84b6801760106005d82858017600ba00d1848f8034607ea00e8802ec028400bb0945002ec1ad400bb093d002ec1c1c00bb005d0068c128401a307990068c18e401a306c70068c1c8401a3096f0068c260401a3009f0068c23ec01a304ab0068c255401a3096d0068c020c01a3050b0068c1f7c01a309170068c0abc01a309730068c244c01a3008f0068c1a9401a300ab0068c1acc01a309070068c019401a300a90068c1fe401a307f50068c034401b301db006cc036401bf0491006fc123401bf0977006fc25e401bf00df0070c258c01c300e90070c17fc01c308ad0070c259401c308cd0070c101410b9) (ReplayFast.packedGroup 3 0xa9006fc017401bf0971006fc043c01bf00d9006fc092401bf00c3006fc1ae401bf00a1006fc251401bf06b5006fc18e401bf0251006fc036c01bf0977006fc236401bf0979006fc238c01bf0973006fc0b2c01bf0403006fc241401bf00f1006fc096401bf08fb006fc174401bf0549006fc039c01bf00e5006fc23e401bf00c1006fc02d401bf0633006fc256401bf08a5006fc22bc01bf00cb006fc06f401bf0407006fc04b401bf0969006fc052402dd00db847d8036e0ba200db82a48036e125200db81ac8036e044e00db80728036e11e606328061c1184018702570061c0944018700970061c16e4018700cd0061c03440187005d0061c25c40187010f0061c23ec018700a90061c19ac0187))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc382e68030e0a9200c3806c8030e049200c381288030e084a00c380618037e0d7200df806d8037e12ee00df846c8037e11c600df84bc8037e059600df84b98037e080600df806f8038606ae00e184b6803860d7a00e184b58038605b600e1820a80386123a00e181ea803860bca095e806fc033401bf0065006fc025c01bf05b9006fc034401bf) (ReplayFast.packedGroup 1 0x30e012e00c382dc8030e019a00c380688030e00ba00c384b88030e021e00c380508030e128a00c3835a8030e0c7200c3849e8030e127600c380328030e0152))))
def a18 : List (Nat × Nat) := [(46,0x1f00e1060828c0f0041), (47,0x2380f8078830417c0a304881e00c203c010007403400c), (65,0x3e01820b905181e003e017), (71,0x3e017c0b805182580f0036), (75,0x3e01820a304f02440f004101f00c003a00c), (79,0x7c030417c0a303c007c03a01b), (97,0x3e01820b005182440f004101f00c003a00c), (101,0x7c03041700a304c82440f0028), (102,0x1f00c105c828c0f004101f00c003a00c), (104,0xf806082e01460a004882040f0041), (108,0x7c02e01600a304881e0082039), (109,0x8e03e01a80bc05c028c0fa06101e008003a00c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9730068c105401a304170068c247401a303f50068c122401a3096d0068c0f5401a306bd04b540226091e0089824a8022612f20089842b825ca0107005d0041c25c4010700a90041c06dc010706350041c192c010709670041c257c0107021d0041c0aec010702490041c25cc0107048f0041c215c12f1005f802e8017e12e2005f80328017e0152005f82e78017e0b9a005f802f8020e12b6008383368020e0156008380688020e036e008383138020e0d5e0083831a8020e0c96008383558020e0112008384b38020e12be008380298020e043a0083806f8020e1206008380c38020e023e0083806d8020e12ca008382fe8020e11de008382898020e0a2e008384ae8020e12de008380418038606d200e180798038602be00e181298038602a600e1812480386123e00e182498038611760976806fc173c01bf0549006fc258c01bf04ff02f64036e01a200db83258036e12be00db831a8036e12ce00db80968036e030200db84828036e00be00db84ad8036e0cda00db83558036e00a600db810e8036e032a00db80448036e0d5e00db80db8036e015600db802e8036e12e200db80328036e015200db84818036e023e00db80a48036e01ba00db80ac8036e091e00db80be8036e03ae00db84bc8036e02de00db80e48036e124200db84928234201a3005f0068c256c01a3066d0068c02ac01a305bf0068c019401a300a90068c174401a305cf0068c034401b70097006dc036c01bf06b3006fc182c01bf0615006fc181401bf0611006fc258c01bf0973006fc259401bf095f006fc078c01bf011f006fc037401bf0969006fc198c01bf0579006fc257401bf0229006fc092401bf0257006fc054c01bf091f006fc0fcc01bf03f5006fc25dc01bf096d006fc1ed401bf0501006fc167401bf000d045940376043e00dd80a480376049200dd812b8056201b7005f006dc256c01b7066d006dc16fc01b70097006dc034401b700ab006dc028401b70945006dc1ad401b70065006dc02a401b705cf006dc152401b700d9006dc1ae401b700c3006dc014c01b70109006dc087c01b70249006dc037401b70257006dc25cc01b700db006fc237401bf08e3006fc25e401bf00f1006fc25dc01bf0447006fc07d401bf0149006fc17b412c500dd806c80376015600dd84ad80376015200dd82e7803760a9200dd81248037604ae00dd812e8037601b600dd806e8037e0bda0962806ec256c01bb0639006ec24f401bb0799006ec128401bb0903006ec052401bb0155006ec056401bb01d3006ec0fcc01bb019b006ec1b1c01bb0977006ec07dc01bb07b5006ec23e401fd00db831c8036e127a00db83cc8036e094200db82808036e09fe00db83638036e12c600db80a48074a00a700650029c25a400a70053006dc174401b705cf006dc198412d100c380558030e00ba00c384b88030e00ca00c380548030e0ba200c382e78030e0b9a00c384b28030e0bf600c382fe8030e124200c382898030e0a2e00c384ae8030e12de00c381b48030e018600db84b98036e059600db81678036e11b200db845e8036e12ee00db81228036e082e00db82128036e049200db81108036e0cc209688061c0194018700a90061c0024018707f90061c2374018708e30061c25e4018703f90061c25dc0187058d0061c111c020d009780508025e128a0097835a8025e127a009780328025e0b9e009782e68025e120e0097835c8025e020a009784b28025e060e009782fd8025e10ce009784328025e0912009780c38101a00bf00a1002fc251400bf06b5002fc025c00bf0907002fc030c00bf005f006dc05fc01b70105006dc19ac12c5005f80618017e012e005f81188017e120e005f802e8017e12e2005f80878017e0142005f84a28017e0d6a005f849e8017e00ca005f80548017e0b9e005f82e68017e12ca005f81838017e0bf6005f82fe8017e10ae005f84778017e0a26005f84bc8017e12ba005f81b58017e013e005f807a8017e0202005e8061c025c018702310061c241c0187005d0061c25c40187010f0061c23ec018700650061c02a4018705cf0061c1734018706210061c189c0187064d0061c1abc018706350061c192c018700890061c2564018709670061c257c0187014b0061c02d4018701810061c063c018700e50061c2594018709730061c0404018705fb0061c17f4018708570061c2164018708ef0061c144c018709790061c037412dd009780328025e0ba2009782e78025e012e00c380668030e018600db831a8036e0d5600db80448036e12ce00db810e8036e0cc209688066c0194019b05cf0066c1734019b06a50066c195c019b09690066c087c019b02210066c2594019b095d0066c144c0bf900c3804b8030e07f200c3811a8030e00ba00c384b88030e021e00c3847d8030e014200c384a28030e0d6a00c3831c8030e00ca00c380548030e0ba200c382a48030e000200c382508030e018600cd84bb80336044e00cd81ac8033601b600cd83198033602ba00cd822d80336018200cd82a5803360b8a00cd806580336019a00df83058037e0c2a00df84b18037e12e600df81f98037e023e01528066c25dc019b07f90066c1e64019b05cf0066c1524019b06b90066c2374019b09730066c0914019b090b0066c114c019b09630066c06c402a500c381fc8030e014200c384a28030e0d6a00c3849e8030e127600c380328030e11b200c382728030e12d200c3810f8030e044200c384b28030e12ba00c383028030e0b7206b8804bc0174012f0971004bc043c012f00a1004bc2514012f06b5004bc18e4012f093d004bc24ec012f0065004bc02a4012f00970061c16e4018700cd0061c0344018700c3006fc1a9401bf060b006fc185401bf0605006fc184401bf0963006fc25cc01bf0965006fc257c01bf01e3006fc047c01bf0249006fc094401bf0255006fc095c01bf00db006fc056401bf0153006fc25dc01bf0149006fc0fd401bf0969006fc25b401bf04e5006fc1af401bf00f1006fc25ac01bf012d006fc0f540281) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdb816f8036e01b600e1805180386014e00e180308038611de00e184b5803860bee00e1835e80386124200e184b68038601a200e181fa8038608460152806dc257c01b7011f006dc25cc01b70903006dc051c01b7015b006dc106c01b70153006dc034401b703f5006dc104401b7096d006dc04f401b706bd006dc018412d50083802f8020e12aa008380c48020e12ca0083802e8020e12e20083808a8020e0142008384a28020e0d6a0083849e8020e1276008380328020e0152008382e78020e0b9a008380298020e0bf6008382fe8020e1242008384778020e0a42008384b78020e05a2008380538020e049a0083820d8020e010600db80448036e01a200db842b8036e12f200db8222803c201a3) (ReplayFast.packedGroup 2 0x36e00be00db84aa8036e031200db84818036e12ca00db802e8036e12e200db808a8036e014200db84a28036e0d6a00db849e8036e127600db80328036e015200db82e78036e0b9a00db83558036e0c0600db83038036e12be00db84b98036e03c600db808f8036e092a))))
def a19 : List (Nat × Nat) := [(41,0x7c03041780b005181e008203a), (47,0x3e01820a304881e008200c), (65,0x1f00c105e02c014607802080b805a00c), (68,0x7c03bc15e0a304081e00c2041), (75,0xf806082f01700a305001e0082031), (97,0x10107c03041780b0051824410007802080e006002e), (102,0x7c030417a0a304881e008203f), (104,0x5c01f00f006283041700af05182000f006e028011406002d), (109,0xf806082c414607802080b805a00c), (110,0x56020008203c01d80e006002f016809004000c), (111,0x7c02f01600a304e82440f002c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa382558028e094e00a382508028e014600a7805380346007e00d1801980346011a00d184dc80346136a00d184de80346136e00d184e0826ea00b7005f002dc255400b70083002dc060c00b7005d002dc25c400b70115002dc000400b70957002dc271c00b700a1002dc251400b706b5002dc18e400b70263002dc284400b70799002dc099400b70a2b002dc002400b70975002dc292c00b70a53002dc221c00b70a4d002dc291400b70089002dc28bc00b70a29002dc288c00b70a1b002dc285400b70a0f002dc282c00b70a07002dc262c00b709f7002dc27cc00b709ef002dc27ac00b709e7002dc278c00b709df002dc276c00b709d7002dc274c00b709cf002dc272c00b709c5002dc24ec00b704ab002dc129c00b704a1002dc25cc00b702df002dc016c01a300a30068c029c01a3003f0068c023401a309b90068c26f401a300330068c270401a309b50068c26ec136d00998475802660fea009983cc802660b9a009982a48026612d6009981488026600c2009984188026612be009983258178a00b7024d002d40226147a008983fc802260fea0089851980226146e0089851f802261462008981c6828ea00b7005b0044c017c011309550044c0174011309710044c25cc011302df0044c020c011301830044c0454011300a10044c2514011306b50044c0994011306390044c098c0113093d0044c24ec011309750044c255c011305cd0044c15240113002b0044c056c011303810044c106c01130089004cc105c01330415004cc247c013303f3004cc0fd4013303ef004cc247401330977004cc25b40133066f004cc1af40133096b004cc0f540133028d004cc0f340133095f004cc0dec01330379004cc192c013305e5004cc245c0133033b004cc1acc013308b7004cc026401a303990068c0e8c05ed009980048026600020099817d8026606c6009983a380266112609788044c016c011309030044c25cc0113005f0044c2554011300830044c060c0113005d0044c25c4011301150044c0284011309450044c1ad40113093d0044c24ec011300650044c02a4011304030044c25e401130089004cc1a94013300990068c092401a301a30068c056401a301530068c052401a303f30068c25a401a304e504bb402660106009982018026612f2009984818026600be009984aa8026603060099805080266128a0099835a80266127a0099849d8026600ca0099805480266043e009980b28026612d2009980aa8026609ca009981f9825da0113005b0044c017c011309550044c020c011301830044c0174011309710044c0454011300a10044c2514011306b50044c24f4011300a90044c022401330249004cc087c01330969004cc195c00a5008984818022612e600898054802260fea008983cc802260b9a008982a4802260346008980db8022603c6008980a98022612be00898375802260822008984188179200b7005f002dc255400b7005d002dc25c400b70973002dc0b7c00b70083002dc060c00b70115002dc028400b70945002dc1ad400b70265002dc18e400b7093d002dc24ec00b700a9002dc25d400b70957002dc1e6400b705cf002dc152400b704a1002dc00ac00b70963002dc19ac00b7005b0044c0ffc011303fd0044c1014011303990044c24fc011303a10044c02240133024d004cc0344013305eb004cc014c0133022b004cc087c013306c7004cc137404910089805180226014e0089801f802260066008980468009200b70963002dc017c00b70955002dc017400b70971002dc25cc00b702df002dc020c00b70183002dc045400b700a1002dc251400b706b5002dc099400b70263002dc24ec00b70975002dc255c00b7002b002dc022400b70609002dc257c00b700d1002dc093400b700a3002dc029c00b7005b004cc00fc01330061004cc023401330099006dc009401b7027b013c403460c1200d184af8034603c600d18355803460cd600d1802f8034612aa00d1804180346030600d1802e8034612e200d1808a80346014200d184a2803460d6a00d1831c8034600ca00d18054803460ba200d182e7803460a9200d1800080346094200d18124803460e0600d182d380346043e00d1811180346044e00d184ae8034612d200d184b380346011e00d18319803460cc600d182bc803460a9a00d180608152a0133024d004cc1094013300a3004cc029c01330417004cc10540133003f004cc0234013303ed004cc0f3c01330025004cc0e840731008984b1802260cd60089802f8022612aa0089802e8022612e2008984b98022605be008980418022603060089808a802260142008984a2802260d6a0089831c80226127a00898054802260f32008982e7802260a9200898250802260bd6008982f68022600a60089848f802260e220089810f80226082e008983638022608360089821280226014e008981248022601320089849f813720107005d0041c25c40107005f0041c2554010701150041c0284010709450041c1ad40107093d0041c0194010705cf0041c1734010705490041c12ac010704a70041c1284010709650041c020c011309630044c19ac011305ff0044c014c011304070044c17ec011305fd0044c17b40113091f0044c2484011300890068c23bc01a305210068c1c4401a3096f0068c147c01a3096d0068c142c01a302d10068c16cc01a300d1006dc25cc01b70193006dc029c01b7041b020b40346124200d182ff803460cd600d184b88034610ae00d1843280346109200d184bc803460d7200d184bb8034606ce00d1831a8034606aa00d1820f8259a010709650041c0174010709710041c017c010709550041c0454010700a10041c2514010706b50041c24f40107093b0041c0194010705cf0041c1734010701890041c036c010705fb0041c17f4010700830068c248401a300890068c23bc01a305210068c188401a3066d0068c19bc01a3096f0068c256c01a309770068c0b4401a303590068c029c01a303810068c106c01a3037d0068c034401c303670070c215c12f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5b84e38016e0c72005b81318016e1422005b83cc8016e04ca005b85158016e0012005b84ba8016e1496005b85298016e110e005b85268016e148a005b80448016e145e005b85148016e1446005b850d8016e142a005b85078016e1416005b85038016e1316005b84fb8016e13e6005b84f78016e13d6005b84f38016e13c6005b84ef8016e13b6005b84eb8016e13a6005b84e78016e1396005b84e28016e00be005b84aa8016e00ba005b84b88016e022a005b80418016e0306005b849e8016e012a005b80518016e049a005b80538016e0152005b81248016e036e005a804ac0b5c012b02dd004ac25b4012b06bd04b54016e00b60095804180256014e0095802e8025612e20095802f8025612aa0095808a802560142009584a2802560d6a0095849e8025600ca009580548025603b6009580f28025603c6009584b38025601e2009580478025612b2009584af8025601220095846e8025611ea009582a6802560c26009582b18025612ba0095835c8025602da0095804a8034601f200d1833680346013e095a8053c0284014f09450053c1ad4014f06390053c0194014f00090053c1744014f05cf0053c1734014f00010053c0fe4014f021f0053c088c014f09690053c259c014f06570053c1984014f08990053c18d4014f06410053c190c014f076f03a3402460b9a009182a48024612be00918325802460c2605e68046c12ac011b04a70046c0244011b008d0053c26e4014f09bd0053c27041375) (ReplayFast.packedGroup 0 0x5b80508016e128a005b835a8016e1276005b80008016e12ae))))
def a20 : List (Nat × Nat) := [(45,0x3e01820a304001e008200c), (65,0x3e01820a303c010405c00c), (68,0x1d00e2e0a3), (70,0xaac52b05180bc02200f), (72,0x3e01e20c105182200f0028), (74,0x7c0314146078030814408a011), (76,0xf807803201820a303c0114022009), (81,0x15582200a3048014008a030017808002200c), (83,0x3e01820a303c010407e02f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c7004bc0244012f005b004bc23b4012f05d1004bc1524012f0001004bc256c012f0289004bc2554012f0731004bc025c013b052d004ec1ab4013b05c5004ec18cc013b00c102a54025e12d60097802f8025e094e009782508025e0142009784a28025e0d6a0097849d8025e00b60097801c8025e136a009784db8025e0002009784ab8025e138e0097831c8025e04c6009785088025e0f32009781328025e1456009780048025e12ea009785258025e14a6009784438025e149a009785228025e0112009785178025e1452009785118025e14360097850a8025e141e009785058025e140e009784c58025e13ee009784f98025e13de009784f58025e13ce009784f18025e13be009784ed8025e13ae009784e98025e139e009784e58025e138a009782558025e00fa009784de8025e1382009784dd8025e13720097802c8025e0122009781448025e12aa0097802e8025e12e2009784bb8025e0926009781138025e00a6009780848025e0156009780f18025e1202009780328025e0152009782e88025e0a920097826f8025e0c9a009782e28025e0c660097835c8025e0abe009780618025e11ba009780478025e014e009780a48025e12f200978223807d20123005f0048c078c012309010048c016c012308ed0048c0174012309710048c0284012309450048c1ad40123093d0048c24ec012300a90048c19ac0123066d0048c19bc012306a50048c1a9c012309630048c256c012309770048c021c0123011f0048c061c0123010f0048c0d64012300810048c124c0123096d0048c2554012306bd0048c1cc4012300cd0048c25ac0123052d0048c0924012308eb0048c0954012303830048c04f40123028d0048c0a2c06f1005f802e8017e12e2005f80508017e128a005f835a8017e127a005f80328017e0b9e005f82e68017e12be005f83258017e0c26005f80688017e12d6005f802f80246047a0091811f802460122009783358025e0cda009783378025e0cae009784b18025e12b6009784bb8025e12d2009780bf8025e06b2009784b28025e0bf6009784908025e10b20097842b8025e12de009784bc8025e01e2009781648025e06ce041e8048c017c0123095f0048c192c012305cd0048c1524012306130048c179401230091004bc0284012f0945004bc1ad4012f0065004bc173c012f0097004ec0414013b0965004ec17ec013b05fd004ec218c013b0527004ec101c013b018904aa4017e0142005f84a28017e0d6a005f849e8017e12be005f83258017e01a2005f84b58017e0b9a005f82a48017e0c26005f82f28017e0122005f84758017e00b6005f80328017e0b9e005f82538017e0942005f804e8017e12ca005f82fd8017e0bfa005f842b8017e10c6005f84338017e07f2005f802f8027e080e009f835c8027e0146009f82938138a013b04a1004ec1e64013b00a1004ec2514013b06b5004ec24f4013b0639004ec257c013b064b004ec0344013b06c7004ec25ac013b0091004ec23ac013b0613004ec24ec013b005b004ec00e4013b09b5004ec26dc013b0001004ec255c013b09c7004ec098c013b0a11004ec0994013b0a2b004ec0024013b0975004ec292c013b0a53004ec221c013b0a4d004ec2914013b0089004ec28bc013b0a29004ec288c013b0a1b004ec2854013b0a0f004ec282c013b0a07004ec262c013b09f7004ec27cc013b09ef004ec27ac013b09e7004ec278c013b09df004ec276c013b09d7004ec274c013b09cf004ec272c013b09c5004ec0174013b0971004ec0194013b00a7004ec017c013b00ab004ec014c013b009f004ec238c013b0847004ec1ae4013b0407004ec0524013b00a3004ec2564013b01e5004e4028e12be00a383258028e019600a382de8028e12aa00a380408256a013b0905004ec25ac013b08eb004ec248c013b04ab004ec129c013b04a1004ec2564013b04e3004ec1cc4013b05bf004ec16e4013b0871004ec256c013b095d004ec2484013b007d004ec02d4013b09bd004ec020c013b09c1004ec05d4013b09bb004ec05ac013b009d04dc4027e00be009f80558027e12be009f83258027e00b6009f802e8027e12e2009f80508027e128a009f835a8027e0c72009f80548027e0ba2009f82a48027e12ee009f81138027e0926009f83198027e0182009f804f8028e12b200a380f28028e049200a381278020a013f095f004fc192c013f00cb004fc14f4013f0955004fc0a2412b5008384ac8020e066200ce802fc257c00bf064b002fc016c00bf005d002fc25c400bf00a9002fc19ac00bf066d002fc19bc00bf0963002fc256c00bf0977002fc020400bf010f002fc124c00bf0955002fc08e400bf00d9002fc256400bf0249002fc02d400bf0331002fc093c019d005b80008016e12ae005b84e38016e0142005b84a28016e0d6a005b831c8016e04c6005b85088016e0f32005b81328016e1456005b80048016e12ea005b85258016e14a6005b84438016e149a005b85228016e0112005b85178016e1452005b85118016e1436005b850a8016e141e005b85058016e140e005b84c58016e13ee005b84f98016e13de005b84f58016e13ce005b84f18016e13be005b84ed8016e13ae005b84e98016e139e005b84e58016e138a005b802e8016e12e2005b849e8016e1276005b80328016e0152005b802f8016e12aa005b808a8016e0106005b80c18016e014e005b804a8016e0146005b80ad8016e03f2005b802d8027e125a009f82478027e0926009f824a8027e12f2009f84bb8027e12e6009f83378027e09ca009f84b48027e01c2009f84af8027e0c96009f80488027e11d6009f84af8027e0c26009f84b48027e0cde009f83cc8027e094e009f82508027e01a2009f82718027e0d8e009f835c8027e108e009f82db8027e0b7a009f82b18027e080e009f84ae8027e12b6009f80478027e0292009f804f80396032a01f68070c19bc01c302c30070c036c01c309630070c1834080d00db84818036e023e00db80a48056201a3095f0068c184c0dd5) (ReplayFast.packedGroup 3 0x9f80308027e0106009f83128027e0c9a009f831a8027e0b3a009f84ac8027e12ce009f848b8027e0662009f810e8027e06f2009f81c180922010700910041c014c0107009d0041c02ac0107005f0041c078c0107005d0041c25c4010700650041c02a4010705d10041c1524010706330041c1ae4010700c10041c14f4010708dd0041c020c013f03f9004fc093c0491009d8048802760156009d802f8027603c6009d802e8027612e2009d8054802760ba2009d82a4802760d5a009d82df802760b7a009d82d9802760c66009d84aa8027612ba009d80608027600c2009d8110802760106009d812780922012f00a1004bc2514012f06b5004bc18e4012f0227004bc1284012f0799004bc24f4012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9710041c129c010709770041c089c010704930041c025c0107009d0041c027c010709550041c1cc40107052d0041c23ac010704df0041c19340105009f80488027e00a6009f804e8027e11f6009f80558027e00be009f80f18027e00b6009f84768027e00ba009f84b88027e0142009f84a28027e0d6a009f849e8027e1276009f80548027e012a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4a10041c1e64010700a10041c2514010706b50041c24f4010706390041c1b1c0107096b0041c0244010700530041c017c010709010041c016c010708ed0041c01740107) (ReplayFast.packedGroup 0 0x107))))))
def a21 : List (Nat × Nat) := [(45,0x1f00c105181e008200c), (47,0x3e01e20c105181e0082028), (65,0x3f01f00f106403041600a303c010406002d), (72,0x3e01e20c105e828c0f0041), (109,0x9600f007603001780b405200c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5784ba8015e1496005785298015e110e005785268015e148a005780448015e145e005785148015e14460057850d8015e142a005785078015e1416005785038015e1316005784fb8015e13e6005784f78015e13d6005784f38015e13c6005784ef8015e13b6005784eb8015e13a6005784e78015e1396005784e28015e127a005780328015e01520057802b8016612be00598308801660c06005984aa8016612ca0059804080166012a0059804280166014e005980468016612b6005984b6801660d7a0059804c80166014a00598126801660492005980ed8016603ca005984b380166011e005984ac801660aa20059829e801660e8e005983d28167200af06ab002bc1ac400af06a5002bc241c00af005f002bc128400af00a1002bc251400af06b5002bc24ec00af005b002bc00e400af09b5002bc26dc00af08ed002bc000400af0957002bc271c00af0639002bc098c00af0a11002bc1e6400af0265002bc28ac00af0009002bc25d400af0a4b002bc294c00af0887002bc293400af0a45002bc022400af0a2f002bc28a400af0a23002bc286c00af0a15002bc283c00af0a0b002bc281c00af098b002bc27dc00af09f3002bc27bc00af09eb002bc279c00af09e3002bc277c00af09db002bc275c00af09d3002bc273c00af09cb002bc271400af005d002bc25c400af093d002bc12ac00af04a7002bc078c00af0061002bc015c00b3096d002cc1af400b3096b002cc026400b30063002cc016400f70955003dc256400f709b9003dc181400f709bb003dc259400f709c1003dc029c00f709bd003dc01f400f70069003dc256c00f70151003dc14f400f707b502ce4015e00c2005784758015e03c6005783528015e0156005783558015e0d62005784838015e00ba005784b88015e00be005784b98015e092a005782508015e0142005784a28015e0d6a0057849d8015e00b60057801c8015e136a005784db8015e0002005784ab8015e138e0057831c8015e04c6005785088015e0f32005781328015e1456005780048015e12ea005785258015e14a6005784438015e149a005785228015e0112005785178015e1452005785118015e14360057850a8015e141e005785058015e140e005784c58015e13ee005784f98015e13de005784f58015e13ce005784f18015e13be005784ed8015e13ae005784e98015e139e005784e58015e138a005780548015e0956005782538015e054e005781528015e010a005780438015e00fe005784aa8015e12b6005784de8015e0c0a005784e08015e12ca005784dd8015e014e005784dc8015e04920057802b801ee0706007b84ac801ee06f2007b829e801ee122a056c8030c047c00c301e30030c240400c309030030c1a9400c300ab0030c241c00c3005d0030c25c400c3005f0030c25cc00c304950030c016c00c300a10030c251400c306b50030c24f400c3093b0030c02a400c30061003dc25ac00f706bd003dc25b400f702a5003dc021400f702a9003dc255400f70605003dc259400f700a7003dc092400f70257003dc109400f70255003dc055c00f70417003dc058c0285006180f180186120200618352801860156006184838018600ba006184b88018600be006184b980186092a00618032801860152006182e7801860b9a0061816d8018607aa0061809e80186028e0061812a8018608420061812480186082a00618053801861242006184b2801860bee006183028018611de006180528255200bf04a1002fc028400bf0945002fc1ad400bf093b002fc016c00bf0039002fc26d400bf09b7002fc000400bf0957002fc271c00bf0639002fc098c00bf0a11002fc1e6400bf0265002fc28ac00bf0009002fc25d400bf0a4b002fc294c00bf0887002fc293400bf0a45002fc022400bf0a2f002fc28a400bf0a23002fc286c00bf0a15002fc283c00bf0a0b002fc281c00bf098b002fc27dc00bf09f3002fc27bc00bf09eb002fc279c00bf09e3002fc277c00bf09db002fc275c00bf09d3002fc273c00bf09cb002fc271400bf005d002fc25c400bf093d002fc12ac00bf04a7002fc017c00c309010030c078c00c300910030c02ac00c300830030c241c00c306150030c183400c306070030c255400c309630030c259400c300950030c01ec00c300850030c047c00c3008d0030c26f400c3096d0030c270400c306bd0030c26ec00c3096b0030c26e400c30061004bc04bc012f00a5004bc051c0285008380488020e00be0083802d8020e11da008380458020e030e00828045c173c011705490045c17b412c5008380488020e00a60083802f8020e0942008380508020e128a0083835a8020e12760083802d8020e0072008384da8020e136e008384768020e0002008384ab8020e138e0083831c8020e04c6008385088020e0f32008381328020e1456008380048020e12ea008385258020e14a6008384438020e149a008385228020e0112008385178020e1452008385118020e14360083850a8020e141e008385058020e140e008384c58020e13ee008384f98020e13de008384f58020e13ce008384f18020e13be008384ed8020e13ae008384e98020e139e008384e58020e138a0083849e8020e00ca008382558020e094e0083808f8020e0106008b835e8022e12da008b80428022e010e008b803f8022e12aa008b84ad8022e137a008b82df8022e0e6e008b84e08022e0a5a008b84dd8022e11d6008b826c8022e1372008b84ac8022e01160097831a8025e129e0097835c8025e11ba00f08045c078c011709010045c259c0117021d0045c0654011701310045c0314011701430045c07540395008380488020e00be008384808020e12460083802d8020e0142008384a28020e0d6a0083831c8020e127a008383fa8020e0f32008382508020e0d8e008380418022e11c6008b84238022e0116009784ad8025e0512009784aa8025e0e62009784368025e123a082c8045c24a40117005b0045c23b4011708fb0045c1ed4011708b30045c22dc0117000d0045c022c0b3d) (ReplayFast.packedGroup 3 0xa9002ac00ac00ab0907002ac1a9400ab00ab002ac015c00ab0963002ac03a400ab060b002ac17fc00ab0609002ac247c00ab0955002ac259400ab095f002ac025400ab00a7002ac023400ab01e3002ac092400ab024d002ac096400ab0425002ac029400ab0413002ac105c00ab0055002cc0f3c00b30139002cc0ff400b30399002cc05c400b303a1002cc01ac0049005783528015e0156005783558015e0d62005784838015e00ba005784b88015e00be005784b98015e092a005782508015e0142005784a28015e0d6a0057849d8015e00b60057801c8015e136a005784db8015e11da005780008015e12ae005784e38015e0c72005781318015e1422005783cc8015e04ca005785158015e0012))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa2b002ac002400ab0975002ac292c00ab0a53002ac221c00ab0a4d002ac291400ab0089002ac28bc00ab0a29002ac288c00ab0a1b002ac285400ab0a0f002ac282c00ab0a07002ac262c00ab09f7002ac27cc00ab09ef002ac27ac00ab09e7002ac278c00ab09df002ac276c00ab09d7002ac274c00ab09cf002ac272c00ab09c5002ac24f400ab) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x945002ac1ad400ab093b002ac016c00ab0039002ac26d400ab09b7002ac23b400ab0001002ac255c00ab09c7002ac18e400ab0263002ac284400ab0799002ac099400ab) (ReplayFast.packedGroup 0 0x2ac017400ab0971002ac017c00ab0973002ac125400ab04a1002ac028400ab))))))
def a22 : List (Nat × Nat) := [(42,0x1f00c1058828c0f0041), (47,0x1f00f1060828c0f0041), (69,0x3e01780b005182300f002c)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 2 0x59824a801660142005984a2801660d6a0059849e80166127600598054801660c4200598336801660cde005984ad8016612ee005980878016606b20059804080166010e005981f98016612aa005984b68016601b200598066801660d7a005981248016612d6005981c180166084a0059816d8016606f2005981468104a00af0963002bc19ac0115
def a23 : List (Nat × Nat) := [(43,0x3e01820b005182300f002c), (44,0x1f00f0070030417a0b005181e00e206102080c005a00d)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1329 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1329 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1329 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1329 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1329 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1329 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1329 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1329 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 9, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1329 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<521) : outRef i%2≠0 → outRef i/2<1329 ∧ newAt (outRef i/2)=i := by
  by_cases he0_4 : i<256
  · by_cases he0_2 : i<128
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
  · by_cases he4_6 : i<384
    · by_cases he4_5 : i<320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases he6_7 : i<448
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · by_cases he7_8 : i<512
        · have h := routePg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<521 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<521 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<521 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<521 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<521 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<521 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<521 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<521 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<521 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<521 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<521 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<521 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<521 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<521 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<521 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<521 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<521 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<521 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<521 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<521 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 49, newAt (1280+i.val)<521 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1329) : newAt i<521 → wantedMask (newAt i)=get4 s24 i := by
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
    · by_cases he15_18 : i<1152
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
      · by_cases he18_19 : i<1216
        · have h := newPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<5518 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<5518 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<5518 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<5518 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<5518 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 64, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<5518 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg6 : ∀ i : Fin 64, outRef (384+i.val)%2=0 → outRef (384+i.val)/2<5518 ∧ wantedMask (384+i.val)=rootMask (outRef (384+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg7 : ∀ i : Fin 64, outRef (448+i.val)%2=0 → outRef (448+i.val)/2<5518 ∧ wantedMask (448+i.val)=rootMask (outRef (448+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg8 : ∀ i : Fin 9, outRef (512+i.val)%2=0 → outRef (512+i.val)/2<5518 ∧ wantedMask (512+i.val)=rootMask (outRef (512+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<521) : outRef i%2=0 → outRef i/2<5518 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_4 : i<256
  · by_cases he0_2 : i<128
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
  · by_cases he4_6 : i<384
    · by_cases he4_5 : i<320
      · have h := oldPg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := oldPg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases he6_7 : i<448
      · have h := oldPg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · by_cases he7_8 : i<512
        · have h := oldPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · have h := oldPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.H1 := by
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
