import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4d552f004d41394af139d4e0d3634d4d2ee29646dd4d4851214cc8a214b45322284adf4d452ec0ee43df0f603de29583dc29513504bf52eb4ba81a14bed2e904bd2b8038889b225c894016d2e70ee0199064819504701201481281015c3d202d80b502d0055062c1870618024008c021 else 0x24c893424c4937325093350f942a4a3882f4ed4d971ef94054ca12c14a353ea4ecd3954e1d3584c192f41bf07021bf8d4134846e91bac6ec33286e834446ea34c8cc8500cd42170860f182460b1834d3032314024af8d2412bc4b033f8d0e4e48cfd0e893de4c952894ebcbc306b53ae) else (if page < 3 then 0x4c352f92c48b0e2c30b0b2c24d534e3135e4be0afb2be4af8350cdc72ba0aea2bad43b4ee138b4d7530b4bdca7a29e4a7429d8a753494d2836b4a65299ca6629a1456510541d502532c33e143a4edd38a4d712f627249c82719440374497726f8cd13334d9b333cdb650fd4074b0cc64 else 0x3ef8fef3ee8fb94004fbc3eecfe93ee06c91b446cc17e05fd17f05fa17ecfdc3f68ee93f54ee73f44fbf13c84f413e04f53e84e8f3e703a33c7cf163b68ed83b5c0632de0b792df0d7f2de8d802e00d8237c0b7b2df8d812e04d8337c4b823610df25191463517943d4ee939c4e3535f)) else (if page < 6 then (if page < 5 then 0x45ccef93bd8c193070c1a3a791314478b6e2dd0b7240750d54020fcf2bbcaf22bb0af52bb4f9729b0a6f29a50be273106f425506b41a90a641b506c424d09241a49a326a09a626949202498922421cef24208ef041f886e21c087221c505d3a690553a610511e9d0231c107051c20707 else 0x43690dc43650db4374dee479d1f442cd0b042c50b7461d0b2462109e4281175428d0a245dcdb141dd076455d07445510754558d8635f4d7946b51ae40acd5045fd181405d011460901345f91803fed16f3ff91723ff51b734b4fc93f211513f1914d3f1d14f342d148451d14432e0cbb) else (if page < 7 then 0x3524d2b3254c502f7c938229c7db1bb461014e03e40b981b50370e4d3928e49392110e443d1124739110444d1cf44551d1444511447411164749117474d2083910e433908e4147e91fb47351fc38f0e3a38e0e39471520548250f243d10f143cd0f53878e1d3868e1c386d1eb46d51ec else 0x10304111028408101c405100c3fc0fec3f910403f22dacb682d3c9a02674987257890223648b421ac868214882720007ef1ab4684196c63717745b3163456e15284eb13544aa11fc46f1174436103ca5b519cb9a43a8adc4340a53393ce4738fce2b3888e1037ccdd53724db03614d59))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x12a04a612b04a512904a212844a0127c47e11f447c120447b11e847911e047711d847511b846d11b046a11a44681198465118445c116c459117c458115c45511504531148450113044b13bc4ec13584ab1200470117843510d043210e043010b842a109c42510844201078437103840d else 0x1624588161c586161058315f457b160057915e057715d457415c456d15b056b15c056a15a4568159c5661594564158456017785b4163857f15bc549152054715305451510542150454014fc53c14ec53a152c4e913904db13644d413484d713404cb13284c613084b812dc4b412cc4a9) else (if page < 11 then 0x1fc06af1aa068d1a246831a086811a1867f19f867d19e865a1964658197465719586551948650190863f18f863a18d863518d063918cc63218c462f18b862c18a06261ab86851970638178c5e617705db177c5d8173c5ce17285c016e05b216c45b016d45ad16b05aa163058b162858f else 0x2164858215c85c2144850213c854213884d21208472114844210083c20ec83620d483420c882c209882520908292088821208081e1ffc7fd1ff08021fe87f91fe07f71fd87f51fb87ed1fb07f11fa87e91fa07e71f987e41f84b50268499e2668988240c8da22d486c21a485320a0801)) else (if page < 14 then (if page < 13 then 0x2cc0b292ca099c2660997268899f263898d263098626149842624983260897d25f097625c497525b896d25a09672590963257495c256c96025689592560957255895524508ff24108e323788d723588db23508d323488d022cc8b222c48b622bc8ae22b48ab22a8867218c86221b486a else 0x31387d91f60d8e362cdbb36807253668d3314d4d3134bc3e20f84d0f3434d0233fcd1834242ea03a005e0180ae0181092c2b78a573820b070e84b042a0ca7d27a402c00a80250064050010003800b4017326cb672d84b572d50b4e2d34b4c2d44b492cfcb3e2d0cb3c2cecb372cb4b2c) else (if page < 15 then 0x1be51a146811dd477120448092014801090423d1ef478d1e0477904d475502e3f991b846911a23e511993de8b9743b4ff2425d0ec3f0907143480003e5504f3e390fd3e44f904325048411104240c903040bcf8d3e24f873df4f7c3deced93b58d063644d053640e0537d8df5228c8a5 else (if page < 16 then 0x18887e01ac811f38444511f744171ef090812789a718b46cf38c04141b38a731be845a1f94ddb1068b0d19ec6fd00fc7df1f7803729e049d11806cd060ce3138bc4242c28651193cb55189c7f41bec1331bfc45638cc7012c3c9c729dc82e00f86f342bc1292e4510139414662dcca5c else 0x593801d0078f79007c3fa00803eb00703e7107c1280098181009c02211d0e280484feb38d4449157c3f5101040138d001b049c12413a801a13d83ea10b45430fb43ec10703e90fe042c13dc62310244000f98182188441b00f455e0fd055d100812c0ffc416)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x10203a401d804f036a036c06a80cf006200f402e8091027604cc0ed803f00ee00cc08b802303f600d4042815f07fa06540ad81af010e01c41fd80eb021e04ac42d801901c602940338127014607441bb80990092003403280b5025e0074046805b02f207640c58017005e07c40058871003e001c0018001 else 0x10381d3048a07d413181c103ee07bc03a8305063e07a408e801503c207fc0738073)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x148052014805200bc04901000220148052014805200640110148052014803500300520148052014805200f005201480130148052014805200c003600f4052014802a00b8037001c0520148052014805200b0052000c00e014801c002004401480520148012001405200080520004000 else 0x1480520148052014805201480520148052008003e0104052006c052014805200e80520148039014805200e0052014805201480520148052014805201480520148010014805201480520148052014801a005c0520148052014801401480520148034014800d0148052008c029014803f) else (if page < 3 then 0x148052014800b01480520148052014805201480520148052014805200a00520094052014805201480520148052014805201480520148052014805200cc052014805200c8052003c0520078052006005201480520148045014805200b40520148052007c052014805201480520148052 else 0x10805200ac052012c04e01480060128052014804601480520148043014805200c400a01480520140016014805201480520148052014804c01480520148052014803b0148052009005201480520148052014805201480520148052014802601480520148052002405201480520148052)) else (if page < 6 then (if page < 5 then 0x1480520148052014805201480520148052014805201480520134052014805201480520148052014805201480520148052014804f01480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201440520148052 else 0x1480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052) else (if page < 7 then 0x14805201480520054052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052011c0520148052014805201480520148052014805201480480148052 else 0x1480270084052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052 else 0x1480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052) else (if page < 11 then 0x1480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052 else 0x1480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052)) else (if page < 14 then (if page < 13 then 0x1480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052 else 0x1480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052) else (if page < 15 then 0x1480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052 else (if page < 16 then 0x1480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052 else 0x1480040148052014805201480520148052014805200740520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052014805201480520148052)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x53425b4d08ed3019805c028013409404400653019806c02e014009a04400651c22f4109dd0426b41097d0425b4108eff01f80ec06ff80ec06e01f9d84b67407a01f00f0076032015006aec0f603b00ddd81ec07602bbb01d80ac0377603f01d806eec07e03b015dd81ec07a03b9b84b66e11d9b01d807c03801b80c804c016b703b80dc02f6e037013805edc07e03700bdb81dc072037b701c80dc02f6e03f01c80de6a12d9a847e6a11d978477780bc05600f96847e5a11d9602b00d803c01800b404800c95845e540aa03500b805802b011002b580ec05e02bd603b01680afb01780b405726053019805c028013808800d1f08ec7813c05e01f008003e01a00b5f01f807c01f7c03e017007df00f806c01f1c04e00f004001d00d00500191c04e017007802000e8050019d807c03a01b8b843e2c09602b0078030017009001ab80dc03e017a201100780271008803c0130804401e00987023809c02e00f003c0140069e02f008803e7807c02200fbc03e011007c9008802400b48044012005c8044012005,0xc2b0c150bff0b9b0b370b210b0b0af50adf0ac90ab30a850a580a4209de09af09800951092208f308c408ae08980834080507d607a707780749071a070406ee06d806c20694067e0668060405ee058a055c052e0501049d0487042303f503c70399033502d102a4028e022a01fc01ce01a10174011000e200b400870059002c0000) else (0x7d036813405bf40da065016f1036813405bf40e206d016fd03881b409bc40da065016da42c7690aeda421f6807401e00d20660320120051670a0f103781a40cf6607301d80dc068033811804d630a9d8c24f6308bd8c21f610a6d842836109bd8426b61096d8423f6108ed801c006102f01700b00500105801c008003081780b80500105801c008003081700b00500104081840be05dc205f02e8167f817c0ae01ffe05f02d807ff81840be01ffe06102f813f0817c0ae01ffe06102f815f0817c0b601ffe06102f816f0817c0b604fae854e040fa06102ed701b806002e81680a804c00e7d030817403b840ba04d00ee102e815403b840ba05b00efd03081740b7840ba05b026d642a75908bc081e40c2059ac03600c005902b0150090018ac03600f005902b0150090018f206102c8157c81840b2057aa84df081740b2055aa03500e805c02c0154088014a9852ea6127a9843e9e141a703380dc05e028013c094046de04f025803e9a141,0xb5f0b310b030ad50aa70a790a4b0a350a1f0a0909a5098f096108fd08e708d108bb08a5088f08790863084d08370821080b07a7074306df06b006820654062605f805ca059c056e0540051204e404ce049f043b040d03df03b1038303550327031102fb02cc0268020401d601a801920164010000ea00d400be00a8004400160000)) else (if page < 3 then (0xbf847efe11dbf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03efe077037817efa135be84b6fa11dbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cfa0750368176040fa075036ff03d816c077fc0f606b01dff03e81ec077790b0de42837909ade425b7908fde423b7807c02000f207603a01a00717807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071e40ea06902cf903b81d40b3e40ee075034ff03b815c06ffc0ee06701bf903b819c06ffc0f207701bdd42db750b1dd42b3750a9dd424f7407a01f00f007503901900a9710b0dc42837109adc425b7108edc01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500185bc2c70207f03881bedc0ee03801bc0d406602700bbf81c40de02ffe071037813f881bc0ce04ffe071037819f881bc0d604ffe07103781aeda163b6854eda117b603b00f807003681a80c804c,0xd2c0d160d000c9c0c380bd40b700b0c0ade0ac80ab20a9c0a3809d409700942091308e508b708890873085d08470831081b080507a1073d06d90675061105e305b505870559052b04fd04cf04b904a3048d0477046103fd03e703d103bb03a5038f032b02c70263024d021e01ba018c015e0130010200d400a60090007a00640000) else (0x3841820a104cf0830414209de10508274133820a104e8267841820a104ff0828413e099c1050827c133820a104f82768413e09d04cdf028013e09a04b023803dbc0be050027c12c08e00f6f02f813e09a04b023803d780a004e826812808c00e6e02f014009d04d0250039b80bc050027413408c00e6e02f013a09a04a0230039b80bc050027412808c00e6f836c13e09bdb05d827c1377609f04d822f6c17609d04ddd827413608bbb04f8274137c20d90508266e014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c028013209404400635c16e09904bdb826412e087b704f826412fa809c04c025412408400a76833415a08ddd066827411b9a0ad046822f3413a08d045d6827411a08bc6053025811c088043801a040e2061020c081e40c20418103c81c4083020790388186040fa061020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa071bf85f6fe179bf85c6fe161bf8506fe137bf84d6fe12d,0xd1a0ceb0cbc0c8d0c5e0c2f0c000bd10ba20b730b1d0ac70a710a1b09c5096f091908c3089408650836080707d807a9077a072406ce0678062205f305c40595053f051004e104b20483045403fe03cf03a003710342031302e402b502860257022801f901ca019b016c013d010e00df00b0009a0084006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0xfd076837419bb60cf065822f3c19a0cb045f403601920c60620220091d00d8068032418c0880247403601a00c906202200919e0c9063821f5c19e0c9063f283341920c5c105f02f01700b00500102000c105f02f01700b00204001820be05e02e01400408083041620a1ff05f82ec16f7e0bb05b827fe817c0bc05d82c815409afb05d826c077f60bb05580eeec15609b01dfd82fc17603bbd05d826c077ec0be05c02dc1640a604b7b82dc12e037f705b829c06f6e0a704b80de020f106082c7c01620ae05602a0120030f106082c4153e20c105882b7c41620ad054e082c415a0a9f106082c415fe20b105782a7041620af054f882c415e0adc105882bc15b620af05682a6f81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eee05f02bc1540a604700baf01600ad055029011802cec05e02c015a0aa05200b3b01780ad055029011802ceb05d82bc157760af055822fac1760ad055dd82b415608bbb05782b4157700b005482981480880147402e01520a60520220051d00b805802a414c0880147402e01600a90520220051ce0b7057829edc15e0a7043f382dc1520a7b7054829c10f6e0af054829f901580a805282881080248083841820a1c0050827813809804800838014209e04e0260120020e0060028413c09c0480083801800a104f0260120020,0xf940f650f360f070eb10e5b0e050dd60da70d780d220ccb0c740c440c150be60b900b610b320b030ad40aa50a4f0a2009f109c20992093c090d08de08af08800851082207f307c407950766071006ba0664060e05b80562050c04dd04ae047f0450042103cb0375031f02c9029a026b023c020d01de01880158010200ac00560000) else (0x1fe0f706b82dffc1ee0e705bfc83dc1ae0b7f907b839c16ffe0f907b82de000f107703b01d00d00384041e20ed074c041e20ef076ff83bc19e0afef073833c15fde0eb06782bffc1de0eb057ff83bc1d60cff1077833c15ffe0f1077833ff41da0cd056fe83b41ca0adfd076839419bfa0f107682b7f41da0eb056fe83b41d60cdfa07703b01d60ca05501abe41d20c9054f883a41920a9f907883a4193d20e506482a7e41d20e5064f4839c1920a9f9074839c193e80ec07403941880a40324001c20de06e03601a00608003841b80d806802800c10107083741b301070837c1b3c20df06e8287f81c00df06d035819c05eff06f835c19ffe0df06d833ffc1c20df04ff0837c19e09fff070837c19fc20df06b827f841be0d7067f0837c1b60cffd06e835413bfa0dd06a8337f41c20dd04efe83841ba0cdfd06e836c13bfa0e106e836fe81bc0dc06d832813405af906c8324133c20d90648267e41c20d9064ec8354192099e106c8354193b20d70648267841b20d7064fb03781b00d706302580ade20d10678327841a20cf064e8833c19a0c9de068033c1940c6047013bb81bc0d0067831811c04e,0xd4d0d1e0cef0cc00c910c620c0b0bdb0bab0b7c0b4d0b1e0aef0ac00a910a620a330a0409d509a60977094808f208c3089408650836080707d807a9075306fc06a506750645061605c0059105620533050404d504a604770448041903ea03bb038c035d032e02d802a9027a024b021c01ed01be018f0139010a00db00ac00560000)) else (if page < 7 then (0x3740bbb2059cd026e5812f1c08f5a02dab015d3809e7c03f3a01d9b00dcb805e440231e00f89004c041fc0fc07c03c01c00808083f81f80f007003001010107f03e01e00e00600202020fc07c03c01c00c00404041e20e1060c041f20e1060c041f20f1060c041f20f1070c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9060c041fa0f9070c041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9060c041fe0f9070c041fe0fd060c041fe0fd070c041fe0fd07cc001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83ec1ee0ef8083fc1ee0ef8083fc1f60df8083fc1f60ef8003f41f40f407602f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f90107e83d41bb0107e83ec1eb0107f83f41f7fe0fb06d82effc1f60eb05dfe83ec1b60bbfd07d83ac177fe0fd07d82ee000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f407403601700788083e41ea0e98083e41ee0d98083e41ee0e9,0xcfa0ce50cd00cbb0ca60c910c7c0c670c520c3d0c280c130bfe0be90bd40bbf0b680b110aba0a630a330a0309d309a309730943091308e308b308830853082307f307c307930763073306dc0685062e05d705a805780548051804c1046a041403bd038d035d032d02fe02cf02a00271024201eb0194013e00e70090006000300000) else (0xf804e02600f001c00c79827013001c00c78027013007000e00638013809803000700319c09c04c0138038018c804e026009001c00c60027013004000e0062b813809801700700315809c04c00b0038018a804e026005001c00c51827013001c00c4f027013001e00e0063f818009303f0103f018009303e0103801800930300103f815c09303f00bbf015c09303e00bb8015c09303000bb0015c09302000bb8015809303000b30015809302000b2b815809301700b3f815009303f00a3f015009303e00a38015009303000a30015009302000a2b815009301700a2b015009301600a38013c093030007b0013c093020007ab813c093017007aa013c093014007b801380930300073001380930200072b81380930170072a013809301400727813809300f0073f013009303e0063801300930300063001300930200062b81300930170062b01300930160062a013009301400627813009300f00627013009300e00633c1760b702780ec06fba0dbf14089bb05d6ec075b705b6dc06d01040ff81fff40fbf607bf903cfb81dfc40e3de06fed036f481a7840c3be05f,0xcd80c8f0c530c0a0bc10b780b2f0ae60a9d0a540a0b09cf0986094a090e08d20896085a081e07e207a6076a072e06f206b6067a063e060205c6058a054e051204d6049a045e042203e603aa036e033202f602ba027e0242020601ca0181016b0155013f0129011300fd00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1f80c004c01f0080018f806002600f004000c79830013004000c6002600e604000c78030013007002000638018009803001000319c0c004c0138080018cc060026009804000c6403001300480200063f815c09803f00b8031f80ae04c01f005c018f805702600f002e00c7982b813002e00c5702600e602e00c7802b813007001700638015c09803000b80319c0ae04c013805c018cc057026009802e00c6402b813004801700630015c09802000b8031fc0ac04c01f8058018fc05602600f802c00c7c02b01300780160063c015809803800b0031c00ac04c0180058018ce056026009c02c00c6402b013004801600630015809802000b00315c0ac04c00b8058018fe05402600fc02800c7e02a013007c0140063e015009803c00a0031e60a804c00a00315009803980a0031e00a804c01c0050018e005402600c002800c6702a013004e01400633015009802600a0031900a804c0120050018c0054026008002800c5702a013002e0140062b015009801600a0031fc0a304c01f8031f80a304c01f0031c00a304c0180031800a304c01000315c0a304c00b8031580a304c00b0031500a304c00a0031fc09e04c01f803c018fc04f02600f801e00c7c027813007800f0063cc13c09800f0063c013c0980380078031c009e04c018003c018ce04f026009c01e00c64027813004800f00630013c09802000780315c09e04c00b803c018ac04f026005801e00c54027813002800f00628c13c09800f0063f813809803f0070031f809c04c01f0038018,0x117d113410eb10af1073102a0fe10f980f4f0f060ebd0e740e2b0def0db30d6a0d210cd80c8f0c460bfd0bb40b6b0b220ad90a900a4709fe09b5096c092308da08910855081907d00787073e06f506ac0663061a05d105950559051d04e104a50469042d03e4039b0352031602cd0284023b01f201a90160011700ce009200490000) else (0xae04e01cc05c01cf005702700e002e00e7002b813806001700733815c09c02700b8039900ae04e012005c01cc0057027008002e00e7f02b013807e0160073e015809c03c00b0039e60ac04e00b0039e00ac04e01c005801ce005602700c002c00e6702b013804e01600732015809c02400b0039800ac04e010005801cae056027005c02c00e7f02a013807e0140073f015009c03e00a0039f00a804e01e005001cf3054027005001ca804e01cc05001cf005402700e002800e7002a013806001400733815009c02700a0039980a804e013005001cc8054027009002800e6002a01380400140072b815009c01700a0039580a804e00b005001ce005182700c001cc0051827008001cae051827005c01cac051827005801ca8051827005001cfe04f02700fc01e00e7e027813807c00f0073e013c09c03c0078039e609e04e0078039e009e04e01c003c01ce004f02700c001e00e67027813804e00f00733013c09c02600780399009e04e012003c01cc004f027008001e00e57027813802e00f0072b013c09c01600780395009e04e00a003c01ca304f027003c01cfe07e02600fc07c00c7e03e013007c03c0063f81e009803f01c0031f00f004c01e00e0018fe07002600fc06000c7c03801300780300063cc1c00980300063c01c00980380180031fc0ce04c01f809c018fc06702600f804e00c7003381300600270063f819809803f0130031fc0c804c01f8090018fc06402600f804800c7803201300700240063801900980300120031fc0c004c01f8080018,0x11a41168111f10d6108d10440ffb0fb20f690f2d0ee40e9b0e520e090dc00d770d2e0ce50c9c0c600c240bdb0b920b490b000ab70a6e0a2509dc09a00964092808ec08b00867081e07d507990750070706be0675062c05e3059a0551050804cc0483043a03f103a8035f031602da0291024801ff01b6016d012400db009200490000)) else (if page < 11 then (0xac054028c058028f307002780c001ef007002780e006000f7e032013c07c024007b8019009e030012003dfc0c004f01f808001efc06002780f804000f7c030013c078020007bcc18009e020007bc018009e038010003dc00c004f018008001ece060027809c04000f64030013c048020007bf815c09e03f00b803df80ae04f01f005c01ef805702780f002e00f7982b813c02e00f5702780e602e00f7802b813c070017007b8015c09e03000b803d900ae04f012005c01ec0057027808002e00f7002b013c060016007b2015809e02400b003d800ac04f010005801eae056027805c02c00f7f02a013c07e014007bf015009e03e00a003df00a804f01e005001ef3054027805001ea804f01cc05001ef005402780e002800f7002a013c060014007b3015009e02600a003d900a804f012005001ec0054027808002800f5702a013c02e014007ab015009e01600a003dc00a304f018003d800a304f010003d5c0a304f00b803d500a304f00a003dfc0f004e01f80e001cf307802700e001cfe07002700fc06000e7e038013807c0300073cc1c009c0300073c01c009c0380180039e00ce04e01c009c01ce006702700c004e00e7f033013807e0260073cc19009c02400738019009c0300120039fc0c004e01f808001cfc06002700f804000e7c03001380780200073cc18009c02000738018009c03001000399c0c004e013808001cc8060027009004000e7f02b813807e0170073f015c09c03e00b8039f00ae04e01e005c01cf3057027005c01c,0x1170113410f810af1066101d0fd40f8b0f420f060ebd0e740e2b0de20d990d500d070ccb0c8f0c460bfd0bb40b6b0b220ad90a900a4709fe09b5096c093008f408ab0862081907d00787073e06f506b9067d0641060505bc0580053704ee04b20469042003d7038e0352030902c00277022e01f201a90160011700ce0085003c0000) else (0x1fc0f005401f80e0028fc07802a00f80700147c03c015007803800a3cc1e00a803800a3f81c00a803f0180051f80e005401f00c0028f807002a00f00600147983801500600147002a00e606001478038015007003000a3f019c0a803e0138051f00ce05401e009c028f006702a00e004e01470033815006002700a3f81980a803f0130051e00cc05401c0098028e006602a00c004c0147f032015007e02400a3f01900a803e0120051f00c805401e0090028f006402a00e004801470032015006002400a3f81800a803f0100051f80c005401f0080028f806002a00f004001479830015004001478030015007002000a3801800a803001000519c0c00540138080028c806002a00900400147f02b815007e01700a3f015c0a803e00b8051f00ae05401e005c028f305702a005c028f005702a00e002e0147002b815006001700a33815c0a802700b8051980ae054013005c028c805702a009002e0146002b815004001700a3f81580a803f00b0051f80ac05401f0058028f805602a00f002c0147982b015002c0147802b015007001600a3801580a803000b00519c0ac0540138058028cc05602a009802c0146402b015004801600a3001580a802000b00515c0ac05400b8058028e0060028c0c0040fe057028c0fc02efc057028c0f802ef8057028c0f002ee0057028c0c002ee0056028c0c002cc0056028c08002cae056028c05c02cfe054028c0fc028fc054028c0f8028e0054028c0c0028c0054028c080028ae054028c05c028,0x1149110010b7106e10320fe90fa00f570f1b0edf0e960e4d0e040dbb0d720d290ce00c970c4e0c050bbc0b730b2a0ae10a980a4f0a1309ca0981093808ef08a6085d081407d8078f074606fd06b4066b062205d905900547050b04c20479043003e7039e0355030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 14 then (if page < 13 then (0x7983201800480207803201800700240103801900c00300120081fc0fc05701f80f802efe07c02b80fc0780177e03e015c07c03c00bbf81e60ae03f00bbf01e60ae03e00bbf81e00ae03f01c005df80f005701f00e002ef807802b80f00700177f038015c07e03000bbf01c00ae03e018005df00e005701e00c002ef307002b80c002ee005701cc0c002ef007002b80e00600177e033815c07c02700bbe019c0ae03c013805dc00ce057018009c02efc06602b80f804c01779833015c04c01778033015c07002600bb801980ae030013005dfc0c805701f809002efc06402b80f804801778032015c07002400bb801900ae030012005dfc0c005701f808002efc06002b80f80400177c030015c07802000bbcc1800ae02000bb0015c07302000bbc01800ae038010005dc00c0057018008002ece06002b809c04001766030015c04c02000bb201800ae024010005dfc0f805601f80f002cf807002b00f00600167983801580600167f032015807e02400b3801900ac0300120059f80c005601f008002cf806002b00f004001679830015804001678030015807002000b3801800ac03001000599c0c0056013808002cc806002b00900400167f02b815807e01700b3f015c0ac03e00b8059f00ae05601e005c02cf305702b005c02cf005702b00e002e0167002b815806001700b33815c0ac02700b8059900ae056012005c02cc005702b008002e0167f03f015007e03e00a3f81f00a803f01e0051f80f805401f00f0028fe07982a00fc028fc07982a00f8028,0x1197115b111210c9108010370fee0fb20f760f2d0ee40e9b0e520e090dc00d840d480cff0cb60c6d0c240bdb0b9f0b560b0d0ac40a7b0a3209e909a00957090e08d20896084d080407bb0772072906e00697065b061205c90580053704fb04b20469042003d7038e034502fc02c00277022e01e5019c0153010a00c10078003c0000) else (0xde06b025ef033809f4819c04fd40da065ea069032f581af9c0cf6203901a80cc0640116b033fb02f816ee816c037ec0ba05bbe05d02ddf02b805ec815c02fdc0b2057be05902bf502e8157a81640abae057d502ad480e405a02b01500254a06501a80b404e025802a8c0c602b013809004700351818c06602b012008e006fa03d01dfa03b00efa03b016c101e80efc80e406fea075bd01ecd00e803c01c00c8048014ea03dea039f4073d80dc0671401200594012005a802400ba009002c280163002cc00b6005e005fe07003380fc0600277f03f018007e03e0103f01f00c003e01e0081fc0f006001f80e0040f807803000f00700207f038018007e0300103f01c00c003e0180081f00e006001e00c0040f307003000c0040f007003000e00600207e033818007c0270103e019c0c003c0138081e60ce0600138081e00ce06001c009c040e006703000c004e0207f033018007e0260103f81900c003f0120081f80c806001f0090040,0xb500b2f0b0e0aed0acc0aab0a960a810a370a230a0209e109c0099f097e095d093c091b08fa08d908c408af0865080e07b70760073f071f06ff06de06bd06a80693063c06280614060105e105c005a005810563054e053b05290518050804bf0476042d03e4039b0352030902c00284023b01f201a9016d012400db009200490000)) else (if page < 15 then (0xf807002000f207403401840bc05802800e0041fc0f807b83c81cc0d6fd07a8357f41ea0e5f907a8397f41f20f5fb079fb83cfd41e7de0eb055f683ac157f60ed075fb83bc1cfee0e9073f783a41cfd20e5052f683a41cbe40ea0730390145ba0db04dfd83741b7ee0d906bef83641afba0d504afa83641abe40da06b0350125c80d40660314108044fd05e82eef417609dbd05d82b70417a0bbb905b8266e416e0a9c105c82dfd01780b80590290129ea095f5052d28257d417b7a095b904add82dc167ca0ad052f282a414b5a0a9052d5828e9c1474a0a3d504e8257541320959d04c82566c1272e09395049d582341173608d045fd03a8157e81d40cbe40ea055f2075032fd03c81d7b81cfa81cf5812c057bc0d602b,0x8b8082107d807b6079407720750073b0726071106ef06cd06ab0689066706450623060105c505a30581055f053d051b04f904bd047404520430040e03ec03ca03a80386033d0328031302fe02e902d402bf029d027b025902370222020d01f801d601b40192017d016801530131010f00ee00cd00ac008b006a0056004200210000) else (if page < 16 then (0x6dc1c00be04f02380c002e01600a003db707e038017c08e03e018005c02c01440418209e03f01f00e001e8003081700b005001e008003a0140064041e20c103f01f00f1720b702000a0031b7070030017c08e030010005c02c0146dc2000e005e02e013c06002000b005001e00c4b80dc03e01800bc0540268003d01e00dc05d82b00fc07c03800b3e41ea0c005c025811007c0240100031b705f02bc15a0a904700bbc41700ad054827811007802400a003db7070827c134096047007a000fd07a03c41b80bc05681f36e10007a038018009c04d025812008e03c0180090040014008003c018db837813e09a04b023803d7e0bc01fc0f407903b01d00c205d01f00e2000fe07a03b01840bc05802800f8041720b703c00a00310007e03d01e20b805602640f807802400b00510007c03d01e00dc05e02ec0fc07c03c01c30416209e04c00b005001e00c5f80fe07a03b01c40de05e01f70837418009e03e013008001eb001840bc05c02c0140041d40b405900f006002e005c005b82b014e04001700b0051b707f03b81800be04702100fc04001700b0051c40de05f02d00780300170078016f007903b01d00e205801c7e03e41800b804b025011007c0240100031f00c105882600f002e01600638417c09f04d025811c01edb83d01b809a04b01f00e206f030012008002f01600a003c018008803e000ff07e83d01b80bc05d81f2000fd07a037019a0bc05681f36e0f004d025811c088038018009004000f0062fc07f03d01d80dc05e01f6dc1800bf02000b803d800be057026812c08e030010005c01e8003d01e00dc06002ec0fc07c03801030416209e03800b805001edb83b81800be05802bc11c08402000b8051740b005700f807503881900bc05d02d01600a004c0105300e2050026812808802d0065800f207103081780b00500106082a014209f03000a00310007e83d01d80dc05d81f2c008003081780b00500105f810007f03d01d80bc03eb802000e206c03401400617804001e40ec06802c00e2d007003481980c80480147202d01580a801e00c005c00bbb0a0010407c03c01c00c0041b705f82beb010004101e00ec07003001780b40480200066ec182041db830417f440920450218109c40db70830417c0bc05c02c00817e07f02000fe07d0370178076037,0x1a4719c9194b18f41877182d17f1177316db168416061589153214b5145e13fa131412bd123211b5117910e110560ff30f8f0f2c0ed50e800e1d0d850d160cbf0c350bd20b7c0a960a3209ce093608df08950818079a074406b9060705a3053f04e90492043b03e4038d033602df027d021901f6015f013c011900dd00c700710000) else (0x4041fa0f407903a41920c105e02ec1700b705902b41520a7052028813e09c04c025812408e04402100f803b0140078029e80b804f827013209603e010005801e00e004401e009002fa03001780b804f827012c0400160078038011007802400be40df06a033c13e0928083d017009f04701f00c205002000f006002d010007803801a00b8044012005db830417c0a904e026011c02d01580700310107e83001700aa04f827013209204701840a004001e00c005c02d0100078038017008802400bf80be05d82e013e09c04c825811c08803e012008001e00e00620006100f005c02200f00480176e10006082f013c04001600a003c01c00c5c82dc13c02800f00625810007d03d01760ae04f01f007803b01800b404801e0067d030814009003c01800b405402000f006803001700480176e0f206a030013e09c04b025011004802000b005001e00e006002200ffa061028012008203c018008003c01800b802400b0006d02f017009f04e025812408e045010005c01c008802400bdc0c005f02dc1540a904c023808002e00c7e03ec1de0df03d5302000fd07d03d01c00b8055027c12c08803e014008801c00c00336e0fa055027c13b0007e83e81e80ec05d81f2fc10007e83ec1e80dc05d82e016e09804401f00f4076030817809004101f00b0050018bf04001fa0fb07a03701760b805b827011007c03d01d80c205e024010407c02c0140072000c105f02ec17009f02000b005001c00c4001f80f405c02dc13807e03e01e009001c00c7e028413e07c02000700310007e83e81e80dc05d81f30807803a017008803c012005db84b02000f406e02e013c07c02000f006002d01580a004801e0064b02000fa07a03041780b104c01f007803b01800b405602801200600190007e83e81e80e006d02f017009c04c825811007c00c6c02e011007802400b6e0a004e826412c08800c5b828013c09c04b02200c0048014007803801880827813007e03e018003c01880827813807e03a818003c01ca104f018008001e00e00636e09f04d025811c06002000780380188003d017009e04c01e00c004801400780310007a02e013c09c03c018009002800f00700310007a038017009c03c018009002800e0062000f405d827813a09803f01f00c001e00c5c028013a09904b0220031e80bc05c02c814209e04e82640c002c014007b801820a104f8180038018e0060028413e06002000700310106082f81780b804f025811007e03e010005802800f0070031b7060027c13409603f010005802800f0070030011007edc18009e047010005c02c014007a000f406002e013c078024010005001e00c5800ea06102f01700a00480100078030017002edc1f80be04e02380f802e01600a0039b7060028413e08e02000b805802800e00636e0c005f027011c04001700b005001cc0050827c12604000e00625803c01800b405402400667030014209f0270100038018db827c134096047018008002e01600a003c018,0x21d320511f931ed51e8c1d8c1d011bcd1b021a9e1a1319ca190b184e176816c515f9156f1533145a141d13c612ac11921107106f10190fc20f600e870da10cef0ca90c530bbc0b580af40a9e0a20099508fd087207e7079106fa06a40641057504c3045203c7032f02b1022601a8015200fb00980000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1082 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5710 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank) i else 0x22014020000000202198422949144411010000000000000000800010040100000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5711 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5711 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5711 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5711 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5711 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5711 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5711 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5711 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5711 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5711 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5711 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5711 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5711 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5711 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5711 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5711 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 58, refAt (1024+i.val)<5711 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1082) : refAt i<5711 ∧ rawSeed i=rootMask (refAt i) := by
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
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<5711, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1082) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5711, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1082
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318022800c600ce0031806a800c60d7e00318032800c6074e003181ff81f2a00330789000cc0e8c0033039d000cc0e6c00330373000cc00b4003304a9000cc08f40033020d011a4005e10c6001781cb8005e106a0017835a8005e0742001783c28005e0736001781cc8005e0092001780278005e00a2001780268005e06d2001780088005e0026001780078005e0002001780028005e06ca001781d18005e073a0017835b8005e073e001783598005e0d62001783558005e0d52001783538005e0d4a001783c88005e10ae001780378005e00e60017803a8005e010e0017806d8005e01d6001780938005e0d7e001783828005e074e001781be8005e0dc6001783e58005e0db60017800b8006600320031801a800c600ee0031804f800c601c200318081800c60132003180a1800c6021e00318385800c607fe00318032800c606e600318018800ce006600858006802160dde00858381802160e02008581d280216016a008580428039e06ee06ce8018c1aac006306a50018c002c0063003d0018c00c401cf06f10073c1bcc01cf00e7023cc0ddc0da103ff837480ffe0dda080e8087c1c14021f03830087c0044021f00130087c003c021f03650087c1ad4021f03a10087c1e14021f03a30087c0e74021f06b30087c1abc021f06ab0087c1a9c021f06a50087c0dd4021f08050087c00dc021f078d0087c00bc021f03870087c1be4021f000d0087c1bc4021f00b50087c0334021f00a30087c0404021f038b0087c043c023903a7838280e9e070603a783ce80e9e019603a7837280e9e0dce03a7836e81e4a063b06b5018ec0e84063b0785018ec0e8c063b039f018ec0e6c063b0263018ec218c063b0397018ec20f4063b0383018ec20d4063b0399018ec0124063b0051018ec0134063b0369018ec0044063b0013018ec003c063b0001018ec000c063b0005018ec0d94063b039d018ec1adc063b06b3018ec1ac4063b0363018ec0e9c063b06c3018ec1afc063b00d7018ec0554063b0183018ec0c7407ff030501ffc074c07ff01ed01ffc07a407ff01ef01ffc07c407ff038101ffc11e407ff081501ffc1e7407ff00cd01ffc1e6c07ff06e301ffc1ba407ff009103c940c160e720305836180c160746030581cf80c1607360305813180c16072e030581cc80c1600920305802880c1606d2030581b280c16077a0305842d80c1607da030581f780c1604860305810b80c16070a0305818280ffe029a03fe81dec1dbc077b073b01dec0fcc077b085901dec1d440399031d835980c760d6a031d81d080c760f0a031d81cc80c760746031d81ce80c760d6e031d835880c760736031d802480c760d86031d835f80c76008a031d839d80c76073e031d813180c7606d2031d800080c760006031d800280c760d5e031d842880c76100a031d81b980c76077a031d80e980c76109a031d80f680c76063a084081dec1ad4077b03a101dec1e14077b03a301dec0e74077b002d01dec0dcc077b039f01dec0e6c077b026301dec0da4077b000101dec000c077b036301dec0ef410cf03fd0433c21a407d903fd80f98073a077b000101dec144c077b03bd01fec219c07e503a7835a80e9e074203a783c280e9e074603a781cf80e9e073603a7813180e9e10c603a7841e80e9e070603a7841a80e9e06d203a7800880e9e002603a7800780e9e000203a7800180e9e000a03a781b280e9e0e5e03a7843580e9e072603a7842880e9e074e03fd83a480ff603a603fd80f680ff603d203fd80f780ff603e203fd840580ff6086203fd823d80ff6076203fd822480ff6001603fd839480ff6100603fd839e80ff60e42086c81d3c1ad4074f03a101d3c1e14074f03a301d3c0e7c074f039b01d3c098c074f039701d3c0004074f000301d3c0014074f036501d3c1cbc074f036301d3c1ab4074f04e501d3c1d14074f085b01d3c0fac074f03ed01d3c0fd4074f03fd01d3c0e9c10df03ef0437c090c10df07290437c087410df02170437c084410df020f0437c0b4c10df02cd0437c0b4410df07870437c0d8410df075d0437c088410df01d90437c0c5c04c1085b83a28216e03e6085b80f68216e03d6085b80e78216e0396085b81368216e0e36085b80ed8216e0e3e085b83aa8216e0e9e085b82778216e048604da8272c1ad409cb03a10272c1e1409cb03a30272c0e7c09cb04e5042dc1d1c10dd085181c9821460d6a085181d0821460f0a085181d182146073e085181cd8214604c6085181b482146073a08518359821460d5e085181b18214610b6085181b98214600c2085180168214606be085180e982146109a085180f68214603d2085180f78214603e208518428821ce10a6043081afc0e8c06bf039d01afc00b406bf037301afc0e4c06bf039f01afc0e6c06bf026301afc0e0c06bf035f0439c14a410e7086901f6414a60e8a052981ba814a6072e052980f9814a603da052980f5814a6039e052980e5814a604da0529838d814a603b6052981c0814a60e3e052981be814a60eaa05298126814a60f3a052983a7814a601aa05298294821ce01f2003681afc0e5c06bf039b01afc0e8c06bf039f01afc1cbc06bf04cd01afc13d406bf020d01afc08d406bf025501afc08bc06bf023f01afc0cb406bd086b835a821ae0742086b83c2821ae0746086b81cf821ae0736086b8131821ae10c6086b841e821ae106a086b81b4821ae0022086b8009821ae001e086b8000821ae0006086b81b2821ae0e5e086b8435821ce10e2087383a4821ce03a6087380f6821ce03d2087380f7821ce03e208738218821ce08f6087381d8821ce089208738405821ce0e5208738005821ce0e7a08738401821ce0e42086c8438c000410e300030438c001410e303650438c1ad410e303a10438c1e1410e3039b0438c0e8c10e3039f0438c1cbc10e3039d0438c1ac410e303630438c1ab410e308710439c0fcc10e703eb0439c0fb410e703f50439c0ff410e704010439c0e9c10e703ef0439c1d1410e702430439c1ca410e7021d0439c21cc042d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x22d0019c1da4006707130130400c60d6a003181d0800c60f0a003181cd800c60fea003181cb800c60706003181b4800c60746003181ce800c606c600318018800ce06e600338016800ce003200338019801de0f120077801a801de080e00778205801de047a00778106808d2006b01f9040f400ce0736003383fa800ce072e003381d1800ce073e00338397800ce0ace00338206800ce0a72003382aa800ce0f620033838e800ce041a0033811a800ce039a0033812a800ce045e0033811f800ce05320033819680d72003304a5000cc006409550031835a800c60742003183c2800c60736003181cc800c6009200318026800c60746003181ce800c60d6e00318359800c60d6200318357800c6100a) (ReplayFast.packedGroup 2 0x67039b0019c0e8c0067039f0019c1cbc006703b70019c128c006704a50019c12b4006704b70019c12ac006704a70019c1e24006707450019c090c006707290019c0874006702170019c08440067020f0019c0b34006707870019c1d74006702210019c08ac0067))))
def a0 : List (Nat × Nat) := [(11,0x6102080f003c017008803c012005), (12,0x36e09e04e023808002d01580a003c01c), (24,0x40413c08e030814009004001e00c005a028010007803801a00c005c012005), (25,0xdb82e013c09c044021009004001600a003c01c), (26,0x30417009d04c8258110018), (386,0x36e17808083d417009f04e022009004001600a003c01c00c005c02200f), (398,0x2e013e06102000f003c017008803c012005), (431,0x6dc2020b804f827012c08e04401f40c205002000f006002d01580a004802000f007003000c), (478,0x1b707a830017009f04e025811004802000b005001e00e006002200f), (510,0x6082e013e09904b0250110018), (626,0x1e80c005c027c13809602000b003c01c008803c012005), (660,0x80830417c0bb05c027c13809904b023811007d030814008003c01800b404802000f007003000c), (1069,0x6082f81760b804f8270132096047022008002c0140078038018), (1080,0x4041e80b804f827012c07c02000b003c01c008803c012005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c90081c00e4020700410081c05f4020708050081c1afc020703730081c01840207002d0081c0384020700eb0081c039c020707a10081c10e4020701eb0081c0d1c020703810081c1e6c088900eb8230803ae06a200eb81ab803ae08d600eb8384811a201cf023d0073c0834046900e183a28038603e600e181fe80386010e00e180f68038603d600e180e58038604da00e1838b803860e3e00e180ed803860eaa00e183a7803860be200e1811e8198a013f039b004fc1fd4013f03a3004fc0e7c013f0263004fc0e74013f06c9004fc0da4013f009f0070c02d401c308290070c074c01c3050d0070c021c07e500b581b68007a013f0397004fc0e6c013f07f5004fc0e8c013f039f004fc098c013f039d004fc1b24013f0399004fc0144013f004d004fc0da4013f072f004fc00e4013f017d004fc2014013f0373004fc0184013f002d004fc027c016b0087005ac10c4016b0459005ac214c016b020d005ac0e24016b0255005ac0cb4016b017b02404027e00ee05c88043c07d4010f01eb0043c0af40395007781cb801de0732007781cd801de00a200778026801de06d2007781d1801de073e00778397801de0c7600778106801de04aa00778117801de065a007781c4801de02f606988018c1ad4006303a10018c1e140063039b0018c000c006300010018c1fd4006303a30018c0e7c006302630018c005c006308350018c0da4006300110018c003c006300050018c0d9c006303650018c0e74006306b30018c1ac4006306af0018c0d8c00630031003bc20a400ef071b003bc076400ef0257003bc076c00ef01d3003bc215400ef000b003bc01dc010f02690043c07dc103500778286801de07e600778285801de03ea00778158807aa0063039b0018c1fd4006303a30018c0e7c006302630018c0e74006306c90018c0dd4006303990018c0124006306b70018c0db40063001f0018c00e4006300410018c05f4006308050018c00dc006306bf0018c0dcc006300610018c00b400630031003bc1d1400ef0269003bc1e8400ef026b003bc07dc00ef01f3003bc08f408c100318361800c6070e003181d1800c6073e003181cd800c604c6003181b4800c6073a00318018801de08ea00778218801de08b2007783f2801de041a0077812f801de046a0077811f801de08ee0077807c801de1096047e8018c0e6c006307f50018c0da400630031003bc172400ef05c5003bc07d400ef029700e5400c60d86003181c3800c60736003183fa800c60746003181cf800c604c6003181cc800c600a200318026800c606d200318018801de00ee008783848021e010a008780fa8021e03d6008780e58021e0702008781598021e052e008783cd81a0a010b067b0042c1a54010b02990042c0b4c060d0077803b802160d2e008583408021603ea0085814b8072a00ef039f003bc0e7400ef084b003bc097c00ef0311003bc07a400ef07bd003bc1a6400ef038100bc400c60d86003181c3800c60736003183fa800c602c200318018801de0d2e00778340801de03ea0077814b8072a006303a30018c0e7c0063039b0018c098c0063039d0018c212c0063025f0018c0c44006307bd0018c1f84006307af0018c1a640063020d0018c08d4006301970018c08fc0f690017835a8005e0742001783c28005e0736001781cc8005e0092001780288005e009a001781b48005e0002001780018005e000a001781d18005e073e001781ce8005e06c6001783568005e107a001784318005e072e0017800b800c60d7a00318360800c60d8e00318366800c60d920031802c800c60fea00318018801de00660077803b802160f120085801a80216102e00858203802160812008583e9802160836008581ca802160e520085810e80216042e008581a78021606960085810680216070a0085820a80216083200858205802160226008580a680216031a017a803bc1ab400ef0363003bc1ad400ef03a1003bc1e1400ef0005003bc000c00ef039b003bc000400ef07f5003bc00cc00ef0365003bc0e8c00ef039f003bc1cbc00ef06a5003bc159c00ef040d003bc15bc00ef03c5003bc14e400ef0531003bc153c00ef0813003bc15cc00ef071d003bc073400ef0729003bc002c00ef073d003bc0a4c00ef028f003bc15a400ef031f003bc1d3c00ef01d7003bc078400ef01b7003bc1e1c00ef020f003bc09cc03690031835a800c60742003183c2800c6073600318001800c60002003181d1800c6073a0031800b800c60d8e003183fa800c60d9200318366800c60d820031841e800c606d2003181b2800c6073e00318397800c604c600318018801de03a6007780f6801de03d2007780f7801de03e200778403801de108200778218801de08f600778224801de101600778394801de001600778401801de10da007783bd801de0e42073c8018c1ad4006303a10018c1e14006303a30018c0e7c0063039b0018c098c006300030018c00040063039d0018c005c006306c70018c1fd4006300590018c1b24006306cd0018c218c006303970018c20f4006303990018c01440063004d0018c0da4006300050018c0d94006303630018c21c4006303050018c0ef40063018d0018c216c006304010018c0d3c0063033d0018c0fec006304030018c05ec006301790018c02dc0f89001784318005e072e0017841e8005e106a0017835a8005e0742001783c28005e0736001781cc8005e0092001780288005e06d2001780088005e0026001780078005e0002001780018005e000a001781b28005e0746001781cf8005e0e5e001781ce8005e0d6e001783598005e0d62001781b18005e0d5a0017800b800c60fea0031818e800c6006200778019801de0e920077803b80216006a0085820280216075200858203802160812008583e9802160e520085810e80216041e008583c380216036e00858110808b200ef0567003bc103400ef0539003bc153c00ef071d003bc1ca400ef01cd003bc1cf400ef037d003bc0a6400ef06c3003bc15c400ef06bf003bc05540295) (ReplayFast.packedGroup 3 0x9f80bd8149a006306b50018c0e84006307850018c0e8c0063039f0018c0e6c006302630018c0e74006306c90018c005c006308350018c0e64006300490018c01440063004d0018c0da4006300110018c003c006300010018c000c006303650018c1adc006306b30018c1ac4006306af0018c0d8c006307f50018c00c4013f0397004fc027c0207010300f0c02d403c3082900f0c1c6c03c301db00f0c074c03c3010f00f0c0fe403c303ed00f0c082403c3035100f0c0d1c03c3086900f0c07ac03c3040100f0c100c03c3080500f0c0e0403c3015b00f0c06040f35010f80f98043e07fa010f80438043e03d6010f80e58043e0e3e010f82918043e0eaa074e8081c0e5c020707f50081c098c0207))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7e50081c07d40207071b0081c076c020701eb0081c073c020701cb0081c0ab40207071f0081c0a5c0207051903a74027e0d86009f81cc8027e0736009f80288027e009a009f81d18027e073e009f827d8027e1046009f826a8027e041a009f83848027e045e009f811a8027e0a4a009f81c48027e047e009f84258027e0a42009f81888027e035e) (ReplayFast.packedGroup 0 0x20703a30081c0e7c0207039b0081c098c020703690081c027c0207))))
def a1 : List (Nat × Nat) := [(11,0x18403c017008803c012005), (24,0x9f02000b403c017008803c012005), (59,0x6dc2fc101070030017c0b805502a411c07a030010005c017), (66,0x4001e80e006002e015209903c0180090040), (67,0x4041c20be05c027c132096047022003c018), (79,0xdb85f82000ec07002f81700aa04e02380f4075030012008202e0140070030017), (90,0x47007802000e806802800c), (112,0x80830417c0bb05c027c13209604702200c004001700a003c018), (115,0x6082f816e0af05502a411c02e), (117,0x80830415c09803a818005c018), (129,0x36e17e08003b01700aa04f827013208e04401e80ea060024010405c02800f0070030017), (135,0x8083681820be05c027c13809904b024811c0880300078038018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32f838f80cbe0d16074e8042c0c7c010b06c30042c1884010b05c90042c1d1c010b00850197c0984065f07090197c076c065f0837034b40c7e0e8a031f80f9809a2006306b50018c0e84006307850018c0e6c006300030018c0004006307f50018c0e8c0063039f0018c098c006300050018c0d94006303630018c20a4006308450018c074c006303bd0272400b6002e002d841a800b60d6a002d81d0800b60f0a002d81cd800b60732002d8024800b600a2002d8026800b606d2002d8008800b6001e002d8000800b60006002d8002800b606ca002d81d1800b6073e002d8397800b6073a002d835b800b60d66002d8358800b60d5e002d81b1800b606ea002d8364800b60062002d842f800b6063e002d83c8800b600da002d8037800b600e6002d80c3800b6016a002d8402800b6006e002d835f800b606e6002d8030800b6005a032f81d280cbe0f1e032f819780e9e072e03a781fd80e9e074e03ff820380ffe041a03ff812a80ffe045e03ff819680ffe071203ff80bd81072074f039b01d3c217c074f036901d3c07ec074d03fb81cb80fee094a03fb841680fee041a03fb81ca80fee02f603fb81c4808ba074f036901d3c0e6c074f085f01d3c0e94074f078f01d3c0e8c074f039f01d3c1cbc074f02b301d3c15f4074f053f01d3c15dc074f071d01d3c0834074f01cd01d3c0954074f022f01d3c1d5c074f029901d3c1d9c074f032d03be40e960ab203a5820580e9603f604a88197c1b0c065f039b0197c217c065f03990197c0144065f004d0197c0e8c065f039f0197c0cbc074b040701d2c0fa4074b040b01d2c209c074b020d01d2c08bc074b070901d2c0e24074b082101d2c0e54074b019b00bd40cbe070e032f81cd80cbe10be032f81b480cbe065e03a580fd80e96074a04a480fdc07ec103d03a5836180e96070e03a581cd80e9610be03a581d180e96073e03a5825480e96104a03a5810680e96046a03a5838480e96047e03a5825d80e96096a03a583cf80e96054203a5807d812ba065f06c30197c0e6c065f085f0197c0da4065f03a30197c0e7c065f072f0197c027c065f057d0197c14fc065f05330197c15dc065f05590197c1d24065f071d0197c0834065f022f0197c1cf4065f01cd0197c0954065f072b0197c1d5c065f02990197c1d9c065f075d0197c0ba40ef9031f81d180c7e073a031f836480c7e0736031f81cc80c7e0092031f81b480c7e063e032f81bb80cbe0656032f819780e96016a03a5818e80e96007203a580168201206ef039701bbc1b2406ef037501bbc104c06ef040d01bbc0d4406ef035901bbc0d5c06ef034701bbc106c06ef041501bbc106406ef041d01bbc03e406ef070901bbc056c06ef003701bbc05b402d1032f81b480cbe0736032f81cc80cbe0092032f818f80cbe10be032f81d180cbe073a032f836480cbe06ea032f81cf80cbe0656032f805a80cbe0072032f80be80cbe100a032f801b80cbe06e6032f803080cbe005a032f808180cbe065e037783a280dde0412037781a880dde0f06037780e580dde0f560377814b80dde01f205788197c0e5c065f03990197c0e6c065f00510197c0134065f03690197c0e8c065f039f0197c1cbc065f05390197c1554065f020d0197c08bc065f02550197c0e24065f032d0197c05ec0ae9032b841580cae10660830818fc0e6c063f085f018fc0e8c063f039d018fc1b24063f039f018fc0af4063f00b5018fc20ac063f0831018fc1d24063f081f018fc1034063f0789013440af6074602bd81ce80af60d9202bd81cc80af60d6e02bd81cd80af6007202bd802080af6100a02bd835f80af606e602bd801680af6063a02bd815e80c7e080e031f820680c7e01ce040a818ec1e240f6102bd81d180af6073a02bd836480af6100a02bd801680af606e602bd81cd80af610be02bd81cf80af6020602bd818280af6057a05388182c1d14060b01ff013440af60d8602bd81d180af6073a02bd836480af6100a02bd801680af606e602bd81ba80af6006e02bd81cd80af610be02bd840880af60aaa02bd838480af6041a02bd811a80af6107602bd811f80af60f9e02bd807d815b20207053f0081c15ac020700e702ac400c60d6a003181d0800c60f0a003181d1800c6073a00318364800c606ea0031800b800c6106a003181cd800c6073200318024800c600a200318026800c606d200318008800c6001e00318000800c6000600318002800c606ca0031835b800c6073e00318359800c60d6200318357800c606c600318131800c60062010383c88040e00da010380378040e00e6010380c38040e016a010384028040e006e0103835f8040e06e6010380308040e005a010380f08040e020602bd81cb80af6057a0305818280c7603a6031d842680c7603d2031d83de80c760656031d81c080c760f3604988182c0e5c060b03990182c0e6c060b00510182c0134060b03690182c0e8c060b039f0182c1cbc060b03ed0182c0fc4060b020d0182c08bc060b02550182c0e24060b032d0182c05ec080502bd81b480af603c202bd81d180af6073e02bd81cd80af604c602bd804380af6056602bd80f78207a056703970159c0e640567039b0159c01440567004d0159c0da4056703a30159c0e7c0567072f0159c1354056704fb0159c08340567022f0159c0954056703890159c0cb40567017b029340786074601e181cf80786073601e183a0807860e8601e1821c8078607da01e180e981f92020703870081c0e8c0207039f0081c0e6c020702630081c0e64020700510081c0134020703690081c1cbc0207010300f0c0784056701d30159c2134056701e90159c1ef4056703810159c1184056704390159c0834056702550159c08bc0567032f0159c0e2405670173024c407860d8601e181c380786074601e181cf80786073601e181318078606d201e181ce80786013e01e181f68078607e201e183f280786041a01e1812f80786046a01e1811f8078607f601e1807c80786109604008081c0da40207010300f0c07bc103d) (ReplayFast.packedGroup 4 0x85835a802160742008583c280216073600858001802160002008583fa802160746008581cf8021604c60085801680216002e0085841a802160732008580248021606d20085800780216000a008581b280216073a0085835b802160d6600858358802160d5e008581b1802160062008581b680216016a00858020802160d7e0085804280cbe065e03fb83f280fee0e3603fb80ec80fee04ae03fb80fb80fee086203fb822480fee074e03fb800580fee0fd2045880fbc07dc04d103a7800080e9e000603a7800280e9e0d6a03a781d080e9e0f0a03a781cd80e9e06c603a7835680e9e0d4a03a7821880e9e084a03a7823780e9e08e603a783c380e9e041e03a78139806d2065f04750197c10e4065f044f0197c1d14065f02430135402160736008583fa802160746008581cf8021604c6008581b280216063e0085804280cbe0016032f840080cbe0fe6032f838d80cbe03b6032f80fa80cbe03d6032f80e780cbe0396032f815680cbe0e3e032f814b80cbe0cfe074e8042c0e8c010b039f0042c0e6c010b02630042c1fd4010b031f0042c1b0c010b072f0042c0e74010b032f0042c1884010b05c90042c0f8c010b06930042c1a1c010b07470042c1ca4010b073d0042c1c7c010b086d0042c1f7c010b025b0042c097c0109032f81d180cbe073e032f81cd80cbe04c6032f83f280cbe03ea032f838d80cbe03b6032f80f580cbe039e032f815680cbe0562))
def a2 : List (Nat × Nat) := [(22,0xb403c017008803c012005), (24,0x80027c12c06002000b003c01c008803c012005), (66,0x20009f02000f003c017008803c012005), (129,0x38017c0b7055027811c06002000b805001e), (240,0x36e0b904f825811c0600140078038018), (251,0x8003841820be05e02e013e040), (253,0x38417009d04c8258110018), (345,0x6dc2fc10107002f81700aa04e02380f406001700a0038017), (350,0x1b708e840013c08e030012008003801800b405002400f006002800c), (386,0x8003841820be05d82e0132040), (398,0x1b705f810005c01e), (399,0x80030417c0bb05c027c132040), (405,0x5b827813209604401800900400140078038018), (443,0x80827813006002000ec06002d012007803000c), (466,0x1700ae04f02581100600170078038018), (467,0x300130096049023811404e0200044012005)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85f00e9c07ec03a7039900e9c0e8c03a7039d00e9c1adc03a7039f00e9c00cc03a700b500e9c010403a7007d00e9c1afc03a701d300edc1e24060901d383618074e074201d383c28074e073601d3842f8074e06ca01d382b38074e0ade01d381e28074e102601d384088074e052e01d380058074e0e1201d380e68074e0ad201d3838f8074e03a601db81548076e0556074e80e9c15a403a7028700e9c15cc03a703c500e9c15bc03a702c300e9c0dfc03a7029d00e9c1f3c03a702a100e9c1d3c03a7007b00e9c09c403a703790141400c607360031842f800c60746003181cf800c60e5e003181cc800c6073a0031835b800c60aa6003183a3800c60fe2003183c8800c600da00318039800c6016a0031835f800c6096600318361800c6103a081e800fc00b4003f0017000fc20d4003f06b5000fc0e84003f0785000fc0e6c003f0399000fc0124003f004d000fc0da4003f0011000fc004c003f000f000fc0004003f0003000fc0014003f0365000fc0e8c003f039f000fc1cbc003f039d000fc1adc003f06b3000fc1ac4003f06af000fc0d8c003f0263000fc007c006306c70018c1e440063006d0018c01cc006300810018c02d4006306bf0018c0784006306c30018c074c006300850018c00c403b7008700edc135403b703bf00edc148c03b7051700edc131c03b704eb00edc1d1c03b7072900edc1cf403b7071f00edc076403b7051d00edc002c03b707e9027d407660d6a01d981d0807660f0a01d981d180766073e01d981cd8076606c601d98356807660d4a01d98436807660fbe01d980ec8076e0f0e01db81078076e04e601b480e9c1ad403a703a100e9c1e1403a7036500e9c000c03a7000100e9c078403a7000500e9c0e8c03a7039f00e9c0e6c03a7036300e9c1ab403a706a500e9c076c03a707e500e9c1c6c03a701d900e9c074c03d303ef00f4c0fac03d303ed00f4c0fd403d3072900f4c1e1c03d3020f00f4c06d403d3021d00f4c09cc03d3023700f4c0fdc03d3000b01f84076e06ca01db80f08076e074601db81cf8076e073601db81318076e0e5e01db821c8076e092a01db81d98076e089e01db81fc8076e0e8e01db83948076e03a601db839e8076e03d201db83908076e10da01db82468076e001601db83f481182006303a10018c1e14006303650018c0784006303a30018c0e7c0063039b0018c098c006300850018c00c403b707e500edc07d403b7071b00edc076c03df01eb00f7c073c03df01cb00f7c0ab403df071f00f7c0a5c03df051903a7400c60742003183c2800c606ca003180f0800c6010a003181d1800c6073e003181cd800c604c60031826a800c609d600318018807be001601ef83f4813ea010b01ef040f400c60d86003181d0800c60f0a003180f0800c60736003181d1800c6073e00318397800c6073a003181df800c60a4600318275800c610460031828e800c60e8e00318394800c60e120031839e800c60a4a0031838f800c610da003183ef800c604b60031812f8213a003f002d000fc005c003f0369000fc0004003f0003000fc0014003f0365000fc1ad4003f03a1000fc1e14003f03a3000fc0e7c003f039d000fc0e6c003f0363000fc1fd4003f001f0018c1b34006306cb0018c20a4006300310042c074c010b08710042c1cec010b03bd0042c0ff4010b04010042c0d4407f1001f835a8007e0742001f83c28007e0736001f80018007e0002001f83fa8007e0746001f81cf8007e04c6001f80168007e002e001f841a8007e0732001f80248007e06d2001f80078007e06ca001f81ce8007e0d6e001f83598007e0d62001f83578007e065e001f800f802160d7e0085802080216016a008584148021604ae008580e98021607f2008581f78021607da008581f98021604860782800fc0cbc003f0085000fc0e5c003f06b5000fc0e84003f0785000fc0e6c003f0003000fc0004003f07f5000fc0e8c003f039f000fc098c003f002d000fc005c003f0835000fc0da4003f0011000fc004c003f000f000fc0014003f0365000fc0e74003f06b1000fc1abc003f0363000fc1ab4003f001f0158c1f940563025b0158c095c056301f10158c002c056302090158c0d44056303570158c1e0c056300eb0158c1efc056302390158c039c0563070902d640826086202098224808260fd2045880f8c1ad403e303a100f8c1e1403e303a300f8c0e7c03e3039d00f8c1f9403e3025700f8c076403e3071b00f8c0e6c03e3000300f8c000403e307f500f8c098c03e303a700f8c082403e3078300f8c07ac03e302b100f8c113403e30243021b4007e0d86001f81cd8007e0fea001f81d18007e073e001f81318007e0e5e001f823a8007e0872001f81d98007e084e001f82418007e089e001f83a28007e0486001f83948007e04da001f810e8007e042e001f839e8007e03e2001f840d8007e041e001f81068007e070a001f81698007e05a2001f80e08007e003e03ff83c380ffe08c203ff824b80ffe092603ff83a980ffe024203ff80ec80ffe0e1203ff83dd80472065f00850197c1ad4065f03a10197c1e14065f039b0197c000c065f00010197c1fd4065f03a30197c0e7c065f02630197c00b4065f00170197c20d4065f03990197c0124065f03690197c003c065f03650197c0e74065f06b70197c1acc065f06b10197c1abc065f03630197c021c065f03fb0197c1fcc065f000b0197c0cbc07ff06c301ffc1cec07ff06bf01ffc073c07ff004101ffc02d4103103fb83a280fee03e603fb81fe80fee04da03fb80f680fee03d603fb80e580fee0e2e03fb838f80fee03b603fb83aa80fee0e9e03fb831780fee048605f08197c1ad4065f03a10197c1e14065f039b0197c000c065f00010197c1fd4065f00050197c0e8c065f039f0197c1cbc065f03630197c1ab4065f06a50197c1884065f067b0197c1724065f05990197c0f8c065f06930197c1a1c065f07470197c1ca4065f073d0197c1c7c065f086d0197c1f7c065f01d90197c1e1c065f020f0197c09cc0369) (ReplayFast.packedGroup 3 0x74d0040c0a34010302710040c0b2404f1003181d0800c60f0a003181cd800c610be003181b2800c60746003181cf800c60e5e003181cc800c6073a0031835b800c60062008180fd8020603a6008183c88020600da0081803980206010201db805a8076e0d7e01db82538076e094a01db82568076e0d8601db83a38076e0e5201db814b8076e104a01db839e8076e0e1201db838f8076e097601db80ed807a6001601e981d2807860f1e07e880edc12dc03b703b700edc12c403b701db00f0c0aa403c302ab03a74076e096201db81438076e096e01db81db8076e058601db81bf8076e053a01db81508076e0e9e01db82578076e04e201db803d8076e06f2028280e9c0e8403a7078500e9c0e6c03a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c1820980706073a01c1814380706010201c181f480706038201d3805a8074e052201d383a98074e00da01d381608074e107e01d383c88074e040e01d3812c8074e0486026a8040c0e84010307850040c0e8c0103039f0040c1d1c010307210040c0a8c0103083f0040c1e7c010307b70040c0c4c010303150040c0b7c0103074f0040c1d740103) (ReplayFast.packedGroup 1 0x1c1820d807060e5201c181d0807060f0a01c181d180706073e01c183a380706073601c18397807060e7a01c1820780706075201c1820280706082e))))
def a3 : List (Nat × Nat) := [(15,0x27c03c017008803c012005), (24,0x10004f026412c08804201800a004802200f807803801800b0050024010007803401800a004401e00c), (64,0x2000fd07a03c81c20cf06482b41520a204e825412408804201f0090044), (66,0x2e013e09d04c8258110018), (224,0x10007a033c1700ad054827813009004402100f8060024011007c03c01c00c004001e00d006002800c), (236,0xf206a033c1920a9051027c12c0920470078012005), (240,0x36e0af05682a411c02e), (248,0x101070827c130096047013808002c00f0044012005), (260,0x36e0c005f026011c04001700b0050018), (509,0x70030417c0bb05c027c13209604702200c004001600a003c018)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db81868076e05ee01db82e98076e02b6017880e9c0e2c03a703a300e9c0e7c03a7059d00e9c16c403a7021f00e9c1e3c03a705c500e9c160c03a703cd00e9c173403a7039b00e9c0e6403a705d100e9c00f403a7038900e9c08bc03a7025100e9c085403a701d300edc0e5403b7017900edc0e4403b7084b00edc0b6403b702df03ae4074e074601d381cf8074e0f8e01d3818880cda00eb039b003ac1d0c00eb03a3003ac0e7c00eb07890182400b606c6002d835a800b60742002d83c2800b60736002d83a1800b603f6002d81cc800b60746002d81ce800b60d6e002d81cf800b60d66002d8358800b60d5e002d83c8800b600da002d8039800b6024e002d80c3800b6016a002d835f800b6005a00758260801d609ce00758264801d609c600758274801d609de0075814b801d60f1e00758106801d6039a0075839b801d6043600758164801d6059a007583ae801d605d600758113808ba005b06c30016c0d8c005b06b50016c0e84005b07850016c0e6c005b07430016c07ec005b03a30016c0e7c005b002d003ac133c00eb04cb003ac134c00eb0297003ac1e3c00eb021f003ac0a1c00eb01cd003ac1cdc00eb071f003ac01d403a7015f00e9c135c03a702e500e9c08ec0465015f80d78057e033e015f826e8057e09c2015f817b80c3200eb03a3003ac0e7c00eb04cb003ac087c00eb078f003ac1d1c00eb06c3003ac044c00eb080d003ac01d402bf04d700afc0b6c02bf023b01154044e0d86011381d18044e073a011381cd8044e0e120113826e8044e061a0113817b8044e09c2011380ad805e200eb038b003ac0e8c00eb039f003ac132c00eb021f003ac1e3c00eb04db003ac133c00eb03b9003ac12fc00eb039b003ac0e6400eb080d003ac00f400eb0389003ac08bc00eb0251003ac085400eb00750089c0e54022701790089c0e440227084b0089c0b64022702df03ae401d609c20075818880cda005b06b50016c0e84005b07850016c0e8c005b039f0016c1d1c005b07050016c1b0c005b039b0016c1d0c005b072f0016c0e74005b03630016c1ca4005b01e10016c1cf4005b05010016c0eec005b04f70016c13e4005b071f0016c0a5c005b02870016c00fc005b07090016c1c34005b070b0016c1414005b004f0016c13f4005b01af0016c00f4005b002d003ac005c00eb026502834013e0e52004f81228013e05a20216801fc140c007f02d30183400b60e0a002d8386800b60e16002c801ec047c007b011d001ec0e1c007b0385001ec212c007b0277001ec0c54007b027103a7400b6073e002d81ce800b60712002d800b800b60a0e002d8188800b6055e0332800bc1aac002f06a9000bc0e54002f0179000bc0424002f010d000bc057c002f06f1000bc03940da9000b841a8002e06d2000b80088002e0026000b80078002e0002000b80018002e000a000b835a8002e0742000b83c28002e0746000b81ce8002e0736000b83598002e0d62000b83578002e06c6000b83568002e002e000b80168002e003e000b8005800f60d8e003d8365800f60656003d80388104a001703a10005c1e140017039b0005c217c001703990005c01240017004f0005c01440017004d0005c0da4001703650005c0e8c0017039d0005c1adc0017000b001ec00f4007f0413001fc101c007f0409001fc074c007f0071001fc1e44007f0073001fc00fc0d7d007181d1801c6073e00718204801c60e8e007181cd801c610be00718206801c60f12007183e981e0a007f0407001fc104c007f0397001fc01c4007f0187001fc00fc00eb0709003ac106400eb07e7003ac0cfc00eb0415003ac107400eb01130018400fe030e003f8038800fe0826003f81cb800fe0836003f8417800fe069a003f8018800fe02260414801ec0e6c007b085f001ec0e64007b0049001ec0134007b0369001ec0d94007b03a3001ec0e74007b06b7001ec0e7c007b003f001ec1afc007b003d003ac01d403b700b500edc01b403b7079100edc204c03b7031d00edc1d1403b707ff00edc076c03d3078300f4c070403d30239029b401d607360075842f801d6074a007583c7801d60ffe007580fd801d6094e007580f081292007f0041001fc01cc007f00b5001fc1e440655003d81cb800f60736003d842f800f60732003d8024800f6009a003d81d1800f6073e003d8397800f60d86003d801e800fe0a7e003f8299800fe0aee003f81e3800fe0aa6003f8394800fe0e8e003f839e800fe0e3a003f8259800fe016a003f8036800fe0242003f83c8800fe0ad6003f8121800fe043a003f810b800fe041e003f81c2800fe05a2003f83c3800fe0af6003f8110800fe0f32003f81c3808aa007b039b001ec217c007b0399001ec0124007b004f001ec0144007b004d001ec0da4007b03a3001ec0e74007b06b7001ec00f4007f00b5001fc00fc00eb006d003ac05f400eb0791003ac076c00eb007500f4c14e403d3053b00f4c07fc03d3029700e54076e0a9e01db82a88076e03fe01db814b8072a00eb0399003ac0e6c00eb004f003ac014400eb004d003ac0e8c00eb039f003ac1d1c00eb007500edc1e2403b7024303c1401d6072e0075803a8076e0e1201db82b88076e0fce01db819f8076e0ada01db82ba8076e0226003080e0c090c0f05007581cb801d60ae60075819d801d6069a007582ba801d60ada00758089800c2007b085f001ec07ec007b0397001ec0e74007b032b001ec20b4007b0791001ec01c4007b0075001ec061c007b0031001ec00f40383011300e0c0194038304b500e0c056c0383034d025d400c6072a003181cf800c6073a003183f7800c600c2017a8005c0d9c001703650005c0e84001707850005c0e64001703a30005c0e74001706b70005c0e7c001700310005c101c001704090005c1d1c001701d30005c002c0383041100e0c070403b706bf00edc010403b7007300edc02d403b7079100edc2184081901c1820380706074201c183c280706073601c1842f807060d8601c18413807060e1201c080e9c07840815) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7500c8c0e6c0323074300c8c07ec0323059d00c8c1334032305c500c8c16c4032305c700c8c02d40323029700c8c0a1c0323012100c8c05f4032301cd00c8c1c7c032301e900c8c172c032301d300c8c045c032301a300c8c064403eb05cf00fac174c03eb02f701864045e0f1e011781e68045e0b9a011781d18045e073e011781cd8045e0ba2011780f78045e072a011780cb8045e022e01f582e7807d602e601f58186807d605f601f581c8807d60e9e01f5814e820fa03df05d300f7c0c4403df02ef00f7c0abc066501d382ce8074e0b6201d380f48074e0b9601d383618074e03b601d280f4c1e3c03d302e500f4c08ec0f5101db83618076e074601db81ce8076e073601db83848076e0b9e) (ReplayFast.packedGroup 2 0x1d3831e8074e0c6a01d381438074e07b601d383208074e074201d383c28074e074601d381cf8074e0c8a01d3801e8074e071201d380e9807d6072a01f580bc807d6072201f58425807d6107e01f581c3807d605c201f581bf807d600f2063680e9c191c03a7031100e9c0abc066501a3827a8068e0f1e080880c8c1b0c0323))))
def a4 : List (Nat × Nat) := [(5,0x3c017008803c012005), (11,0x2fc08003f81d80e407103781900bc05602a00f8076005), (22,0x80038413209604701d80bc056028013809004101f00f007003001700b005002000d0060012005), (24,0x6ec2fc12e04001fc0ec06e01f00c005e026), (30,0x17008003f41e80f207803601a80d0067832417609204402000f80710370140090030), (31,0x4001e80d806482e015c0a904e01e005c01c), (39,0x3c41920b805682a4110028), (56,0x1b7070827813004001600a003c018), (58,0x36e1000708304132040), (137,0x6dc2fc10006c02e015009c04001f40ec07502f00f805001c), (139,0xdb85f82000f407083601a80cf06002e015e0a804081f00ec07102f010007c028), (175,0x8003d01b00b805b82a0138081038810405001c), (200,0x6dc2000e1054026412c08e04402100ec07502f014009c04802000f807803001700b005002000d006002800c), (209,0x1b7060027011c04001700b005001c), (224,0x70830417c0bc05c02b4152040), (233,0x5f82e014c08003d01e00e106c035019e0c005f02b815a08804001f00ec05e028012008804001f00c005c00c), (237,0x6dc2fc10006c03001700a804001f40ec07502f010007c028), (244,0x6dc1e20cf06002bc15a08e042010005c028), (247,0x8003f41c20cf06002f81760af05401f8080028)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25983c88096604c60259812c809de0b62027782d9809de03fe0277814b8072a04c7059d0131c167c04c701ff0131c0a5c03950259835a809660742025983c2809660f1e025981cc809660746025981ce809660d6e025981cf809660d6602598358809660d5e02598356809660e8e02598122809660346025982e380966016a025980f4809660082025980be809660b960259835f8095e072e025781d18095e073a025781cc8095e0e0a0257812b809660ba202598384809660e2202598387809660b9e0259819f809660ba60259800b81e0204af0705012bc0e5c04af0349012bc0cec04af05cf012bc174c04af070d012bc1c2c04af001700ba4091604720782811bc0e5c046f06b5011bc0e84046f0785011bc0e64046f03a3011bc0e74046f06b7011bc1acc046f06b1011bc1abc046f006d011bc01cc046f0187011bc02d4046f06bf011bc1364046f04cb011bc1e3c046f01a7011bc2034046f0709011bc1c44046f070f011bc1374046f0353011bc0cfc046f04d7011bc1384046f001703c04069e09b201a781cb8069e069201a7819d8069e069a01a7826e8069e09c201a7826b8069e0e1a01a783858069e002e01748016c1ad4005b03a10016c1e14005b06b30016c1ac4005b06af0016c0d8c005b002d00d3c069c046f0439011bc113c046f01e102304069e074601a781cf8069e073601a783a18069e034e0237811b809160f220245811d809160c4202458308809160f12024583a280916047a026a811dc0e8c0477039f011dc1d1c047701e1011dc18ec04770789011dc090c04d5023781cd808de0e86023781cc808de0746023781ce808de0d6e023781cf808de00da02378039808de016a0237835f808de0d8602378103808de0c5602378275808de07b202378317808de0c220237838e808de0f1e023780e6808de052602378147808de0532023783a7808de0c6202378384808de0ffa0237814f808de062a083e8103c0e6c040f07430103c0e8c040f039f0103c1cbc040f07470103c1ca4040f01e10103c1cf4040f071d027d4069e073601a783a18069e074601a781cf8069e0baa01a782dc8069e0b4a01a783c78069e0e8e01a780408069e0f2201a782e48069e0472026a8040c0e8c0103039f0040c1694010307470040c16e40103021f0040c1e3c010303cf0040c17c40103039b0040c1d0c0103072f0040c0e640103039d0040c1adc0103006d0040c01cc010300b50040c1afc010304d50040c1c74010301cd0040c0a4c0103028f0040c0a640103074f0040c17cc010301d70040c1c24010302610040c0c540ff9002d835a800b60742002d83c2800b60746002d81cf800b60736002d8359800b60d62002d8357800b606c6002d8356800b6005a008180408069e0fea01a780ca8069e033e01a782248069e088e01a783c48069e0e8a01a7811e809aa033f03a300cfc0e7c033f074700cfc0784033f045900cfc1e24033f02430135406560736019583fa806560746019581cf8065608620195821680656085e019583c4806560e8a0195811c809aa010303a10040c1e14010303990040c0e8c0103039d0040c1adc0103039b0040c1e440103006d0040c01cc010301870040c02d4010306bf0040c1b0c010301950040c1d040103008100cfc0fbc033f044b00cfc111c033f078f00cfc0834033f019f00d3c1c24034f045300d3c0a54034f02d301834067e073e019f83a48067e088e019f81ce8067e08aa019f81518067e0f72019f841f8067e08ae019f81c88067e04ba019f83d98067e0712022e8040c0e84010307850040c0e6c010307410040c1b0c010301e10040c116c010303f10040c117c0103008100cfc1c24033f046900cfc0a54033f02d301834020608ce0081822d80206075e00818211802060742008183c2802060736008183a0802060746008181cf802060e8e00818397802060e520081839e802060102046a80cac1b0c032b03a300cac0e7c032b039b00cac10cc032b03ed00cac10b4032b019f00cac1c24032b07d900cac1104032b029500ca4067e033e019080cac1b0c032b03a300cac0e7c032b039b00cac074c032b019f00cac069c032b01950103c1104040f04450103c0bdc0619019f83a48067e0886019f81518067e0f72019f83f18067e088a019f80cf810ea03a706c300e9c0e8c03a7039f00e9c0e7403a7039b00e9c064403a7070900e9c110403a7030d00e9c0bdc03a7044500e9c056c02f1019183a480646088601918151806460f720191841f80646088a019181c8805e2005b06b50016c0e84005b07850016c0e64005b03a30016c0e74005b06b70016c0e6c005b06b30016c1ac4005b06af0016c0d8c005b07430016c07ec005b002d00c8c01d4032301a300c8c02d40323004100c8c1afc032306af00c8c1ac4032306b500c8c0e840323078500c8c0d8c0323039b00c8c1d0c032301fb00c8c01d4032301a300c8c02d40323017d00c8c04840323007d00c8c1ab40323019100e9c074c040f061f0103c07840c7101d3835a8074e074201d383c28074e00ea01d381cd8074e0e8601d381d18074e073e01d381b18074e03a60207830e8081e0c16020783e48081e0c4a020782c68081e052e020783c78081e039a0207839b8081e0436020781648081e059a020783ae8081e05d602078113808ba03a706c300e9c1ad403a703a100e9c1e1403a7007500e9c0e6c03a7074300e9c0e8c03a7039f00e9c1cbc03a706af00e9c0d8c03a7074700e9c1ca403a701e100e9c1cf403a7063500e9c1c7c03a7029700e9c013c03a7063d00e9c07d403a7070900e9c1c3403a7070b00e9c191403a701d30103c065c040f06470103c0c44040f07b90103c212c040f037f0103c0a84040f03870103c01e40c6d01d383228074e0c7a01d3831a8074e050e01d381ed8074e0c8201d383828074e0d8601d3835a8074e074201d383c28074e074601d381cf8074e073a01d381cd8074e0d5e01d381b18074e03a60207801e8081e04ca0207800b8191a03eb064300fac0b4c060d) (ReplayFast.packedGroup 3 0x6b1012cc1abc04b3006d012cc01cc04b30127012cc061c04b300b5012cc1afc04b302590131c138c04c704f70131c013c04c704fd0131c098c04ef0505013bc1c2404ef0503013bc0cfc04ef0507013bc056c02f1026383828098e072e026381a48098e0676026382818098e0a0e026383868098e0e160263800b805d204b3039b012cc1d0c04b301fb012cc0e8c04b3039f012cc1e3c04b301e1012cc083404b304ef012cc130404b304e7012cc0a5c04b301cd012cc1cdc04b3021d012cc086c04b3023f012cc0e1404b302c9012cc0b3404b304ed012cc047404b3075d012cc0e2404b302270117408de06c60237835a808de0742023783c2808de0736023783a1808de03f6023781d1808de046e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb5013bc0a5c04ef0121013bc073404ef0737013bc087404ef021b013bc08fc04ef0385013bc0b2404ef02cd013bc188c04ef011d013bc1d7404ef0389013bc089c045d026383a28098e047a0782812cc0d8c04b306b5012cc0e8404b30785012cc0e6c04b30743012cc07ec04b30397012cc0e6404b303a3012cc0e7404b306b7012cc1acc04b3) (ReplayFast.packedGroup 1 0x13bc0e6c04ef0743013bc07ec04ef03a3013bc0e7c04ef072f013bc1e3c04ef01e1013bc083404ef0255013bc1dc404ef0263013bc068c04ef058d013bc187404ef))))
def a5 : List (Nat × Nat) := [(22,0x20009604701d80c005e02b014009c04801f00f007003001700b005002000d0060012005), (64,0x1b70a083801920a804c825811c08803000f007002e01600a004802000d006002800c), (200,0x5f82000f407082ec15009d04c02000f807602f00f8050018), (202,0x1b708002a013004001700b0050018), (207,0x36e10005c02b4152098047010005c018), (211,0x5f82020fd07082a013807603a81780ac03e01d80a0038005), (233,0xdb85f82000e106c02e015009d04c02000ec07502f00f8050018), (250,0x4001e80d806483001700ae05481e008002e), (259,0x36e0f407002b4152099047018005c01c), (283,0x4041c20a804c825811c07602f015809c04801f00f007003001700b005002000d0060012005), (285,0x36e10007002e015a0a9047018008002e), (290,0x70830417c0bc05c02bc15a040), (299,0x6dc2fc101070830015007603a81c40bc05602000f8050005), (300,0xa084041c20a904c825811c07602f01580a004801f00f007003001700b005002000d0060012005), (305,0x70830417c0bb05c02bc152040), (315,0x36e0e105782a41320960470220100050024010007803001700b005002000d006002800c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7300cdc049c0337018700cdc02d40337080500cdc00dc033706bf00cdc0dcc0337006100cdc0e1c033706c300cdc06bc033704f700cdc0a5c033701cb00cdc00fc033701ff00cdc1c24033704f500cdc14140337084b00cdc0c440337050700cdc066c02f101af81c3806be074601af81cf806be073601af83c7806be041a01af8073806be046a01af8117806be043601af811f806be071201af81c2806be0f6601af80a3806be01f601af807c806be023a01af80e8806be0a2601af80d78210a03a3079f00e8c212c03a302a100e8c0c440a35015f80e68057e03a201ce80a3c147c028f02ef02954045e0736011783a18045e03f6011781ba8045e0732011781d18045e073a0117835b8045e073e011780a38045e0f220117803a8045e0b9a011781e68045e0b8a011782d88045e0b8e011782668045e052e011781438045e016a011780e68045e03960117801c8045e0082011780be8045e0e760117838f8045e100a0117801b8045e0d7e011780308045e070e011780af8045e02c2011782e88045e022e01db84258076e0f3e01db82e58076e062a01db815d8076e05ca01db83a78076e04e2028080afc1e3c02bf03a300afc0e7c02bf079b00afc076c02bf01ef02e84051e0736014783a18051e03f6014781ba8051e0732014781d18051e073a0147835b8051e073e014780368051e00de014780398051e030e0147805a8051e100a0147801b8051e0d7e014781dc8051e099e0147826d8051e0996014782698051e06e6014780308051e070e014783618051e052e014783c78051e039a014780e58051e0e3e014780ff8051e099a014780408051e02be014780b08051e09ae0147826f8051e1096014781728051e0f3e0147818a8051e045e0147815d8051e0e9e014781288051e04e2028a8040c1b0c010303a30040c0e7c0103079b0040c044c010304e10040c137c010303110425400b60002002d8001800b6000a002d835a800b60742002d83c2800b60d66002d8358800b60d5e002d81b1800b6005a0081811b8020601020147821c8051e089e014780f081182010303970040c0e6c010303a30040c0e7c0103072f0040c1d0c0103008100a3c051c040f07910103c055c040f058f0103c18bc040f06110103c1884040f078f0103c0834040f00e70103c08f4040f02550103c08c4040f076d0103c0874040f07670103c1cac0eb9015781cd8055e0e86015781d18055e073e015783a38055e0e52015780f08055e0c76015782c88055e0c92015783318055e006a015781218055e009e0157827d8055e043a0157810b8055e0cbe0157805a8055e0422015781c28055e059a015780908055e0eba015783cc8055e0446015781c3808aa028f039b00a3c1d0c028f039700a3c0e8c028f039f00a3c1cbc028f039900a3c0e74028f06b700a3c01b4028f007300a3c055c028f00b500a3c1afc028f06c300a3c081c028f062b00a3c0f64028f058f00a3c18bc028f061100a3c13ac028f078f00a3c0834028f074900a3c00d4028f071d00a3c0954028f073d00a3c0734028f072b00a3c0df4028f029300a3c0a3c028f029900a3c1d3c028f063100a3c075c028f070900a3c051c04ef07fd013bc0e1404ef029f013bc0c5404ef0219013bc0c8c04ef0261013bc08fc04ef076b013bc0d7404ef02fd03ae402060736008183a1802060746008181cf802060baa008182dc802060b4a008182f2802060102027783c7809de043e027783c8809de0fe60277801a809de04720277826a809de04660277805a809de071202778177809de02fa027780ba817da046f0001011bc000c046f0005011bc1ad4046f03a1011bc1e14046f03a3011bc0e7c046f039b011bc08dc04ef02770146c1d04051b028d0154c1e44055302910154c1124055304470154c1e24055307450154c08f40f05029181cd80a460e82029180f080a4604f204588146c0e5c051b00010146c1ad4051b03a10146c1e14051b03990146c0e8c051b039d0146c1adc051b06b30146c1ac4051b00730146c061c051b06bf0146c0a34052302910154c1154055307090154c114c0553033f0154c115c0553015b00bc40a460e0a029181cb80a4606920291819d80a46069a0291822980a4608ae0291822880a460e1a0291838580a46002e01748146c1ad4051b03a10146c1e14051b039b0146c1d04051b03970146c0004051b00030146c0014051b03a30146c0e74051b03630146c0784051b045b0146c013c051b04630146c0a340523046b0148c1c24052304690148c0cfc0523046d0148c056c02f1028d838280a36072e028d81a480a360676028d823480a3608da028d838680a360e16028d800b805d204ef0001013bc000c04ef06b5013bc0e8404ef0785013bc0e8c04ef039f013bc0e6c04ef042d013bc10bc04ef0747013bc1e3c04ef0259013bc1e4404ef0431013bc1fd40489025981cb80966000202598001809660d6a025981d0809660f0a025981cc809660746025981ce809660d6e02598359809660d620259803980966030e0259835f8096604b202778221809de0e1202778220809de067e02778222809de02b60178812cc10f404b30397012cc0d2404b3033b012cc0d3404b30441012cc111404b3043b012cc1c3404b3070b012cc005c02e9023781cb808de0d6a023781d0808de0f0a023781d1808de073602378358808de0d5e023781b1808de0e86023780fd808de046e0259812c809de0f220277813b80a36051a0291830680a460c160291814b80a4603fe01ca8146c0e5c051b06b50146c0e84051b07850146c0e64051b03a30146c0e74051b06b70146c1acc051b06b10146c1abc051b03630146c09e4051b01a30146c18d4051b00b50146c013c051b00410146c05f4051b063d0146c1afc051b028d0148c1914052307090148c190c0523033f0148c191c0523015b00bc40a360c7e028d81cb80a360692028d819d80a360c86028d832380a360e1a028d838580a36002e0174813cc0e8c04f3039f013cc1d1c04f30789013cc090c0f05) (ReplayFast.packedGroup 3 0x39d00edc1adc03b7078f00edc083403b7025500edc087403b7021b00edc1dc403b7023f00edc0e1403b7076500edc06bc03b700b500edc00e403b7004100edc048403b7017d00edc201403b7003700edc1afc03b7037300edc018403b7022f00edc0e2403b701d100edc1ecc03b7016100edc076c03df068f00f7c0bbc0d4101db81c38076e0f3e01db84258076e054201db81888076e0d3a01db807d81a1203a3038900e8c1e6c03a3011d00e8c1a2403a302ef034e406be098a01af8285806be0a1201af8166806be0eba01af8175806be044e022e80cdc0e6c0337074300cdc057c0337073700cdc07ec0337037500cdc0e64033703a300cdc0e74033706b700cdc0e7c0337006d00cdc01bc0337))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ef8320807be09ea01ef8143807be052e01ef805a807be039601ef80fa807be007201ef8020807be00fa01ef801b807be0d7e01ef81c3807be0e1201ef8322807be0f3e01ef81bf807be053a01ef8150807be057601ef83a7807be0c6e01ef8138807be00f601ef81bc80a0a03b7037500edc0e6c03b703a300edc0e7c03b7072f00edc0e6403b7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11781cf8045e0736011783a18045e03f60117808b8066e02be019b838b8066e0e6e019b838f8066e033601db839d8076e0f2201db803a8076e03b601ef831c807be0c6a) (ReplayFast.packedGroup 0 0x45e06ea011781d08045e0f0a011781cc8045e0746011781ce8045e0d6e))))))
def a6 : List (Nat × Nat) := [(22,0x25811c07603001780ac05002700f807803801800b805802000d0044012005), (64,0xdb85f82000ec06c02e015009c04001e80ec07502f00f805001c), (139,0x2000e104c825811c08803b01780ac050027012008803e01e00e006002e01680a004802000d006002800c), (163,0x7803bc15e09c03f01c009c01c), (171,0x6dc1c00ad054826412c08e04402000c0050024010007803001700b005002000d006002800c), (175,0x38417009904b0250110018), (215,0x7903a41cc0c005f02ec15e0a9053027011c04e024010005c01c), (232,0xbf05c01e00ef06002bc10007a03b01a00bc050027010007c030), (300,0x28210107082a013007602f015807c03c01c0044012005), (316,0x6dc1c20c105c02b4152040), (328,0x1b707082b4152098047010005c018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a700fec07fc03fb034700fec072c03fb029702ee4069e04ae01a782e98069e068605ca80cdc07ec033704cf00cdc13340337029700cdc07fc0395011781cb8045e0d6a011781d08045e0f0a011781cc8045e0746011781ce8045e0d6e011781cf8045e0d66011783588045e0d5e011780368045e00de011780398045e030e0117805a8045e100a0117835f8045e034e011780308045e09be011783cd8045e0e12011782708045e067e04dc804fc0da4013f06b5004fc0e84013f0785004fc0e6c013f0399004fc0134013f0051004fc0124013f002d004fc0004013f0003004fc0014013f0367004fc0e8c013f039f004fc0e74013f06b3004fc1ac4013f06af004fc0d8c013f0117004fc027c0337043900cdc12340337046100cdc1d040337078f00cdc08340337017300cdc1e44033701f5023a405ce08c201738037805ce030e01738402805ce06e601738030805ce045e017381c4805ce05de017383d981262013f0375004fc0e6c013f0399004fc0124013f0051004fc0134013f0369004fc0e8c013f039d004fc1adc013f039f004fc1d0c013f019b004fc027c02e7079100b9c07f402e7063b00b9c1e2402e7074500b9c09ac02e7003500b9c092402e704fb00b9c197c02e700b500b9c00e402e7004100b9c05f402e7080500b9c00dc02e706bf00b9c018402e7038700b9c03e402e706c300b9c199c02e7084b00b9c0c4402e7066900b9c1f4402e501fd81cd807f60e8601fd81d1807f6073e01fd8397807f6073201fd81ce807f60d6e01fd83c7807f6041a01fd812a807f60ee201fd80fa807f60cf601fd82cc807f60d0e01fd80fe8081e0406020782868081e039e0207805a8081e0e6e0207801c8081e0436020784028081e0eca020781668081e06e6020783ae8081e05d6022e80fec07d403fb03e300fec1c7403fb01cd00fec0df403fb029300fec0a3c03fb029900fec1d3c03fb069500fec07f4040f06bf0103c0114040f01550103c2014040f07c30103c0dcc040f06910103c08fc046901fd8361807f60e1201fd834b807f6062a01fd814f820fa03eb074500fac08f404d5009f81b48027e0736009f81cc8027e009a009f80288027e0092009f80cd8027e0e86009f81ba8027e0746009f81ce8027e0d6e009f81cf8027e00da009f80378027e00e6009f80c38027e016a009f84028027e006e009f835f8027e06e6009f80308027e070e009f83618027e013e01f581ee807d60c9201f58331807d609f601f5838e807d6039a01f58149807d6051e01f5814c807d60e9e01f58332807d60e1201f58333807d6062a084a804fc1b0c013f039b004fc1d0c013f0399004fc0144013f004d004fc0da4013f03a3004fc0e7c013f072f004fc1e3c013f020d004fc039c013f0255004fc08bc013f0771004fc0e24013f0767004fc1ecc013f009f00fac1d2403eb071d00fac1cf403eb072300fac1cac03eb075d00fac0bac03eb02e903514027e013e050c80cdc0e6c0337074300cdc0dd4033703a300cdc0e7c0337072f00cdc0e640337039d00cdc1adc033705d500cdc16e40337078f00cdc06440337079100cdc17240337074500cdc09ac0337003500cdc0904033704d500cdc17b4033700b500cdc00e40337004100cdc05f40337080500cdc00dc033706bf00cdc01840337038700cdc03e4033706c300cdc17d40337084b00cdc0c44033705f700cdc1f4402e5019181e7806460be2019180368064600de0191803980646016a01918402806460d7e0191826a8064606e6019183a4806460e3a019180e680646052601918147806460532019183a7806460be6019180eb806460e120191813080646062a05f4808bc0dd4022f0001008bc000c022f0005008bc1ad4022f03a1008bc1e14022f0399008bc0e8c022f039d008bc1adc022f039f008bc0e6c022f06b3008bc1ac4022f06af008bc0d8c022f011700c8c06440337074100cdc066c03eb079100fac076c03eb045900fac1e2403eb01ef00fac1d1403eb026b00fac0fc403eb024900fac02d403eb046300fac00e403eb004100fac00dc03eb06bf00fac0e1c03eb00fb00fac03e403eb06c300fac117403eb046b00fac0a840f3d01ef83a4807be03fa026880edc1ad403b703a100edc1e1403b7039b00edc1d0403b7000100edc000c03b7000500edc0e8c03b7039f00edc1cbc03b7036300edc1e3c03b7020d00edc098c03b7025500edc11cc03b7042500edc11bc03b7047b00edc0ec403b703a700edc089403b7022f00edc1d9c03b702eb00edc1d7403b702cd00edc1cac0435019b81cd8066e0e82019b81ba8066e0732019b81d18066e073a019b835b8066e073e019b80368066e00de019b80398066e030e019b805a8066e100a019b801b8066e0d7e019b81b98066e00c2019b81c38066e0d86019b80cd8076e08b601db81f88076e03b601ef8384807be08d201ef814a807be05a6030680edc074c08d5019b83618066e070e019b81cd8066e0e82019b81d18066e073e019b83c78066e041a019b811a8066e045e019b811f8066e0712019b83d98066e033601db80ed807be0e1201ef807c807be093601ef8242807be052a01ef816980c1a03b701d300edc123c03b702ef02504074e0546079e80cdc0fdc033702ef02014064606ea019181cc806460746019181ce806460d6e019181cf8064607360191821980646085e019183c7806460322019b83c88066e0fea019b82188066e0e8a019b81358066e04d2019b81208066e03fa019b821d8066e07da019b805a8066e0072019b80208066e006e019b835f8066e070e019b807d8066e01f2019b83618066e086a019b82218066e0542079e80c8c0dd40323039900c8c0e8c0323039d00c8c1adc0323039f00c8c0e6c0323006d00c8c01bc0323007300c8c061c032300b500c8c00dc032306bf00c8c0fb40323038700c8c1b0c0323019b00c8c1c240323016100c8c1f640321019b82218066e0546079e80c8c1b0c032303a300c8c0e7c032301d300c8c06440337029500cdc1c240881) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1a782878069e0eca01ae80a3c0e5c028f039900a3c0e8c028f039d00a3c1adc028f039f00a3c01b4028f006f00a3c01cc028f012700a3c061c028f00b500a3c2014028f06bf00a3c0dcc028f006100a3c1e6c028f014700d3c141c034f033b00d3c0cfc034f050500d3c1c240a05014781cd8051e0f1e014781068051e043a0147810d8051e045e0147811f8051e070a014781c48051e023a0146808bc0d8c022f06b5008bc0e84022f0785008bc0e6c022f0743008bc07ec022f0397008bc0e64022f03a3008bc0e74022f06b7008bc0e7c022f06b3008bc1ac4022f06af008bc045c034f079100d3c066c034f00b500d3c00e4034f004100d3c05f4034f080500d3c1afc034f006100d3c1e6c034f) (ReplayFast.packedGroup 2 0x6be074601af81cf806be073601af83c7806be041a01af8131806be043a01af810d806be045e01af811f806be070a01d080d3c0e6c034f074300d3c057c034f073700d3c07ec034f01a700d7c13dc035f04f500d7c0a5c035f01ff00e54069e073601a781d18069e073e01a783978069e0f1e01a781068069e04c601a7812a8069e0436))))
def a7 : List (Nat × Nat) := [(79,0x10004f02380c005e02b014009c03c01800b804001a00b8044012005), (139,0x80838415009904b01d80bc05602400f807803801800b405002000d0060012005), (163,0x36e14108083841700a9052027011c08803b01780a004e01f00f007003001700b4050024010006802800c), (185,0xa0838019e0be05d829813008e03b01800bc03e01e00ec06002e016809003000c), (200,0xa083801920be05d82e01640a804c825811006001e00e006403001680a004802000d006002800c), (205,0x3841700a804c825811004802000a0038018), (211,0x36e0e1054826412c08e044013809004001700a0038018), (215,0x36e17e0b803841700af05502a414808e04402000f407602f014009c04001f00c005c028), (233,0x8003f41e80ec07082ec13a07c), (237,0x7082bc15209804b023809c0400170044012005), (247,0x8003841820be05d82e013a040), (250,0x80030417c0bb05c02bc152040)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37d008bc1e74022f07cd008bc06cc022f01a1008bc06ac022f01b1008bc0dfc022f011700a3c0a64028f05d700a3c176c028f07e302cf4045e0b56011783ea8045e0fc60604803bc0e0c00ef04cf003bc080c00ef01cb003bc0df400ef0299003bc1e7400ef01b1026e400b606d2002d8000800b60006002d835a800b60742002d83c2800b60746002d81ce800b60736002d81b1800b6005a00778363801de0d9600778364801de0fea0077803b8045e013e011780758045e03c2011782308045e0c760117801a813ea01d706210075c113c01d7003502754027e0872009f82e48027e006a04d4803bc1ad400ef03a1003bc1e1400ef039b003bc000c00ef0001003bc0e8c00ef039d003bc1b1c00ef07f5003bc1b2400ef06cb003bc1b3400ef0005003bc0d8c00ef0077004fc027c01d701a70075c076c01d7029102234027e0336009f82188027e06a20442803bc1ad400ef03a1003bc1e1400ef039b003bc000c00ef0001003bc0e8c00ef039d003bc1b1c00ef07f5003bc1b2400ef06cb003bc001400ef0363003bc01dc013f01a7004fc076c013f019f0223401de0736007781d1801de073a00778363801de0fea00778364801de0d96007780cd80652005b06b50016c0e84005b07850016c0e6c005b03990016c0124005b00510016c0134005b03690016c0004005b00030016c0014005b03a30016c0e7c005b039d0016c1acc005b06b10016c1abc005b03630016c1ab4005b06a50016c00b400ef009f003bc03ac00ef0117003bc01dc028f03b300a3c109c028f048300a3c1234028f046100a3c1e3c028f020d00a3c05cc028f017900a3c1e44028f078700a3c11d4028f02250073401de0d6a007781d0801de0f0a007781cd801de06c600778357801de0d6200778359801de000a00778001801de0002007781b4801de073200778026801de00a200778024801de022e007783a0801de072e007781d1801de073a0077835b801de073e007780a3801de0f220077803b8056e0c76015b801a8056e09f6015b805a8056e0072015b80208056e02fa015b84028056e0d7e015b80308056e0f36015b83348056e0682015b819e8056e0cca015b83848199a00ef06b5003bc0e8400ef0785003bc0e6c00ef0741003bc0da400ef0005003bc0e8c00ef039f003bc0e7400ef06b3003bc1ac400ef06af003bc1e3c00ef018f003bc056c00ef00b5003bc00e400ef017d003bc201400ef0373003bc018400ef00e7003b4063e0d6a018f81d08063e0f0a018f81cd8063e0e82018f83c78063e0746018f81cf8063e0e5e018f81068063e04aa018f83b88063e072e018f80008063e000a018f81b18063e0d5a018f83528063e0e92018f801a8063e0e3a018f81f18063e0cf6018f82cc8063e0d0e018f80e68063e0526018f81478063e0532018f83a78063e03ae018f80bc8063e0f0e018f81128063e046a018f81308063e047e018f818a80d6a02f3027300da4056e0d6a015b81d08056e0f0a015b81cd8056e041a015b83c78056e0746015b81cf8056e06c6015b83568056e0d4a015b81df8056e0a2e015b82638056e0a3a015b82868056e01ce015b81128056e0f0e015b8139806d2028f039b00a3c0da4028f039900a3c0134028f005100a3c0124028f011700a3c1d04028f039700a3c0e8c028f039f00a3c1cbc028f039d00a3c01b4028f006f00a3c061c028f00b500a3c2014028f037300a3c0184028f079b00a3c051c02b703dd00adc192402b7066300adc13ec02b7066900adc1d2402b7071d00adc099402b701cd00adc0a4c02b7028f00adc1d3c02b701d700adc0c6404c1014781cd8051e0e82014781cb8051e06d2014781d18051e073e014783978051e0f1e014781068051e01ce014781598051e04aa0147811a8051e045e0147838e8051e047e014781968051e039a0147818180d72022f0397008bc0e6c022f03a3008bc0e7c022f072f008bc0e64022f039d008bc1adc022f0439008bc1754022f05b9008bc1d0c022f078f008bc0644022f0791008bc1724022f0035008bc1354022f00b5008bc00e4022f0041008bc05f4022f0805008bc1afc022f0061008bc1e6c022f05f7008bc0d04022f033d008bc17cc022f070902fa403ae072e00eb8016803ae000200eb8001803ae000a00eb835a803ae074200eb83c2803ae073200eb81d1803ae073a00eb835b803ae0d6600eb8358803ae0d5e00eb808b803ae028e00eb80c7803ae0f2200eb80ed803ae08b200eb80758056e06a2015b81a38056e0d7e015b82358056e08da015b80c18056e02b6017880c7c0e5c031f037500c7c0e64031f03a300c7c0e74031f06b700c7c0e7c031f006f00c7c01cc031f012700c7c061c031f080500c7c00dc031f06bf00c7c0dcc031f006100c7c1be4031f06c300c7c1e6c031f018f00d7c11b4035f033b00d7c0d0c035f046b00d7c03e408c5018f81c38063e0736018f83a08063e072e018f81d18063e073e018f83978063e0f1e018f81068063e04aa018f811a8063e045e018f83b88063e047e018f81c48063e0ece018f81968063e0922018f82158063e0912018f824e8063e05d6018f807d8063e023a018f83ae8063e0916018f81c28063e0e56018f813780b12028f039700a3c0004028f000300a3c1ad4028f03a100a3c1e14028f03a300a3c0e74028f025900a3c1e44028f043100a3c0d44028f035900a3c0d5c028f034700a3c110c028f043b00a3c1104028f044500a3c03e4028f070900a3c056c028f017900a3c063c02d1011781cb8045e0d6a011781d08045e0f0a011781cc8045e0746011781ce8045e0d6e011781cf8045e0736011783598045e0d62011783578045e06c6011783a18045e03f6011780af8045e0e6e0117808b8051e028e01af83c8806be034e01af805a806be007201af8020806be024201af80be806be100a01af835f806be06e601af8030806be0f3601af80d78074603a201fd80ff807f6068e01fd80e5807f6052e064e80e8c191c03a3033b00e8c0cfc03a3064500e8c1c240c85) (ReplayFast.packedGroup 3 0x15b81be8056e0532015b83d18173a022f039b008bc1d0c022f0399008bc0e8c022f039d008bc1adc022f039f008bc045c02b7014700adc1e2402b7074500adc09ac02b7003500adc132402b7023902654051e0736014783a18051e0746014781cf8051e0e5e014780d18051e0b3a014782e68051e079a014782e28051e0b62014782e38051e0e920147838e8051e03d20147810f8051e0f1e014780e68051e0b96014781be8051e0526014781478051e0532014783a78051e0b9e014780eb8051e035a014783d18051e04c2014780c48051e07220147818c8051e0f3605d2808bc0e7c022f078b008bc1e44022f0073008bc036c022f06bf008bc1b0c022f0077008bc1d24022f071d008bc0734022f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a7001ec16a4007b059f001ec0f24007b0383001ec1e74007b00cd001ec0df4007b037f001ec02b4007b00ab001ec0734007b05ad001ec1684007b071f001ec1ee4007b083f001ec0a14007b003d00b9c16bc02e7039103e84056e0736015b83a18056e0706015b82ce8056e0b8a015b82d88056e0b8e015b81018056e03d2015b80e58056e0b96) (ReplayFast.packedGroup 0 0x7b))))
def a8 : List (Nat × Nat) := [(22,0x27811c06002f01580a004e01800b804001a00b8044012005), (30,0xbf05c02c010007a03c019e0bc05d82e01580a804c825811008003b01840bc05002400f806002c014008003a018), (59,0x5801800b8054027813809904b024011006102f01400900410140080038018), (79,0x1c00b8054025811006002000a0038018), (117,0x1c00b8056025811006002000b0038018), (139,0xdb840015009e04c825812008e04402100ec06102f014009c04801f00f007003001700b00500240100070030014), (163,0x36e0c0054026412c08e04402100ec06102f014009c04802000f805c02c0140080038018), (173,0x6dc2c00c0054027813809904b024011c08804201840bc050027012008002e01600a0040018), (188,0x67832414c096047022010e006)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9900e8c02840da901af8265806be09b201af835a806be074201af83c2806be0f1201af81cb806be074601af81ce806be0d6601af8357806be069601af81a7806be067a01af826e806be09ae01af8270806be028601af8385806be002e01af80c0806be031601af8402806be023a01af81b9806be07120232800bc005c02e9015b81cd8056e0e86015b81d18056e073e015b83978056e0732015b81ce8056e0d6e015b82e68056e079a015b82e28056e0b62015b82668056e0f1e015b83a48056e0e3a015b80e68056e06fa015b81498056e051e015b814c8056e0f3a015b83a78056e0b9e015b80eb8056a0323003d00c8c0dd4032306b500c8c0e840323078500c8c0e6c0323074300c8c0e0c0323039900c8c0e8c0323039d00c8c1adc0323039f00c8c1acc032306b100c8c1abc0323036300c8c1ab4032306a900c8c01dc0323036d00c8c02d40323003900c8c01040323006d00c8c03440323017d00c8c20140323003700c8c1afc0323079100c8c0dcc0323006100c8c0e1c032306f900c8c1b0c0323019100d7c1e24035f074500d7c09ac035f01af00e8c058403a3009d00e8c033c03a301d100edc0dfc03b7024100edc1e7c0b81009d81be8027203a3070500e8c1b0c03a3038300e8c033c03a3037f00e8c029c03a300a900e8c02ac03a3079f00e8c1b5403a305fd00e8c02cc03a3012f03d3402760e0a009d836180276013a01d1836d80746013201d18098804aa035f074300d7c0e0c035f079d00d7c0334035f079b00d7c0df4035f037f00d7c02b4035f01cd00d7c1e7c035f071700d7c1c7c035f05c100d7c17ac035f060100d7c1824035f02ef00d7c08bc035f025100d7c0cc4035f02b500d7c0adc0e9d019181c1806460b8a01918101806460396019181be806460532019183ce80646019e019182e780646034a019181bf806460f3e05d0803bc0e6c00ef0743003bc0e8c00ef039f003bc1cbc00ef0399003bc0e7400ef06b7003bc01dc0323019100d7c1e24035f074500d7c09ac035f003500d7c133c035f04cb00d7c0904035f04d700d7c06bc03a301a900e8c06b403a3019d00e8c137c03a304dd00e8c138403a3077500e8c0a6403a302f70186406be09b601af81dc806be06ea01af81cc806be074601af81ce806be0d6e01af81cf806be035e01d181be80746052601d18147807460f3a01d183a78074601aa01d1806b80746006e01d1835f80746070e01d1807c807460d8601d1826f80746062a084a80d7c0dd4035f039b00d7c1d0c035f038300d7c0e64035f03a300d7c0e74035f06b700d7c0e7c035f01cd00d7c1cec035f01af00e8c1afc03a3004500e8c035c03a3003700e8c033403a3038700e8c03e403a3037f00e8c1e7c09bd01af81ba806be070601af81d1806be073e01af81ce806be022601af81bf806be019a01af806a806be031201af8402806be006e01af8030806be070e00808089c0dd4022703a30089c0e7c0227011300d7c0604035f003700d7c0e1c035f00f900d7c1e7c09bd011381d18044e073e01138089806be09be01af83dc806be107e01af8270806be072201af83e8805d20323039b00c8c1d0c032303a300c8c0e7c0323072f00c8c0e640323039d00c8c1adc032305cd00c8c0f34032305c500c8c16c4032305c700c8c13340323078f00c8c1d240323071d00c8c07340323037d00c8c0a4c0323028f00c8c0a640323074f00c8c173c032301d700c8c056c0323079d00c8c1e8c0323019900c8c172c032305d300c8c0b940323031900c8c0ad40665015b806a8056e01ae015b84028056e0d7e015b81b98056e0e12015b81308056e062a05d0803bc0dd400ef039f003bc1e2c00ef0791003bc045c00ef006f003bc01cc00ef00db003bc06cc00ef01ab003bc00dc00ef06bf003bc01dc02b7038700adc1b0c02b7074900adc1c7402b701cd00adc1cf402b7037d00adc1c8c02b7020b00adc1f3402b7076100adc0dfc02b7079f00adc170402b705eb00adc17f402b705db00adc0a2402b702e5017a400f60d6a003d81d0800f60f0a003d81cd800f60e86003d81c1800f60732003d81d1800f6073a003d835b800f6073e003d8359800f60d62003d8357800f606c6003d8356800f60d52003d801e8056e072e015b80b98056e06da015b805a8056e0082015b80368056e01a2015b80908056e02fa015b835f8056e0f22015b83ce8056e019a015b83828056e02b6019181be806460db60191805380646015a01918055806460f12019183a280646039a019180e5806460daa0191839b8064604ce0191805080646013201918385806460286019180c8806be031e01af82e0806be069e01af819e806be0b7601af82e1806be002e011c80c8c0e5c032305ad00c8c0d3c0323033d00c8c169c032305af00c8c005c0239018f81cb8063e043e018f81158063e045a018f81198063e070e018f81788063e037e018f83cc8178202e7039b00b9c1d0c02e703a300b9c0e7c02e7011700b9c051c02e7078900b9c1d1402e7003500b9c132402e704bf00b9c136c02e704cb00b9c134c02e7021f00b9c08e402e7023300b9c0e2402e702ed00b9c0b9402e702ef00b9c0bac02e7075d00b9c135c02e704e100b9c1cb402e7017500b9c08ac02e7018b00b9c0e1c023d011783c58045e0f220117806d8045e00ee011783ce8045e0e3a011781be80732007b039b001ec1d0c007b0383001ec0e64007b03a3001ec0e74007b06b7001ec0e7c007b0117001ec0db4007b00b5001ec0104007b006d001ec0344007b0121001ec05f4007b06bf001ec1e44007b06c3001ec056c007b0789001ec1d14007b026b001ec00f402e7059b00b9c091c02e705bb00b9c05cc031f00cf00c7c0334031f037d00c7c0274031f019d00c7c16fc031f05c300c7c0bdc0619017381bf805ce015a01738055805ce0b82017383db816d2007b0745001ec1d0c007b0241001ec08e4007b059f001ec168c007b05a7001ec00f402e701ad00b9c067402e705ab00b9c16bc02e7029900b9c0bdc0619) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4dd00e8c035403a300d700e8c062403a3080500e8c1afc03a3006100e8c1c2403a3079b00e8c137c03a3033d0270406be06c601af835a806be074201af83c2806be073601af83a1806be006a01af8265806be0f1201af81cb806be073201af81d1806be073a01af835b806be073e01af8359806be0d6201af8357806be039601af8133806be03a201af835f806be035e01db806a8076e031201db84028076e06e601db80308076e046601db83cd8076e05de04e080d7c0e5c035f038300d7c1e74035f01af006640746099601d1802280746030601d184028074606e601d1803080746046601d183cd8074605de04e080d7c0244035f04d900d7c1aa4035f01af00e8c137c03a3070900e8c029403a3) (ReplayFast.packedGroup 2 0x22f0397008bc1ad4022f03a1008bc1e14022f039b008bc1d0c022f0399008bc0e8c022f039d008bc1adc022f039f008bc1acc022f06b1008bc1abc022f0363008bc045c02b7015b00d7c00d4035f04cf00d7c134c035f01af00e8c0df403a3029900e8c1e7403a3))))
def a9 : List (Nat × Nat) := [(11,0x2fc0fe04001fc0ec07203881900bc05602a00f8076005), (30,0xa804f026412c09004701d80c205e02b014009c04801f00f007003001700b005002000d0060012005), (59,0xdb840015009e04c825812008804201d80c205e028013809003e01e00e006002e01680a004802000e006002800c), (78,0x8103e01d40c806102c8158090018), (137,0x36e10007a03701b00bc05c02a013808003b01d40e205e01f00f006002d014009003800c), (139,0x2020a804f026412c09004701d80c205e02b014009c04801f00f007003001700b405002000e0060012005), (185,0x36e0a804f026412c090047022010808003b01840bc050027012007c03c01c00c005c02c0140080038018), (199,0x2e010105f02f01760b005782b41500a404701a00a004c01800b8058028), (200,0x100054027813209604802380ec06102f01580a004e02400f807803801800b805002000d0060012005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78b00edc1e2403b7074500edc09ac03b7003500edc07d403b702430271406460d6a019181d0806460f0a019181cd806460e82019181c1806460746019181cf806460e5e019181cc80646073a0191835b806460d66019183588064606c601918356806460d4a019180ad8064606fa019183ce8064601ae0191806d806460d7e019183c8806460d86019180d1806460e920191838e806460e7a01918391806460e52019183e48064607ae01918312806460c3a0191830f806460c16019180bc80646052601918147806460532019183c7806460f0e019183a7806460c4e019181128064603aa019183848064604c20191818a818a202b701cd00adc072c02b7071d0101400f60706003d835a800f60742003d83c2800f60732003d81d1800f6073a003d835b800f6073e003d8359800f60d62003d8357800f606c6003d8356800f60d52003d801e8056e086e015b80ad80646072e019180c88076e0f2201db82188076e035e01db80e88076e0d7e01db80c58076e016a01db801c8076e01a201db80be8076e100a01db80668076e00c201db80568076e0f3601db82218076e067a044480e8c0dd403a3039700e8c011403a3018300e8c201403a3003700e8c018403a3079b00e8c111403a3034500e8c0cf403a3043b00e8c03e40885018b81cb8062e0d6a018b81d08062e0f0a018b81d18062e073e018b81ce8062e0d66018b83578062e031601d1806a80746031201d184028074600c201d183cd80746088a01d181a080746067a01d18220807460e12044280c5c1b0c031703ed00c5c0dd4031706b500c5c0e840317078500c5c0e8c0317039f00c5c1d140317039700c5c10bc0317078f00c5c10f4031703ab00c5c107c0317038300c5c0e740317039b00c5c1acc031706af00c5c1ab4031706a900c5c1e74031700cd00c5c1b6c0317037f00c5c02940317044300c5c0d2c0317034f00c5c0cf40317044100c5c10ec0317044500c5c050c0317070b00c5c005c0317018100c5c062c03a3080500e8c00dc03a3011d00e8c0dcc03a3038700e8c03ec03a3038900e8c0c8c03a3043500e8c08cc03a3022f00e8c097c03a3026700e8c084c03a301e300e8c06e40f0d01af81d1806be073e01af8218806be0e8a01af81cd806be0fea01af8217806be0f1e01af81d5806be083e01af821f806be085a01af811c806be043e01af8136806be046601af811a806be040a01af8175806be05da01af8109806be0eba01af83c3806be0e5a01af80db808b20323039700c8c10f40323038300c8c1ad4032303a100c8c1e140323039900c8c0e8c0323039d00c8c1adc0323039f00c8c1acc032306b100c8c1abc032306ad00c8c1aa40323006d00c8c01bc0323007300c8c036c0323018700c8c02d4032306bf00c8c1e74032300cd00c8c0fb4032306c300c8c0dfc032300a500c8c1d240323044300c8c0644035f042d00d7c2014035f003700d7c0184035f038700d7c1e6c035f032300d7c0c6c088901918221806460746019181cf806460e9201918217806460f1e019181d580646083e0191821f8064607360191839780646043e019180c8806be088a01af83cd806be02ea01af81c8806be071201af8130806be045e01af80ea806be0426078680c8c0e8c0323039f00c8c087c0323078f00c8c0e6c032302ef00c8c0c440323022f00c8c0c8c0323021500c8c0b7c032302d903ae4056e085e015b83c78056e0706015b81d18056e073e015b81cd8056e02b6019181b680646016a019181028064600da019183c8806460fea01918218806460e8a026880adc10bc02b7078f00adc0e6402b703a300adc0e7402b706b700adc0e7c02b7039b00adc0fb402b7074900adc056c0323078b00c8c1cfc0323026b00c8c06540323023900c8c09040323043b00c8c0644035f01a900d7c06b4035f019d00d7c110c035f044100d7c1114035f02ef00d7c0c44035f02f7019b406460706019180c8806be0d7e01af8022806be01ae01af80c1806be100a01af801b806be019a01af8030806be070e01af807c806be06fe01af83cd806be088601af8222806be0622032480c8c1b0c0323019100d7c0354035f018900d7c2014035f003700d7c0184035f00f900d7c1e6c035f044300d7c20e4035f03110222406460d860191821e806460706019183ce80646019a019181bf80646014a0191822180646107e019183cf806460722019181c380646032201af80c0800da02b7039f00adc0fb402b7074900adc0e0c02b7039d00adc080402b7043100adc1e4402b7006f00adc01cc02b700db00adc061c02b706bf00adc1b0c02b7015b00d7c0dd4035f080500d7c00dc035f006100d7c0e1c035f019100d7c0684035f01ab00d7c1114035f044300d7c0c4410950191836180646087a019181c1806460f3a01918066806460f36019181bf80646014a01918222806460f72044280adc1b0c02b7042d00adc056c032301b300c8c0684032301ab00c8c10ec0323044500c8c110c032302db00c8c0c441095015b83618056e07da015b83a48056e087a015b81c18056e0f3a015b80668056e06fe015b80528056e0886015b80ad80646107e019183988064604be01e48052c1b6c014b037d0052c1c24014b00a500c8c0264032300a1036a4056e0886015b841f8045e07220848801ec0e0c007b06b5001ec0e84007b0785001ec0e64007b03a3001ec0e74007b06b7001ec0e7c007b039b001ec1acc007b06b1001ec1abc007b0363001ec1aa4007b0743001ec00f4022f0375008bc0644022f0397008bc045c02b7036d00adc02d402b7003900adc010402b700d100adc048402b7017d00adc201402b7003700adc1afc02b7079d00adc033402b7037300adc018402b7002f00adc0e1c02b706f900adc1c1402b7037d00adc1b6c02b700a700adc02b402b700ab00adc1e6c02b701cb00adc1b5402b7020300adc099c02b700a100adc041402b7078900adc026402b7010100adc050c02b7038b00adc047402b7038900adc08cc02b705c100adc0cf40b85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x71d00f4c1cf403d3072900f4c18b403d3029903194076e0d6a01db81d08076e0f0a01db81cd8076e0e8201db81c18076e073201db81d18076e073a01db835b8076e073e01db83598076e0d6201db83578076e06c601db83548076e03b601e9805a807a6008201e98036807a601a201e98090807a60d7e01e983c8807a60f3a01e98066807a60d8601e98382807a606fa01e9836d807a606fe01e98053807a6015a01e980e6807a602b601e9836a807a60e6601e983c4807a604d601e98050807a603ea01e98124807a6048601e9804c807a60c2601e9830c807a6028601e98190807a6070e079880edc1ad403b703a100edc1e1403b7039b00edc1d0403b703a300edc0e7c03b7036300edc064403b7) (ReplayFast.packedGroup 2 0x1e981be807a60e8201e981c1807a6073e01e98397807a60f2201e980d9807a6034201e980d5807a6036201e98039807a601b601e980c3807a60d7e01e98067807a60d8601e981bf807a603d201fd8421807f60e9201fd838e807f60e7a01fd8394807f60fae07ec80f4c1d0403d3072f00f4c1d2c03d307b900f4c20fc03d3039100f4c211c03d3))))
def a10 : List (Nat × Nat) := [(30,0x2a013c09604802380ec06102f01580a004e02400f807803801800b805002000d0060012005), (82,0xfa07503901840ba05902b0120030012), (139,0x17e08003f41f60f406e02ec1700b704c02200f8076030817809004101f00b0050018), (173,0x3801b00c005c02781320960480220040018), (197,0x4041820a804c02380ec07503081780ac05002400f807803001700b405002000e0060012005), (200,0xc00548278132096048023810006102f014009c04801f00f007003001700b005002000e0060012005), (215,0x6dc1c00cf0540278130090047021008002e01600a0040018), (232,0x13508083041760a804c01d80bc03e01e00ec06002d014009003000c), (237,0x2000a904f026412c09004702000c205e02b014009c04801f00f007003001700b005002000d0060012005), (244,0x37610006c82dc15209904402040ec06102f014009004101f00f007003201800b00500240100070030014)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19981f2806660d0201998347806660f82019980bc806660d3e019983c380666035a019980cc8082e044a020b80ff81eb2040701db0101c144c040701990101c1d2c040707b9028a4069607b601a5827a806960c6a01a58320806960c8a01a5814980696051e01a583a780696062a01a5814f820fa016703750059c02d4016700390059c0104016700d10059c2014016700370059c1afc016707cd0059c00bc016703870059c1be4016707050059c029c016700a90059c02ac016706d50059c02cc034b010500d2c04bc034b07a700804064e0736019383a08064e0732019381d18064e073a0193835b8064e073e019383c58064e0f12019383a28064e04d60193801a8064e03ea019381248064e0406019380c980696034a020b80d48082e0c96020b83358082e0cde020b814c8082e05a6020b817b80c22040702030105c13dc041704fd0105c1414041701ad0105c140c041707750105c0a64041702d301834080e06ea020381c18080e016a0203801c8080e0082020380688080e006e0203835f8080e070e0203837c8080e0d86020383828080e013a020380678080e06fe020380538080e0152020380558080e06420203836a8080e0cda020380598080e025e07a68100c0dd4040306b50100c0e84040307850100c0e6c040307410100c0e0c040303990100c0e8c0403039d0100c1adc0403039f0100c1acc040306b10100c1abc040303630100c1aac040306a90100c08040407078b0101c1e24040707450101c09ac040700350101c07d4040702490101c080c041700b50105c00e4041700410105c0344041701210105c05f4041708050105c00dc041706bf0105c1e74041700cd0105c01840417002f0105c0e1c041706f90105c1b0c041707050105c0df4041706db0105c0dfc041700a70105c02b4041700ab0105c1e6c041701cd0105c0c84041706d50105c0f7c041706790105c1c7c0417066d0105c1654041706710105c19340417065d0105c195c041700a10105c0394041702850105c0264041706f10105c050c041706f30105c0474041703890105c081c041703170105c1d74041702cd0105c09bc04e90207819b8081e06660207817f8081e056a074e8101c0dd4040703830101c1ad4040703a10101c1e14040703990101c0e8c0407039d0101c1adc040706b30101c1ac4040706af0101c1aa4040704f70101c13fc040704fd0101c080c040f00f90103c00dc040f00450103c0354040f06bf0103c1e74040f00a500664080e06ea020381c18080e0d6a020381d08080e0f0a020381cc8080e0746020381ce8080e0d6e020381cf8080e0d66020383588080e0d5e020382828080e04060207835f8081e008a0207806b8081e0306020784028081e006e020780668081e00c2020781c38081e06fe020783cd8081e064a020781888141a040705050101c0dd4040706b50101c0e84040707850101c0e8c0407039f0101c0e74040706b30101c1abc040706c30101c080c040f00d50103c0624040f08050103c00dc040f00610103c0e1c040f079b0103c212c040f031102834080e0d86020382828080e09fe020381ba8080e0d6a020381d08080e0f0a020381cd8080e0e82020381c18080e0746020381cf8080e073a020383598080e0d5e020383ce8080e019a020381be8080e0db6020381bf8080e007e020381908080e0f72020383858080e070e020382838080e006e020380c08005a040303750100c0e6c040307410100c0e0c040303990100c0e8c0403039d0100c1adc0403039f0100c056c0403037d0100c1e74040300d10100c0354040300d70100c036c040301890100c02d4040308050100c00dc040306bf0100c1e44040303730100c0184040303870100c1b0c0403079b0100c073c040307090100c03e4040301e90100c07fc040306350100c0a640c8501ff81cd807fe0f1e01ff8106807fe047e023480f4c19f403d30299034d4076e0a1201db814c81442039f03a300e7c0e7c039f039b00e7c073c03b701db00f4c191403d3068f00f4c1a8403d3078f00f4c083403d302ef01174076e109601db83cf8076e0ee601db818a8076e062201db81538076e0d0601db81f38076e051e074e80e7c1454039f051300e7c0c441095006d835a801b60742006d83c2801b60736006d81b3801b6000a006d8001801b60002006d801e801b60e82006d81d1801b6073e006d80ed801b600da01cf83c58073e0f1201cf83a28073e04d601cf80fa8073e049201cf81218073e0c1a01cf83098073e035201cf80d68073e0c3201cf830b8073e0eea01cf814c8073e05a603068036c1ad400db03a10036c1e1400db039b0036c1d0400db03830036c000400db00030036c001400db03670036c0e8c00db039f0036c1cbc00db06b10036c1abc00db03630036c056c00db037d0036c07a400db036d0036c02d400db02030036c01b4039f00d100e7c073c03ff079100ffc033c03ff073300ffc1cdc03ff073b00ffc0dfc03ff00ad00ffc07f403ff07c900ffc189403ff061d00ffc182c03ff062900ffc086c03ff028f00ffc0a6403ff078f00ffc1ee403ff02c900ffc1df404a901fd80f0807f603fe01fd814c818d203d3037d00f4c1ad403d303a100f4c1e1403d3039b00f4c1d0403d3038300f4c000403d3000300f4c001403d303a300f4c0e7c03d3072f00f4c0e6403d3039d00f4c1adc03d306b300f4c1ac403d3036300f4c07a403fb01a300fec1d2403fb071d00fec07f40403073d0100c1b0c040306bf0100c035c040301550100c033c040300b10100c1fac040301ff0100c1f24040306270100c086c0403038500a4407fe073601ff83a0807fe03c201ff831a807fe0c8601ff8027807fe035a063c80fec000c03fb000500fec1ad403fb03a100fec1e1403fb03a300fec0e7c03fb039b00fec0d8c03fb06ad00fec1a9403fb072300fec1ca403fb07c900fec0f5c03fb061d00fec187c03fb060b00fec05e403fb029900fec1e3c03fb078700fec189c03fb022500fec06b403fb023500fec08fc0c45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x14983548052606c601498357805260d6201498359805260d6a014981d0805260f0a01498002805260002014980c98052606ea014981cd805260e8201498001805260746014981cf805260e5e014981cc80526073a0149835b805260166014980cc805260d860149839a805260e72014983b7805260ea2014983f5805260d7e014980228052601ae014980aa80526100a0149801b805260f9a014981b980526070e014981bf80526034a014983c780526041a0149812a80526043601498117805260eae014981c2805260ec6014980a48073e0efa01cf817781a32034b03db00d2c18d4034b064500d2c0a3c034b032500d2c0c540e9d019981be8066606ea019981c180666000a0199835a806660742019983c2806660746019981cf80666073a019981cd806660d660199835780666034a019983c780666041a019980cc8073e06fe01cf80678073e01aa01cf80c48073e100a01cf801b8073e06e601cf80308073e070e01cf81178073e039e020381c481eca033306b500ccc0e840333078500ccc0e6c0333074100ccc0e8c0333039f00ccc0014033301a500ccc1e3c0333072f00ccc08340333025500ccc1dc40333039d00ccc080c0333074900ccc1c740333073d00ccc1c8c0333072b00ccc06640417083f0105c0974041703130105c08bc0417076703ae406660d6a019981d0806660f0a019981cd80666041a019983a080666000201998002806660746019981cf8066606c601998356806660d4a) (ReplayFast.packedGroup 0 0x52606fa))))
def a11 : List (Nat × Nat) := [(54,0x20009e04c825811c07603081780ac05002700f807803801800b805802000d0044012005), (89,0x1f00c205e02c01580a003c01d80e0064030016809004001d00d005002400c), (164,0x2000d9054826412c08e04081f00ec06102f01580a004e02000f807803801800b805a02000d0044012005), (201,0x1b7080030415209904b022010206102f01580a004801e00e006002e016809004001a00c005002400c), (237,0x6c830013809903c012008001c), (244,0x78036418009903c01c0090040), (254,0x36e0d906002b41520990470220102061024010005c028), (255,0x6dc1e20af05502a411c02e), (256,0x2000a904f026412c09004702000ec06102f01580a004e02400f807803801800b805a02000d0060012005), (259,0x4001fe0fa07903b81a80cf05f02dc12407e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d8001801b60002006d801e801b60e82006d81c1801b60732006d81d1801b6073a006d835b801b6073e006d8359801b60d62006d8357801b606c6006d80368028e072e00a38051802ce02b600b381be802ce0f3a00b38068802ce01aa00b3806b802ce01b600b380c4802ce016a00b3835f802ce0f2200b380c8802ce100a00b381b9802ce00c200b383cd802ce025e00b3831a802ce016601a5814c806960e1206428097c0e6c025f07410097c0e8c025f039f0097c1cbc025f078f0097c0834025f02550097c08bc025f07710097c1d5c025f03030097c1d9c025f032d03be402ce073600b381d1802ce073e00b38397802ce07b600b3827a802ce0c6a00b38320802ce0c8a00b38323802ce0e9200b38149802ce051e00b38132802ce062200b383a7802ce03ae02608051c0e5c014706b50051c0e84014707850051c0e6c014707410051c0e64014703a30051c0e74014706b70051c1acc014706b10051c1abc014703630051c1aa4014700350051c028c0167012f0059c02c4016700b300d2c035c034b06bf00d2c1c24034b019900d2c0784034b020d00d2c08f4034b04e700d2c13c4034b02d3010c4066609c60199827b806660a0601998394806660486019981698085a025f03630097c1ad4025f03a10097c1e14025f039b0097c1d04025f00350097c1e24025f03970097c0e64025f03a30097c0e74025f06b70097c0e7c025f06b30097c1ac4025f06ad0097c04bc0333080d00ccc0d2c0333034f00ccc0cf40333014900ccc0df40333079d00ccc035c0333018900ccc1afc0333070500ccc064c033301e100ccc13c4033304ed00ccc13cc0333070d00ccc1c2c002d019383828064e0a060193827e8064e0a0e019383868064e0e16001680a4c1d040293003500a4c1d14029301cd00a4c072c0293071700a4c1cdc0293026700a4c08740293021700a4c1c940293021100a4c083c0293020d00a4c1e1c029304e300a4c1404029304f700a4c0884029302cd00a4c08ac029302d903ae404be0d6a012f81d0804be0f0a012f81d1804be073e012f83a2804be072e012f81cd804be0e82012f81c1804be0732012f81ce804be0d6e012f8359804be0d62012f8357804be06c6012f8356804be0d52012f805a804be0082012f8068804be0242012f80be804be0d7e012f83ce804be019a012f8382804be0db6012f81be804be014e012f8055804be039a012f80e5804be0daa012f838b804be0e6e012f8133804be0142012f810e804be042e012f804c804be0e4a012f8107804be041a012f81c2804be0e16012f83c3804be025e014981108052604560149811680526070e0149817980526037e0149808d8194a025f03970097c1864025f034f0097c0cf4025f06130097c005c0c3500a381b18028e0d6a00a381d08028e0f0a00a381cd8028e0e8200a3801a8028e0f1200a381cb8028e073200a381d18028e073a00a3835b8028e073e00a383598028e0d6200a383578028e0d5200a381ba8028e0146012f8058804be0166012f806a804be0312012f8402804be006e012f81b9804be00c2012f807c804be01ce012f83cd804be09fa012f81a28141a016707410059c00d4016703970059c0e0c0167079d0059c03340167037d0059c0734016701cb0059c1cdc016702670059c0874016702170059c0834016703850059c13dc016704ff0059c0b4c016700a50059c140c016706bf0059c0554029900b181c1802c6016a00b18056802c601a200cc8051c0d8c014706b50051c0e84014707850051c0e6c014707410051c00d4014707890051c0e5c014703990051c0e8c0147039d0051c1adc0147039f0051c1acc014706b10051c1abc014706a90051c028c0163037d0058c1e74016300b30058c0354016301890058c2014016303730058c0184016300e70058c1e6c016305050058c0cf40a0d00a381b18028e0d6a00a381d08028e0f0a00a381cd8028e0e8200a3801a8028e072e00a381cc8028e074600a381ce8028e0d6e00a383598028e0d6200a383578028e0d5a00a380e68028e039600a3838b8028e0e6e00a3839d8028e04ce00a3810e8028e042e00a383928028e042200a381078028e041a00a381c28028e0f0e00a38051802c60d7e00b18020802c602aa00b1805a802c609ee00b18169802c6029a05028051c0dd4014706b50051c0e84014707850051c0e8c0147039f0051c1d14014703970051c0e0c014703990051c0e74014706b70051c1acc014706b10051c1abc014706a90051c1c14014700a30058c1404016304f70058c1414016302d10058c0b4c016302cd0058c0cf4016304fd0058c140c0163075d0058c141c0163070d0058c1c2c016303130058c005c016301810058c0624016300370058c0334016303870058c0dfc064500a383828028e070a00a381ba8028e0e8a00a381cb8028e070600a3805a8028e016600a3801c8028e01a200a380908028e02fa00a3836d8028e100a00a3801b8028e019a00a381b98028e00c200a380178028e070e00a3837c8028e06fe00a380538028e015600a383cd8028e0daa00a380828028e020200a381c58028e023a00a381c48028e014600b1819e802c6064600b18339802c60c9e00b18189802c6059a075c8051c1974014706710051c1934014706570051c19e4014702cd0051c09ec0147075d0051c0c5c05a9006d835a801b60742006d83c2801b60736006d81b3801b6000a006d8001801b60002006d801e801b60e82006d81c1801b60732006d81d1801b6073a006d835b801b60d66006d8358801b60d5e006d81b1801b60d52006d80368028e06ea00a381008028e032600a380ad8028e06fa00a380588028e029200a383c88028e036600a380d88028e00de00a380398028e01b600a384028028e006e00a3835f8028e0f9a00a380178028e070e00a3837c8028e0d8600a383828028e0dba00a380958028e025e00a3809a8028e0daa00a3805180402016303750058c0e0c016300b100ccc033c033300d500ccc035c0333003700ccc05840d7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa50066404be0e82012f8235804be0166012f80d6804be033a012f8234804be08da012f83ba804be05a6012f817b80c3a0167046b0059c111c016703830059c02cc025f00cd0097c0354025f00d70097c0624025f08050097c00dc025f06bf0097c0184025f03870097c1b0c025f079b0097c0c9c025f03110236402ce08d600b38223802ce06fe00b38051802ce0d8600b383ba802ce0d7e00b38234802ce008a00b380aa802ce030600b38402802ce006e00b38030802ce070e00b383ee802ce064a00b38188811b20147046b0051c111c014703210051c20fc014707b90051c0e1c014703910051c11b4014700370051c06040f35006d835a801b60742006d83c2801b60736006d81b3801b6000a) (ReplayFast.packedGroup 2 0xc8c0e8c0323039f00c8c1d140323078900c8c1e2c0323039b00c8c1d040323038300c8c0e640323039d00c8c1adc0323026b00c8c067c032301f500c8c09240323044700c8c116c0323046500c8c118c0323012f00c8c06a4032300f900c8c00dc0323004500c8c0354032306bf00c8c1e740323))))
def a12 : List (Nat × Nat) := [(54,0x4f026412c08e03b01840bc056028013807c03c01c00c005c02000d0044012005), (81,0x4001e80dc05e02ec15c0ac04c02000f807602f00f8078030017009003000c), (88,0x2000fa06102f014007802000e806802800c), (89,0x8002f01760ae056026010007c03b01840bc05001f00f007603801900c005c024010006002800c), (151,0x4001920bc05d82dc15c0ac05482600f807603881840bc05001f00f007603801900c005c024010006002800c), (164,0x10107e83601820bb05b82a4132096044021009002e01600a0038018), (200,0x6dc2000c1054826011c07603081780ac05002400f807803801800b804802000c005002400c), (201,0xbf03f81f00f0057027010007603a81780ac03e01d80b8038005), (204,0x6082e015c0a904e02200f004801700b005001c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11780f08045e0732011780248045e00a2011780268045e0002011780018045e000a011781ce8045e0d6e011783598045e0d62011783578045e06c60117808b80686034a01a180d0806c605ee01b180d8806de0d8601b7839c806de0d7e01b7810e806de00e601b7811f806de0f2201b7823b806de035a047c80d0c0004034306b500d0c0e840343078500d0c0e8c034306b300d0c1abc034301b700d0c1e44034301b300d0c0684039f006f00e7c1274039f080500e7c0dcc03fd01b78000806de0d6a01b781d0806de0f0a01b781d1806de073e01b781d8806de090201b781d3806de033a01b78112806de03fe047680d8c0e840363078500d8c0e8c0363039f00d8c1d2c0363039b00d8c0e640363004900d8c01340363031100d8c1ee40363084b00d8c0dfc0363038700d8c09fc0363003700d8c01bc0363007f00d8c1e440363007902384069608fe01a580d080696036201a582508069605ee049e808bc1ad4022f03a1008bc1e14022f039b008bc0834022f01e1008bc1d04022f0399008bc0e8c022f039d008bc1adc022f06b3008bc1ac4022f06af008bc0d8c022f011700d2c0694036f06c300dbc1ce4036f077500dbc1afc036f021b00dbc01cc036f015500dbc0e14036f079100dbc053408f901a581cf806960e9601a581c180696034a01b780c0806de031201b7801b806de019a01b781c3806de06fe032080d2c0e7c034b012700d2c0e0c034b01a500dbc01bc036f00d500dbc1e44036f00cd00dbc1204036f037f00dbc1e6c036f0391041f40696073e01a58093806960e9601a581c180696073a01a5840280696006e01a5803080696070e01a583cd80696064201a582408069606fe01a583c88069601b600cc8093c1d2c024f03830093c0c44024f07b90093c212c024f037f0093c0e1c024f00cd0093c0354006d0117835a8045e0742011783c28045e0f1e011781d18045e073e011781ce8045e0d66011783578045e06c6011783568045e0d4a011781da8045e08fe011782148045e090e011782478045e0f22011780bc8045e00de011780c38045e0f0e011784028045e044a011780308045e045e011783cd8045e05de04a08059c1ad4016703a10059c1e140167039b0059c1d04016703830059c0e64016703a30059c0e74016706b70059c0e7c016706b30059c1ac4016706af0059c0d8c0167045b0059c1194016704590059c1e440167006f0059c01cc016700db0059c049c016701870059c1afc016706c30059c02cc022f0397008bc1e74022f00cd008bc1b6c022f037f008bc045c034b044700d2c013c034b046300d2c0694036f046d00dbc005c036f06f700dbc1be4023501a5823180696072e01a583618069608d601a583a580696067201a581888069608d201a5819180696028601a581c38046a022f0397008bc11ac022f074b008bc0dd4022f0805008bc00dc022f0061008bc0e1c022f079b008bc0c8c022f031b0236402ce08d600b3822d802ce0e8200b381c1802ce0166011782238045e009e011782318045e0366011780668045e06fe0117808b820fa0167046b0059c1d2c016703750059c00dc016700b300d2c0e1c034b01a100d2c0c9c034b03110236406460d6a019181d0806460f0a019181cd80646007a019183a0806460706019181d180646073e01918397806460d6601918358806460d5e019181b1806460d5a01918354806460f12019183a280646032201a581cb80696037e01a5821180696075e01a5822d8069608ce01a580d2806de072601b78058806de07e201b780db8073e088e01cf83948073e048601cf80278073e043a01cf810b8073e042201cf81078073e059a01cf81698073e0f0e01cf83ae8073e06c201cf80ea8073e044201cf818b80982036f046500dbc0e5c036f06b500dbc0e84036f078500dbc0e64036f03a300dbc0e74036f06b700dbc0e7c036f06b300dbc1ac4036f06af00dbc0dd4036f01b700e7c1afc039f070f00e7c1c44039f070900e7c11a4039f034100e7c0d54039f046d00e7c118c039f001700e7c03e4039f0181001b406de06ea01b781cb806de008a01b780c1806de006e01b78236806de01f201b781a28118a034b036300d2c1ad4034b03a100d2c1e14034b039b00d2c0e8c034b039f00d2c00f4034b078900d2c06fc034b046700d2c116c034b03af00d2c108c034b074500d2c1e2c034b074100d2c0e0c034b06ad00d2c11ac034b01a500dbc111c036f072900dbc090c036f021d00dbc085c036f026d00dbc0844036f020f00dbc0b34036f020500dbc1e1c036f075d00dbc06dc039f022100e7c0b64045101bf83a0806fe0e5e01bf8106806fe01ce01bf811e806fe04aa01bf8393806fe044e01bf83b8806d2034b06a900d2c1abc034b06b100d2c1acc034b06b500d2c0e84034b078500d2c0644034b039700d2c0e0c034b039900d2c0e8c034b039d00d2c1adc034b039f00d2c116c034b046500d2c117c034b046b00d2c0d2c034b034f00d2c0cf4034b046900d2c118c034b046d00d2c060c034b06bf00d2c1c34034b070b00d2c0694037f001700dfc0dfc037f018900664060e008a018380c1806fe100a01bf803081e6a034b046b00d2c0cf4034b046d00d2c0d3c034b046300d2c0d2c034b046900d2c1194034b046700d2c0ebc034b042300d2c0dd4034b039700d2c1ad4034b03a100d2c1e14034b03a300d2c0e7c034b074500d2c1e24034b039b00d2c1d04034b072f00d2c0e74034b06b300d2c1ac4034b06af00d2c0d8c034b06c300d2c1c2c034b001700d2c05f4034b018100d2c02d4034b003700d2c0fc4034b038700d2c03ec034b032300d2c1174034b025f00d2c0c54034b031300d2c0694037f026700dfc06d4037f021100dfc1d74037f02cd00dfc1cac042d01b583a0806d604aa01b5810c806d6043a01b583b0806d60eca075c80d2c1ad4034b03a100d2c1e14034b039b00d2c0d8c034b06ad00d2c1a94034b01e500d2c078c034b072100d2c06e4034b074f00d2c1e1c034b027100d2c083c0369) (ReplayFast.packedGroup 3 0x72300c3c1cac030f075d00c3c0bac030f047300c3c1244030f079100c3c061c02e901a58000806960d6a01a581d0806960f0a01a581d180696073e01a58359806960d5e01a581b980696044a01a584028069600de01a583c880696076203a680d0c1ad4034303a100d0c1e140343039b00d0c0834034301e100d0c1e3c034303a300d0c0e7c0343036300d0c1ab4034306a500d0c11240343044b00d0c1084034303ad00d0c11340343079100d0c05e40343018700d0c1e1c0343022500d0c07fc0343022f00d0c11440343038900d0c0bbc034301b300d0c05d408ad0117835a8045e0742011783c28045e0736011783a08045e0f1e011781d18045e073e011783978045e06d2011781068045e04aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39b0059c1d04016703830059c0e64016700490059c01440167004d0059c0da4016700010059c000c016700050059c0e8c0167039f0059c1cbc016703630059c02cc022f078f008bc0834022f0255008bc1dc4022f01a1008bc045c030f039700c3c0694030f01ff00c3c08bc030f038900c3c1d9c030f032d00c3c0d74030f030100c3c086c030f) (ReplayFast.packedGroup 0 0x59c1ad4016703a10059c1e140167))))
def a13 : List (Nat × Nat) := [(89,0x1800a904c02380f806102f01580a004e01e00c005c02000b8044012005), (147,0x10007f83f41e80bb05602000f806102f0140078030016809004000c), (193,0x13505d82000fe07602f00f807803b01800b404800c), (200,0x60827813009604802380ec06102f01580a004e02400f807803801800b805002000d0060012005), (208,0xc005782a413009604701d80c205e027012007c03c01c00c005c02c0100060012005), (210,0x6002bc15609804b023809c03e01e00e006002d0100044012005), (218,0x7903a817c0b705902c01520a60510258110028), (223,0x30417c0bb05b82bc152096047022005c028)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11780158045e02020117837e8045e0df6011c808ac1be4022b0387008ac1c14022b0399008ac0e8c022b039d008ac1adc022b06ab008ac1aa4022b06a5008ac002c022b06d5008ac014c022b008b008ac0414022b0371008ac00ac022b0101008ac1bf4022b06fb008ac0e2c0239009f81d18027e073a009f83648027e0072009f84028027e01a2009f81cf8027e0e8a009f81cd8027e0e7e009f83c48027e0f16009f81358027e063e009f83d58027e0ac6009f842e8027e1076009f81888027e06fe009f82b28027e033a003c800ac0e8c002b039d000ac1b24002b0375000ac1e24002b0365000ac0e64002b06b7000ac0e7c002b039b000ac0dbc002b0069000ac0024002b0027000ac00a4002b003b000ac010c002b00d3000ac05fc002b00b5000ac2014002b0037000ac1afc002b0373000ac0184002b002f000ac1be4002b0705000ac0054013f00f9004fc058c013f0709004fc0584013f003d004fc027c022b00cd008ac039c022b00b30067c033c022b0359008ac0d540be500cf82f68033e06ae05fa8066c012400a1009f81d18027e073a009f81cc8027e072a009f83c08027e0f36009f809d8027e0712009f83788027e023201148024c0124013f0359004fc0d1c0cdd004983328012606820668801ec0e0c019900158361800560df2001581c3800560746001581cf800560e8a001581cd800560e7e001583c4800560f160015804e80056007a0015836c80056002a0049807380126005a004981cb801260f3a00498370801260f3600488016c0e1c005b07450016c09ac005b02690016c0904005b01f90016c135c005b04df0016c0ee4005b04db0016c03ec005b079f0016c0c9c005b04d10016c0c54005b02a503a740056002a002d81cb800b60f3a002d8370800b2002b0383000ac09a4002b0015004fc07e4013f037f004fc132c013f04f7004fc033c013f037d004fc0254007d009d81cd802760e7e009d83c4802760746009d83c5802760732009d804e8027e01ce009f80598027e072e009f806d8027e072a009f80bb8027e0712009f81178027e049e009f80cd8027a01b700db008bc0d44022f034703044036e0bee00db819e817d2016703a30059c0e7c016707450059c0e6c0167073f0059c1e240167078b0059c09a4016700750059c07e409a9009d81cc8027600a2009d81cb8027600e6009d83cd80276026e008180408027606a2009d81a581992010306670040c0d5c0ce9007380398020606a20081819e819a200e706670039c0d1c0cf1005181d180146073e005183a28014607360051839f801460f12005183c58014604d20051803a8014603f204fa8026c0e6c009b073f0026c0e8c009b078b0026c00d4009b01a7027d400f60746003d81cf800f60e8a003d81cd800f60e7e003d83c4800f60f16003d801e8013601ce004d8026801460f3a00518005801460f3600488026c1b0c009b03970026c0274009b02690026c1f34009b01f90026c0dfc009b0321026f4012607360049839f801260f3a004981be8012600460049826f8012609c20049819e80202007b06c3001ec00f40093079d0024c002c0059003d8361800f6072e003d804e800f6002a003d81bf81f32005b03830016c1e74005b00cd0016c1e6c005b037d0016c0dfc005b00150016c008c005b05050016c0cf40a0d0023838e8008e03f201c8800ac09a4002b0321000ac07e40a09000b83828002e0d86000b81be8002e0282000b836d8002e0132000b8098804aa000f00110003c004c000f000f0003c0004000f00030003c0014000f03670003c0d94000f06b50003c0e84000f07850003c0e8c000f039f0003c0e74000f039b0003c0e64000f03630003c1ab4000f03690003c0134000f00510003c0124000f08350003c002c000f036f0003c001c002b0009000ac0054004700230016c00b4007b003d0039c1af400e706c10039c1b1c00e706cd0039c1b2c00e706c90039c016400e700730059c02cc01b70209006dc1e3c08b100b3835a802ce074200b383c2802ce034600b381cd802ce0fea00b381c1802ce074600b381cf802ce0e5e00b381b1802ce0d5a00b38352802ce028e00b380ad802ce016600db83c78036e03c200db81068036e0c5200db81eb8036e0c3a00db830f8036e0b1a00db83128036e02f200db81498036e051e00db83c38036e0e9e00db81128036e03aa00db818a809820167037d0059c18d40167060b0059c0a64016701fd0059c190c0167079d0059c05640295007381c1801ce0746007381cf801ce0736007383c4801ce00de00738039802ce037e00b380d7810da00e7039b0039c1fd400e7042f0039c11ac00e704470039c1ca400e702430039c067c00e702170039c0e5c00e7034b0039c0cf400e703850039c11a400e7046d0039c053400e7018d03cd401be0f12006f81cd801be0fea006f81d1801be073e006f801a801be101a006f8037801ce037e00738264801ce097e0073826d801ce09a60073811c801ce043e0073811a801ce04660073810a801ce05d6007383ae801ce0e5a0073816f808aa00df07f50037c00d400df03830037c132c00df04e30037c066400df07290037c090c00df038f0037c09ac00df02170037c0e5c00df01490037c0e1400df037d03bf400f6005a003d835a800f60742003d83c2800f60736003d81cc800f60092003d8028800f6009a003d81b4800f60002003d8001800f6000a003d81b3800f60746003d81ce800f60d6e003d8359800f60d62003d8357800f60d52003d801e801be00da006f80c8801be0166006f808b801be0f1e006f80f0801be041a006f80d0801be034a006f80ff801be045e006f8037801ce0352007380d5811da00df03830037c061c00df07910037c01bc00e70073006dc036c0363003700d8c1afc0363016300664061e0712018782398061e08ee018781778061e01f2018782408061e006e018780c0805d2022f0383008bc1194022f0459008bc1e44022f01ab008bc01cc022f00db008bc1afc022f079d008bc02940199) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x85027e404760716011c8071c0dc401c706ab0071c1a9401c706f10071c038c0055012d839f804b60046012d8254804b60386012d80f98072a02330745008cc09a40233031f008cc07e40951011783828045e0d860117835a8045e0742011783c28045e0746011781ce8045e0d92011781ba8045e07320117835b8045e073e011783598045e0d62011783578045e0d56011783528045e016a0117801c8045e00aa011780688045e0242011780be8045e100a0117801b8045e00c2011780178045e070e0117837c8045e013e011781cb8045e007a011783ce8045e0152011780538045e01560117808a8045e0dc20117804a8045e00a6011783cd8045e0256011783fb8045e06e2011780968045e026a) (ReplayFast.packedGroup 2 0x98c0d8c026306b50098c0e84026307850098c0e6c0263012d0098c0df4026303a30098c0e7c0263078b0098c1e240263073f0098c0464026303970098c0e640263039d0098c1adc026300530098c1e6c026300e30098c1bf4026306fb0098c0474026307970098c1fec026307f70098c070c0263))))
def a14 : List (Nat × Nat) := [(3,0x17008803c012005), (5,0x3e01dc0ea06402c8158090018), (10,0x6dc18209904401780a004801c00c005c02d014009004402000f806803001600a004401e00c), (17,0x3601820b804e8264110018), (22,0x8003d01ac0c105f02ec1700af05402640f806d02000b405001c), (30,0x58010006102f01700a0020), (36,0x80830415c07e03c01c00c002e), (38,0x6dc1820ae054826412c08e044018009c04801700a0038018), (40,0xdb84001820ae04c818005c01c), (55,0x6dc1820bc04c825811c08804201f00e806102f014009c04802000e005c02c0140080038018), (57,0x4041820ae03f01f00c002e), (64,0x4041820ae03e01e00c002e), (78,0x1b70bf030415409904702200f807a030017809003e01700a0038018), (79,0x6dc23a10007a030415c09903e01840bc05001800b805a028012008003c00c), (89,0xdb84001820a804c818005001c), (102,0x36e0c105702640fc078038018005c01c), (103,0x4041820a803c01c00c0028), (109,0x4041820a803f01f00c0028), (113,0x3901a80cc06401700a004e005), (138,0x6dc2e013604001f00ea06d03501680b205602a014009804801f00e006002e014006002c005), (139,0x30415c09903e01d40c205e028012007c03801800b805a028010007803a01a00c0058012005), (140,0x4001820be05d82e015c09902000b803c01c), (142,0x5c010007103701a00a0030), (150,0x1b00c105b82b81320880170078038018), (152,0x2fc1780b804d81820ae04c81f00f407603901a80c805e02800f807003001700a003c01c00c0058012005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x789006fc004401bf0001006fc000c01bf0005006fc0d9401bf0399006fc1adc01bf039f006fc0e6c01bf06b3006fc1ac401bf06af006fc0d8c01bf06ad006fc1aac01bf06a7006fc1a9401bf0039006fc010401bf017d006fc201401bf0037006fc1afc01bf005b006fc018401bf002f006fc1be401bf0705006fc04a401bf0397006fc04d401bf0131006fc036c01bf0395006fc1e6c01bf0177006fc04ec01bf0137006fc1bc401bf00cf006fc037c022301110006404d6072e01358039804d601020135809b81e6a0253039b0094c1cfc025307890094c0e8c0253078b0094c0e7c0253031f015e400660d56001981b1800660d5e00198358800660d660019835a800660742001983c280066000a00198001800660002001980078006600260019800880066000e0019800a800660746001981ce800660d92001981cd800660e7e001983c4800660f16001981b28006607320019835b80066073e0019835680066003201298041804a6016201298094804d6020e01358098804d60256013581be804d60f3a0135806a804d601ae01358402804d6026a014d835f805360e120132809ac0e8c026b039d009ac1b24026b039b009ac1cfc026b078b009ac070c026b008501af404ce0a760133814c8151a0257073f0095c008c025701170252404a60746012981cf804a60f16012983c4804a607360129839f804a60106012981ce804a60d92012981cc804a60d6e0129808c804a6025a012981be804a60f3a0129806a804a601ae01298402804a60d7e01298384804a6014e012980e1804a6010a035e8053c155c014f029902b04020e0e8a008381cb8020e0352008381358020e063e07aa800cc1aac00330363000cc1abc003306b1000cc1acc003306b5000cc0e8400330785000cc001400330003000cc00040033000f000cc004c00330011000cc001c00330015000cc0e8c0033039d000cc1b240033039b000cc1cfc00330789000cc1e2c00330365000cc0e64003306b7000cc0e7c003306ad000cc020c00330131000cc029c00330107000cc0e5c00330129000cc01ac0033012b000cc1afc00330045000cc035c00330805000cc1e740033037d000c4029e0d6a00a781d08029e0f0a00a781d18029e073a00a783648029e073200a7835b8029e0d6600a783588029e0d5e00a7805a8029e014e0133802081afa026301bf0098c039c026307190098c0714026307270098c08940f0d012b835a804ae0742012b83c2804ae0746012b81cf804ae0006012b83c5804ae0f12012b81cd804ae0e7e012b8083804ae072e012b8382804ae073a012b8364804ae06ea012b8008804ae0026012b8007804ae0002012b8002804ae06ca012b81cc804ae0d66012b8357804ae06c6012b8355804ae0d4e012b8352804ae002e012b806a804ae0312012b8402804ae006e012b81b9804ae00c2012b8017804ae0df2012b8073804ae0252012b81ca804ae0f36012b809d804ae02ee012b8378804ae0712012b806f804ae045e012b8119804ae001a012b8127804ae0482012b8088804ae006a04d68094c1cfc025300910094c070c025300850094c21940253033d0270402460a920091819e8152a0033039b000cc1cfc003303a3000cc1e2c00330023000cc045c0031001781cb8005e0e0a0017835a8005e0742001783c28005e0746001781ce8005e0d92001781cd8005e0e7e001783c58005e0d66001783578005e06c60017801e8005e0f3a001780488005e06fa001780118005e022e0017800c8005e0976001784028005e06960017819e8005e069e001780c08005e09720017825e8005e096a001780a08005e0e160017804a8005a022f073f008bc070c022f01f300e54041e0e8a010781348041e03ea0107818f8041e03f204a48053c1c14014f06c30053c1ad4014f03a10053c1e14014f03a30053c0e74014f06c90053c0dd4014f07890053c0e64014f06b70053c0e7c014f039b0053c1acc014f06b10053c1abc014f00b50053c00e4014f00550053c0344014f01210053c2014014f00370053c0dcc014f005b0053c00bc014f03870053c1be4014f00e70053c0374014f03970053c00f4014f079d0053c02a4014f00a70083c02ac020f01150083c1b84020f00950083c014c020f012b0083c038c020f01350083c1bf4020f06fb0083c0474020100dd81d180376073a00dd83648037606ea00dd801b80376070e00dd840280376073e00dd83a280376073600dd839f803760f1200dd83c58037604d600dd818f80376107600dd83d5803760a9200dd81bf80376064e00dd801e80376062200dd80ce8152a010706ab0041c0d8c010706af0041c1ac4010706b30041c1ad4010703a10041c1e14010700050041c000c010700010041c003c010700130041c0044010700070041c0054010703a30041c0e74010706c90041c0e6c0107073f0041c1e240107078b0041c0d94010703990041c1adc0107039f0041c036401070083006ec1afc01bb0041006ec035c01bb00b5006ec046401bb012d006ec0e5c01bb037d03ce403660d9200d980358036600b600d980a480366100a00d9801c802d2010707050041c1b0c010706ab0041c0d8c010706af0041c1ac4010706b30041c1ad4010703a10041c1e14010700050041c000c010700010041c003c010700130041c0044010700070041c0054010703a30041c0e74010706c90041c0dd40107039b0041c1cfc010707890041c1e2c010703650041c0e7c010703990041c1a9c010706a50041c045c010701190041c0e5c0107012d0041c0df40107079d0041c0354010700d90041c0374010701290041c0564010701890041c2014010700370041c01840107002f0041c0e1c010706f90041c04c4010701490041c0e540107013b0041c04dc010701770041c1bc4010700df0041c041c010701330041c00340107012b0041c04440107008300a6c1b74029b010100a6c0dec00f50149839f805260232014980a3805260386014980428052610ca0149819e8141a028f056300a3c0cf40ac9) (ReplayFast.packedGroup 3 0x6b50032c0e8400cb07850032c0e8c00cb039d0032c1b2400cb07890032c1e2c00cb03990032c1adc00cb039f0032c0e6c00cb06b30032c1ac400cb06af0032c0d8c00cb00510032c036400cb012d0032c052400cb03970032c020400cb037d0032c04dc00cb01830032c1afc00cb07050032c1c2c00cb01110032c201400cb00570032c019c00cb01530032c014c00cb0065009dc1e5c0277015d009dc1bec01c50111835a804460742011183c2804460732011181d180446073a0111835b80446073e011181b18044606e60111803080446005e0111804e80446030a011180c68044600a6011183cb804460df600e2806fc1ad401bf03a1006fc1e1401bf03a3006fc0e7401bf06c9006fc0dd401bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x658001801960002006580078019600260065800880196000e0065800a801960746006581ce801960d92006581cd801960e7e006583c4801960f16006581b280196073e006583568019601be0065805a8019600ca0111809880446020e011180958044601b20111829d80446052e053e806cc1cfc01b301c300704019e0206006781a88152200cb) (ReplayFast.packedGroup 1 0x65800c801960d56006581b1801960d5e00658358801960d660065835a801960742006583c280196000a))))
def a15 : List (Nat × Nat) := [(11,0xb0040418209904701f00ea06102f014007c03001680a004001e00e0060012005), (12,0x6082640c205e01c00b805a01a008803c012005), (50,0x6082640f805e01c00b805a01a008803c012005), (51,0x2020c105f02dc1540a804f02380f806002000b805001e), (65,0x6082f81760b804c82040fa06102000b805001e), (72,0x80830415009e03f01f005001e), (83,0x6c82b813c09903c012005c01e), (108,0x4041820be05d82dc13e09904702200c004001700a003c018), (110,0xdb858025810007a030415009903e01840bc05001800b805a028012008003c00c), (131,0x4001820be05d82e015e09902000a003c01c), (139,0x3601820b704f8264110018), (148,0x1b708e8400182099047018009003801800b405002400f006002800c), (149,0x1b00c105b82a01320880140078038018), (152,0x6082f81760b705782a413208e044021005c028), (153,0x6c82a013c09903c012005001e), (154,0x5f82020c105701f00f406002f00f806e02e), (163,0x80830415c09e03f01f005c01e), (164,0x6082f81760b7057026411c08803f01f00900400170078038018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c3001dc03540077005d001dc0d9c00770009001dc006c00770111001dc133c0077003b0023c1374008f02990023c0c34008f038d0023c094c00ed003b8361800ee0746003b81ce800ee0d92003b81cf800ee0e8a003b81cd800ee0e7e003b80d6800ee0f46003b801e800ee06fa003b80a0800ee06fe01128005c1d14001702690005c07e40017031f0005c1b0c001706c90005c017c001708050005c0604001701230005c0354001700390005c018c0017005d0005c00ec0017001b0005c0074001701290005c158c0017037f0005c0e2c001707b90005c0c84001705650005c0e1c0017019d0005c1e6c0017011b0005c1e740017013d0005c1bdc0015003b83a2800ee04d2003b80fc800ee0d86003b81ba800ee013e003b806e800ee0a0a003b80d6800ee0f46003b8093800ee0282003b83cd8141a002b06b5000ac0e84002b0785000ac0e8c002b039d000ac1b24002b0375000ac1e24002b078b000ac001c002b0011000ac004c002b000f000ac0004002b0003000ac0014002b0365000ac0e7c002b039b000ac0e64002b06b3000ac1ac4002b06af000ac0d8c002b06ad000ac0054007706c5001dc012c00770047001dc019400770049001dc02d400770051001dc02cc007700cd001dc04c4007700cf001dc03e400770037001dc00ec020700190081c03640207013300954033600a200cd81cb80336074600cd81ce803360d9200cd81ba80336073e00cd808180336003200cd801d8033600ce00cd801b8033601f200cc8059c0e5c016700810059c04c4016700db0059c019c016700190059c03640167013300954019e0d920067801d8019e02fe006784028019e00c2079a8028c0e8c00a3039f0028c1d1400a3039b0028c1cfc00a307890028c1e2c00a3026b0028c014400cf023d0059401260746004981ce801260d92004981ba8012607360049839f801260f12004983c580126073e00498014801260072004980be8012600320049840280126006e004981b98012600c2004980338012601f20049809480126072e00498067801260f360049807380122025307450094c09ac0253031f03d54019e0f12006781d18019e0f16006781cf8019e0736006780948019e02620067809d8019e01b20066809dc0e6c0277073f009dc1e24027703a3009dc1e2c0277039f009dc0c7c02770075029f404a607360129839f804a60f12012981d1804a60f16012981cf804a601020129818f804a600ea05588032c0e6c00cb03990032c011c00cb004b0032c1b1400cb03a30032c0e7400cb06c90032c1cfc00cb07890032c1e2c00cb039f0032c019402530129009dc00640277013b00a6c0524029b013100a6c041c029b012b00a6c04cc029b01c300a6c02140a510149839f8052602320149809680526014e014980e180526010a0528809dc1cfc0277013b00a4c04c40293010700a4c04ac0293013300a4c070c0293008500a4c21940293034b026e404ee0d92013b83a2804ee0e7e013b808c804ee0292013b8058804ee072e013b806a804ee0312013b83cd804ee00c208048094c0e6c025303990094c011c0253004b0094c1b14025303a30094c0e74025306c90094c0dd40253039f0094c1d140253073f0094c1e240253078b0094c00ec025300d30094c05fc025308050094c00dc025300610094c00b4025300f90094c037c025301310094c0444025303970094c1e740253079b0094c0df4025300230094c13740253034102704044604d601118134804460482011180fc8135a01bf00dd006fc0e5c01bf079d006fc1e6c01bf037d006fc008c01bf0503006fc0d040a0d00dd81358037604d200dd80fc80376099600dd8124813f2005b03a30016c0e7c005b07450016c0e6c005b073f0016c1e24005b078b0016c02c4005b01310016c00b401bb0397006ec1e7401bb037d006ec008c01bb04df006ec0d2c09b9002d81d1800b6073e002d83a2800b60736002d839f800b60f12002d83c5800b604d2002d80fc800b609be002d8267800b609ba002d814c800b60eea002d8186800b605f6002c8058c027c016303970058c1e740163037d0058c008c016305050058c0d2c0a05009f81348027e03f2009f82828027e0a06009f82658027e09ee009f83ba8027e0532003e8032c0e6c00cb03990032c011c00cb03a30032c0e7400cb06c90032c1cfc00cb07890032c1e2c00cb039f0032c02d400cb00290032c006400cb0065004fc020c0161006581d180196073e006581ce801960d920065801c80196100a006580308019602fa00658068801960736006581cc80196008e00658025801960d8a006583c48019600ca009f80988027e013e00dd81cb803760f3a00dd83cd8037606fa00dd808b80242013f039b004fc1cfc013f0789004fc0e8c013f078b004fc0e7c013f031f004fc0374013f0549004fc1dd40a8d006581d180196073e006581ce801960d920065801c80196100a006580308019602fa00658068801960736006581cc80196008e00658025801960d8a006580328027e072e009f83ce8027e0f36009f81be8027e022e01468032c0e6c00cb073f0032c1e2400cb03a30032c1e2c00cb039f0032c0c7c00cb009f0032c158c00cb077502b04006606de0026800ac1ad4002b03a1000ac1e14002b03a3000ac0e74002b06c9000ac0e6c002b073f000ac1e24002b078b000ac001c002b0011000ac004c002b000f000ac0004002b0003000ac0014002b0365000ac0e7c002b06b3000ac1ac4002b06af000ac0d8c002b06ad000ac1aac002b0015000cc006400cb0065006fc037c022300b50088c040c022301310088c041c0223012b0088c03640223053b0088c0a5c0a7d010383c48040e0746010383c58040e073e010381cd8040e00a2010380968040e01b2010382ab8040e052e0558806fc0e8c01bf039d006fc1b2401bf0375006fc0e7c01bf0745006fc0e6c01bf073f006fc1e2401bf078b006fc00e401bf0129006fc201401bf0037006fc036401bf0373006fc03e401bf0103006fc1eac0f05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb81cf8002e00be000b84028002e008a000b835f8002e0d86000b80c08002e0072000b80318002e00ba000b83a28002e0736000b839f8002e0f12000b83c58002e06ca000b81348002e063e000b80fc8002e0016004780988011e0076004780838011e0252004782a48011e0a5a004782a28011e003a004781bf8011e0156004781908011e107e004783dc8011e0a7a0047812e8011e0626004782a58011e05ba004780ce8011e02ee004783ae8011e07120047810a808ba0077039b001dc0e8c0077039f001dc0d9400770789001dc04c40077073f001dc1e2c00770745001dc09a4007701f9001dc0c7c00770399001dc0e74007706b7001dc1b240077005f001dc201400770045001dc1afc0077) (ReplayFast.packedGroup 2 0x8f03630023c1ad4008f03a10023c1e14008f039b0023c1cfc008f03970023c1e74008f037d0023c008c008f03a30023c0e7c008f07450023c1e24008f078b0023c0e74008f00b10023c1414008f038f0023c0504008f00950023c0cf4008f034f00c94002e0732000b81d18002e073a000b835b8002e0d92))))
def a16 : List (Nat × Nat) := [(5,0xdb840018209904402100f806102f014009003801800b805a028012008003601800a004401e00c), (10,0x18209902f00b805a01a008803c012005), (12,0x4780bc03e010007c034016), (22,0xdb8580182099047022010807c03c01b40c205e028012005c02d0140080038018), (29,0x1b7080030415e09904402100c205e028012007003001700b4050024010007c03601800a004401e00c), (35,0xbf05802020c105702640f807503081780a004801f00b805002000e0060012005), (40,0xdb840018209903000b805001c), (51,0x8f82ec10007f03b017807c03b01800b404800c), (88,0xb0030417c0bc05c02b813208803e01e00c205e028012008002e0140080038018), (110,0x80030417c0bc05c02b813207002000b805001c), (111,0x5f82c00c105f02f01700ae04c82200f407803b01c00c205e028010007c02e0140080038018), (136,0x80030417c0bc05c02bc150099038010005001c), (148,0x4001820be05d82e013207002000b805001e), (157,0xdb84001820a804c818005001e), (164,0x6082f81760b7057026411c08803e81e00c2050024010007803001700b404802000f007003000c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a30016c0e74005b06b70016c1abc005b06ab0016c1aa4005b06a70016c0024005b00b90016c02f4005b06d50016c0234005b00e50016c0414005b06f10016c04e4005b00530016c1bec005b06fd0016c0054005b01010016c0dec005b00ab0016c01ec005b0379036940056035a011c8005c1ad4001703a10005c1e14001703a30005c0e74001706c90005c1e240017078b0005c0044001700010005c000c001700050005c0d94001703990005c1adc0017039f0005c0e6c001706b30005c1ac4001706af0005c0d8c001706ad0005c00540017005f0005c018c001708050005c01140017016d0005c06040017000b0016c00b4013b0397004ec0274015f03930057c02bc019b01690066c1afc019b00f90066c1b14019b00cf0066c04c4019900af8356802be06c600af835a802be074200af83c2802be06ca00af8002802be000600af8000802be002a00af8357802be0d6600af8008802be074600af81ce802be0d9200af81cf802be00be00af8402802be030200af8005802be013a00af81c9802be005a00af81cb802be02da00af8091802be00fe00af8031802be0f1200af83c5802be002600af81cd802be0d5600af8353802be0d4a00af8382802be0e1e00af8388802be0e1200af8066802be026200af8067802be071600af807c802be02ca00af808d802be023e00af81bf802be0dd600af81c2802be01d200af8076802be01de00af8078802be01e600af8378802be0dfe00af8085802be0f4a00af8006802be003600ae8066c0e4c019b03970066c018c019b036b0066c1d14019b073f0066c027c019b001b0066c02cc019b071d0066c07e4019b00230066c079c019b026d0066c0794019b01bd0066c0934019b037f0066c0afc019b06510066c0594019b00f7032f402ce09f600b381ab8140a013f00d9004fc1564013f035702b040276005a009d81d180276073e009d81ce8027600c6009d802e802760736009d839f802760f12009d83c5802760732009d809a802760262009d8025802760036009d804e8027e0e4e009f81128027e00ee009f801a8027e0e32009f80e281e1a00ef04d5003bc0d4409bd004b806c8012e0a7e004b81a881522005b03a30016c0e7c005b07450016c0e6c005b073f0016c1e24005b078b0016c0e74005b026b0016c0c7c005b00750016c0144005b001b0016c04ec005b023d02ac4002e0d5e000b83598002e0022000b835a8002e0742000b83c28002e0746000b81ce8002e0d92000b81cf8002e002a000b802f8002e100a000b80c08002e02da000b80918002e01aa000b801c8002e00c6000b802e8002e0e8a000b81cd8002e0e7e000b83c48002e0f16000b80098002e001e000b80008002e0006000b80028002e06ca000b81cc8002e0d62000b81b18002e0d5a000b8005800b60d76002d8362800b60096002d8016801de00760077803b8027e072e009f801e8027e0f3a009f83cd8027e015a009f81be8027e01be009f80118027e0262009f826e8027e068204e0803bc1d1400ef073f003bc09a400ef01f9003bc012400ef00df003bc04c40221003b81c9800ee01f2003b80d4805a2005b03a30016c0e7c005b039d0016c018c005b005d0016c1d14005b039b0016c1cfc005b07890016c1e2c005b002d001dc0e5c0077079d001dc1e6c0077037d001dc008c00770117001dc00ec00ef0131003bc024400ef001b003bc137400ef034b026f400ee0162003b800d8051a005b03a30016c0e74005b06c90016c0e7c005b07450016c0e6c005b073f0016c1e24005b078b0016c09a4005b031f0016c07e4005b003b0016c04c4005b00650016c00b400ef04dd003bc044400ef04df003bc133c00ef0775003bc0a6400ef030d003bc0c1c00ef02f7003bc0e1400ef04e1003bc06740f310065800d80196003a00658055801960a9200658296801960a76006582a2801960a8e00658099801960a7a006581bf801960eea0065818680196060e006581908019605f2006581658019605ae075c801dc02c40077001b001dc155c00770563001dc14dc00770561001dc029c00770775001dc0b4c060d000b83578002e0d66000b80088002e0d6a000b81d08002e0f0a000b81d18002e073a000b83648002e073e000b800a8002e00be000b84028002e0302000b806a8002e008a000b80318002e00ba000b81cd8002e0e7e000b83c48002e0026000b80078002e0002000b80018002e000a000b81b28002e0732000b835b8002e0d62000b81b18002e0d5a000b83548002e0d7e000b83828002e0016003b8384800ee0076006581cb80196007a006583ce80196015a006580528019606fa00658370801960046006583cd80196007e006580988019609ba006581a081382007f0503001fc0d040a0d003b81cc800ee0746003b81ce800ee0d6e003b8364800ee073e003b802f800ee100a003b8022800ee0d7e003b8384800ee0d86003b801c800ee0e8a003b81cd800ee0e7e003b83c4800ee0f16003b8134800ee03f2003b8024800ee007e003b801d8041a009300ad000e400fe0996003f827b800fe0a06003f814c800fa001706b30005c1ad4001703a10005c1e14001703990005c0e8c0017039d0005c1adc001706b10005c1b24001706af0005c00440017039f0005c00540017005f0005c2014001700450005c1afc001701810005c0354001700630005c01740017039b0005c1cfc001707890005c004c0017000f0005c0004001700030005c0014001703650005c0d8c001706ad0005c002c009303970024c1e740093037d0024c008c009301170024c012400cb01310032c019400ef001b003bc152400ef0091003bc0d2c00ef079b003bc04dc0a8d006581cb8019609be006581a580196067a0065826e8019609c2006580a081e6a009303630024c1ad4009303a10024c1e140093039b0024c0e5c0093079d0024c0df4009301170024c0e8c0093039f0024c0e74009300630024c0174009303990024c011c0093001b0024c051c009305630024c1e6c0093034b0024c04dc0ac1) (ReplayFast.packedGroup 3 0x9d833b802760532009d81838027605a605c28046c1934011b06790046c19d4011b02f70046c0a640619007b8359801ee0022007b835a801ee0742007b83c2801ee0746007b81ce801ee0d92007b81ba801ee0d5e007b801b801ee0df2007b8382801ee0d86007b8402801ee005e007b81cf801ee00b6007b83c5801ee0736007b839f801ee0f12007b818f801ee0016007b8003801ee0026007b8007801ee0002007b8001801ee000a007b8358801ee0e1a007b8016801ee0252007b841d801ee0ac6007b842e801ee01f6007b80d6801ee06fe007b8188801ee0ff2007b82b2801ee0dbe007b805b80452005b03870016c001c005b00110016c004c005b06b50016c0e84005b07850016c0e64005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x387003dc0e7c00f7078b003dc0e6c00f7073f003dc1e2400f7031f003dc002c00f70003003dc001400f70399003dc1adc00f706b1003dc1afc00f706c3003dc01ec013b008d004ec0304013b0557004ec14dc013b00a7004ec1584013b02d30183402360746008d81cf802360e8a008d81cd802360e7e008d804680276064e009d8188802760c9e) (ReplayFast.packedGroup 1 0x3dc1acc00f70011003dc1ad400f703a1003dc1e1400f703a3003dc0e7400f706c9003dc0dd400f706af003dc00dc00f7))))
def a17 : List (Nat × Nat) := [(5,0xc104c817805c02d008803c012005), (10,0xb801e40e206e03401840a0030), (22,0xb8053026c07c03c81c80da06a03201840be05401f00e003e01d008803c012005), (29,0xbe01f40f4074038818407802d), (31,0x80830415c09c03f01e005c01c), (36,0x11c04e01f40c203c010007402800c), (37,0x80830417c0bb05b82a013208e04401f00c004001700a003c018), (50,0x11c08002f01700b7054027813809903e01e00c204801e00ec05002000e806c02800c), (59,0x80830415009c03e018005001c), (61,0x5c029813609a04b02000c105702640f806101c00b805a01d008803c012005), (70,0x1b708003d01d80c105702640fc07c03c012005c028), (79,0x80830417c0bb05b82b813208e04401e00c004001700a003c018), (89,0x80830415c09c03c018005c01c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d8003800760022001d800980076001e001d800080076000a001d81cc8007600ba001d80948007600b6001d83628007200b70549002dc151400b703c1002dc14ec00b7052d002dc1cbc00b70133002dc151c00b70775002dc0c3400b70307002dc094c00b702fb002dc0be400b702cb002dc073400b7075d002dc1c7c00b70227002dc0c4c00b7074f002dc098400b7075b041f400760a92001d82a2800760a5a001d835a800760742001d83c2800760746001d83c580076073e001d83a2800760f12001d81cd800760e7e001d8135800760482001d81ce800760d92001d81cc800760d6e001d8359800760d62001d835780076035a001d802d800760072001d8022800760246001d800e8017e0d7e005f81bf8017e0156005f83618017e107e005f829e8017e0f3e005f812e8017e0626005f81c38017e05ba005f808f8017e0eba005f81c48017e042a022e802dc06b400b70549002dc1ad400b703a1002dc1e1400b703a3002dc0e7400b706c9002dc0dd400b7039f002dc1d1400b7039b002dc1cfc00b7078b002dc0e6400b706b7002dc1acc00b706b1002dc1abc00b70805002dc00dc00b7005b002fc017c00f7002f003dc0e1c00f700fb003dc02d400f70041003dc015400f70121003dc1afc00f706c3003dc1c3400f7083b003dc0c9c00f7037f003dc0c4400f707f9003dc152c00f706df003dc02dc0229005d835a801760742005d83c2801760746005d83c580176073e005d83a2801760f12005d81cd801760e7e005d8135801760482005d81c080176073a005d83648017606ea005d800880176001e005d800180176000a005d81cc801760d66005d8358801760d5e005d8004801760042005d806080176016a005d801c80176100a005d801b80176005e005d81c38017600f6005d83628017600ba0099804c803260eea00c983cf80326064e00c983ac803260ee600c981888032607a600c982ee803260bfe00c9814c8032601f600c98186803260bc600c9817d80326054a074e804cc17a401330607004cc0c44013302ef0199401ee070e007b8357801ee0d62007b8007801ee0042007b805a801ee0242007b803e801ee00aa007b8020801ee0182007b8004801ee0702007b835a801ee0742007b83c2801ee0746007b81cf801ee0e8a007b81cd801ee0e7e007b83c4801ee0006007b8002801ee0732007b81ce801ee0d6e007b8359801ee0d7e007b8361801ee005a007b802e801ee064e007b83b9801ee0622007b8189801ee0bba007b82c4801ee0c0e007b814c801ee060e007b8163801ee0596075c802ec182400bb0605002ec17ac00bb02ef002ec0bdc0661002d837c800b60e0a002d8012800b60e1a002c802bc1ad400af03a1002bc1e1400af039b002bc1cfc00af0789002bc0e8c00af078b002bc0e7c00af0745002bc09a400af01f9002bc0c7c00af000b002bc0e7400af06c9002bc001c00af0011002bc004c00af000f002bc000c00af0005002bc0e6400af06b3002bc1ac400af06af002bc01ec00af005d002bc017c00af0021002bc201400af0129002bc12a400af0557002bc14dc00af0039002bc011400af0057004cc048c0133001d004cc01240133037f004cc032401330563004cc0264019b06c50066c029c019b05610066c1dd4019b02d30183402660ac6009981c5802660aba0099835a802660742009983c2802660732009981d180266073a0099835b80266073e00998359802660d620099835f802660d86009983cf802660f72009981c3802660aca0099808f8026602360099808480266021a009980b8802660dee009980718014a00f706b5003dc0e8400f70785003dc0e6c00f7073f003dc1e2400f703a3003dc1e2c00f7039f003dc1d1400f70269003dc07e400f7000b003dc0e0400f7039d003dc1b2400f70375003dc004400f70013003dc003c00f70001003dc000c00f70005003dc0e6400f706b7003dc1acc00f706b1003dc1abc00f706a9003dc01ec013300990066c0374019b01190066c0e2c019b00f90066c06a4019b00c10066c00dc019b05070066c048c019b016d0066c047c019b03890066c0ccc019b03310066c0e44019b02f70066c00ec019b07090281402660e8a0099839f8026604d6009981ba8026606ce0099805a8026600720099802080266006e009981c38026601f200998094802660012009980608026601720099805e80266011a0099835f802660d8a0099804c803360b6600cd82db80336049600cd82df803360b8600cd816780336051200cd817180bd20133073f004cc09240133066f004cc192c0133066b004cc0bdc013302d3004cc0a640611008d8056802360e0a008d8388802360e12008d80b0802360daa008d83fc802360142008d81be8026200f706b5003dc0e8400f70785003dc0e6c00f7073f003dc1e2400f703a3003dc1e2c00f7039f003dc1d1400f70269003dc07e400f7000b003dc0e0400f70003003dc001400f70399003dc0d8c00f7007b0046c0464011b04cb0046c130c011b05010046c13dc011b05050046c0024011b00c10046c13e4011b05070046c0c44011b03330046c0cd4011b07670046c0b9c011b02510046c1d74011b072b0046c0b340435007b835a801ee0742007b83c2801ee0746007b81cf801ee0f16007b81cd801ee0e7e007b83c4801ee063e007b8005801ee073a007b8364801ee06ea007b8008801ee001e007b8001801ee000a007b81cc801ee0d66007b8358801ee0d5e007b805a801ee0072007b8020801ee00aa007b803e801ee0242007b801b801ee070e007b803d802360d8a008d8046803360aae00cd82b1803360a6e00cd8053803360ac200cd83ba8033605a603068046c0e04011b039b0046c1cfc011b07890046c0e8c011b039f0046c0024011b00c10046c0234019b00af0066c02740b8100af83b7802be0eea00af83bc802be0cb600af82c9802be0cee00af8188802be066600af819a802be0ece00af817381d72013b064d004ec19e4013b0675004ec0bdc013b02d3004ec0a640611) (ReplayFast.packedGroup 3 0x5b81ba8016e06ca005b84028016e006e005b81b98016e01f2005b80948016e0012005b80608016e0bce005b82ff8016e05de005b81988016e04a2022e800ec1ab4003b0363000ec1ad4003b03a1000ec1e14003b039b000ec0e8c003b039f000ec0d94003b0003000ec1e24003b0057000ec04c4003b073f000ec1e2c003b0745000ec09a4003b01f9000ec002c003b0381000ec007400b704df002dc041c00b70009002dc030400b704d3002dc138400b70311002dc0bbc0665001d83568007606c6001d835a800760742001d83c2800760736001d81d180076073e001d81b2800760006001d83c48007600ae001d8098800760e7e001d83c5800760e8a001d81348007603f2001d818f800760016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b1000ec1abc003b0363000ec1ab4003b026b000ec09a4003b01f9000ec015c003b0131000ec0904003b001d002dc016c00bb0039002ec048c00bb0049002ec044400bb0107002ec03e400bb01a9002ec030400bb011f002ec138400bb0389002ec0ccc00bb0331002ec097400bb025101174016e0e8a005b839f8016e04d6005b81208016e0702) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3a3000ec0e74003b06c9000ec0e7c003b0745000ec0e6c003b073f000ec1e24003b078b000ec0044003b0013000ec003c003b0003000ec0d94003b0399000ec1acc003b) (ReplayFast.packedGroup 0 0xec002c003b0381000ec1ad4003b03a1000ec1e14003b))))))
def a18 : List (Nat × Nat) := [(14,0x2000c104c818405c02d008803c012005), (22,0x1700a604d80f807903a81b40d406102f80e003e01d008803c012005), (70,0x1f40ea06d03081680ac05002400f004001d00c005002400c), (78,0x8003f01700b705702a413207e03e01e009002e), (87,0x4001fa0f506f02f81760ae03f01e009c02e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b5000ec0e84003b0785000ec0e8c003b039d000ec1b24003b0375000ec0e6c003b073f000ec1e24003b078b000ec0044003b0013000ec003c003b0001000ec000c003b0005000ec0d9c003b0365000ec0e7c003b0399000ec1acc003b06b1000ec1abc003b0363000ec1ab4003b06ab000ec1aa4003b001d0016c0e5c005b002d0064c0264019300c90066c04c4019b00cd006ac017401ab0133006ac151c01ab0023006ac04ac01ab0355006ac012401ab0541006ac00e401ab00f9001b40336072e00cd81c1803360d9200cd81ba803360e8a00cd839f80336018200cd805c80336017a00cd802d80336019a00d5801a803560e3a00d580fc80356004600d581278035604da00d581be80356049a00d5806e8035601f200d5801b8035601aa00df80918037e019600df808f8037e06fe00df81c48037e03ca00df812d808ba01bb05fb006ec0d040bfd00cd827080336068204dc8064c1aac019306af0064c1ac4019306b30064c1ad4019303a10064c1e14019303990064c0e8c0193039d0064c0e7c019303970064c0264019303810064c1b24019303750064c1e240193078b0064c0e6c019303630064c0324019b01490066c0174019b036d0066c0124019b05610066c00e4019b03550066c00dc019b00f902ad403260d5600c98357803260d6200c98359803260d6a00c981d0803260f0a00c981cc80326074600c981ce80326073e00c981cb80326013200c981c1803260d9200c981ba803260e8a00c981cd803260e7e00c983c4803260f1600c981b1803260d5a00c9835480326018200c9805c80326017a00c9802d80326007e00c9801a803260e3a00c980fc80326004600c9838c80326038a00c981278032604da00c981be80326049a00c9812580326018e00c9807c80326006e00c9806a80326024600c9806580326023600c981bf80326070a00c980ef8032603ca00c9810d803260e2600c9839181e1a018f066b0063c0d040cdd009981c9802660d92009981ba802660d6e009981c7802660d8a00998384802660d7e009980228026602aa009980b780266100a0099801b8026600c2009980178026601fa0099807c8026602ce00998063802660296009980a2802660e0e0099809c802660f2a0099807981bc200b70393002dc1b2400b70375002dc0db400b700ad002dc012400b70039002dc05ac00b70805002dc00dc00b70061002dc023402cd002d800e800b60016002d81c0800b60d6a002d81d0800b60f0a002d81d1800b6073a002d8364800b60f12002d8001800b606ca002d81cc800b60d6e002d81cf800b60736002d8359800b60d62002d81b1800b60d5a002d8354800b60d4e002d8352800b600b6002d8098800b6005a0099802e802660a8600998048802660a920099805d80266016e0099805f802660696009981a780266001a009982a3802660a8200998044802660d8a0099809b802660daa0099838680266012e0099835f8026602aa07c28016c1ab4005b03630016c1ad4005b03a10016c1e14005b039b0016c0e8c005b039f0016c0d94005b00030016c1e24005b005b0016c04c4005b001d0016c002c005b07450016c1cfc005b00010016c0014005b03990016c0024005b00c10016c01ec005b002d004cc01f40133033d004cc180c013303d3004cc177401330589004cc138401330035004cc1c74013301f9004cc008c013301c5004cc071c01330293004cc1e1c0133074f004cc07540133029f00f2401f60262007d839f801f609be007d8304801f607a2007d82c3801f60bd6007d801a801f605de007d80e2801f6049e007d83c3801f6044a022e8016c0084005b06b50016c0e84005b07850016c0e8c005b039d0016c1b24005b03750016c0044005b000f0016c1acc005b06b10016c1abc005b00b50016c00e4005b08050016c00dc005b002f0016401ee00f6007d81a5801f6067a0606803dc182400f703410302400b60d5e002d8358800b6001e002d8010800b6016a002d8090800b600fa002d802a800b60082002d835a800b60742002d83c2800b60732002d81d1800b6073a002d835b800b60d66002d8362800b6005a06be802dc007400b7000b002dc0e0400b706b5002dc0e8400b70785002dc0e8c00b7039f002dc1d1400b70789002dc000400b70005002dc0d9400b7039d002dc0e6c00b70363002dc1ab400b7005b003dc017c00f700c1003dc04b400f7005d003dc157c00f703c3003dc155c00f70563003dc12a400f7028f003dc0a4c00f7071d003dc07e400f7074f003dc075c00f7029f00f24017e0e8a005f839f8017e00be007b819e801ee0a0e007b8339801ee0c9e007b82cb801ee07c2007b801a801ee0e3a007b80fc801ee0046007b80e2801ee038e007b8149801ee0f0e007b83a7801ee03aa007b814f8079200bf0745002fc1cfc00bf0505002fc165400bf03df002fc017c00f70035003dc1c7400f701f9003dc096c00f701c5003dc079c00f7071503c34017e0e8a005f839f8017e0e5e005f82828017e0b2a005f81ef8017e0ce2005f83268017e0cf2005f801a8017e0046005f80e28017e038e005f81498017e0f0e005f83a78017e03aa005f818c8098200b7001d002dc0e5c00b7000b002dc0e0400b706b5002dc0e8400b70785002dc0e8c00b7039d002dc1b2400b70789002dc004c00b7000f002dc0d9400b7039b002dc1ac400b706af002dc1aa400b706a7002dc1a9400b7005b002fc017400bf0147002fc157400bf0563002fc02ec00bf00b7002fc02fc00bf000d002fc022400bf06d5002fc02a400bf07f9002fc0d2c00bf009702b0401760386005d80f9807aa00b706b5002dc0e8400b70785002dc0e8c00b7039d002dc1b2400b70375002dc004400b7000f002dc0e6400b706b7002dc1acc00b706b1002dc1abc00b70021002dc030400b700b5002dc00e400b70041002dc015400b7007d002dc048400b70805002dc00dc00b7002f002dc015c00b706c5002dc00b40d7d0057802b8016e0696005b819e819da00af0679002bc0d040ce9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6b50016c0e84005b07850016c0e8c005b039d0016c1b24005b03750016c0e7c005b07450016c0e6c005b073f0016c1e24005b078b0016c1acc005b06b10016c1abc005b03630016c1ab4005b026b0016c01d4005b00510016c02d4005b00390016c0104005b00550016c05f4005b08050016c00dc005b00610016c00bc005b03870016c00b4019301310064c0904019305f50064c1754019305f10064c0f3c019305ed0064c03ec019300f50064c177c019300c90066c17cc019b07750066c0a64019b084b0066c1e7c019b030d0066c0c54019b02a50066c0bec0e9d00c982fa803260bde00c9835a80326074200c983c280326073200c981d180326073a00c9835b80326073e00c98359803260d6200c98362803260d7e00c9836180326109600c98188803260bee00c980cb80326026e00c980298032602f600c9837e8038a005b03870016c1ad4005b03a10016c1e14005b03a30016c1e2c005b00750016c0e7c005b07450016c1e24005b039b0016c1cfc005b026b0016c0e74005b06c90016c16e4005b06490016c199c005b02490016c197c005b00f50016c00b4019306650064c1dd4019302d30064c0a64060d002d8333800b60cc2002d835a800b60742002d83c2800b60732002d81d1800b6073a002d835b800b6073e002d8359800b60d62002d8362800b60d7e002d8361800b61096002d8188800b60cd2002d80cb800b6026e002d8029800b602f6002d837e8038a003b000b000ec0e04003b) (ReplayFast.packedGroup 0 0x5b))))
def a19 : List (Nat × Nat) := [(14,0xc104c818405c02d008803c012005), (22,0x100060826411c07c030012007c03001700b405002000d0058012005), (43,0x4041820ae03f01f00f002e), (45,0x17608003e81840b40560280120076030016809004001d00c005002400c), (46,0x6f030417c0b704f826411c01e), (47,0x80830417c0bb05b82b813208804201f80f804801d80b8038018), (61,0x4041820a803f01f00f0028), (62,0x1f80c105f02ec16e0af04c823811008403f01f009c03701700a0038018), (76,0x5d82000fa079030817c09003b01b80c005a028012008802800c), (99,0x8083c01820ae03f01e00e002e), (110,0x8083c01820a803f01e00e0028)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2583a28009607360025839f800960f12002583c5800960d62002583578009606c60025835680096003a0025801480096072e0025802f80096004a00378013800de01a6003780a8800de02fe0037801b800e601620039801e800e6008e0039835c800e600b20039809b81f72004b07450012c1cfc004b06b70012c0dac004b00630012c0094007304cb001cc16f4007303cb001cc16cc007305c1001cc00d40073071d001cc07e400730023001cc079400730293001cc0a7c007301c703a7400960052002581cb80096004a003980cc800e603f200398136800e604860039830c800e6069606168012c1b14004b01370012c1e6c004b07db0012c0614004b037d0012c014c004b00230012c0dc4004b0025001cc138c00730729010e400de0d6a003781d0800de0f0a003781d1800de073e003783a2800de07360037839f800de0f12003783c5800de0732003781ce800de0d6e00378359800de0d62003781b1800de008600378069800de02fe00378058800de008e0037836281afa0053026b0014c09a4005301f90012400760d96001c8012c138c004b024302654007606de001d800d80076016a001d80148009a001706b50005c0e84001707850005c1e24001703a30005c1e2c001700110005c004c0017000f0005c0004001700030005c0014001703650005c0e640017039d0005c1adc0017039f0005c0e6c001706b30005c1ac4001706af0005c0d8c001706ad0005c0dd4001706c90005c002c003b0381000ec0074004b0025001bc00e4006f005d001bc0144006f0131001bc04ec006f053f001bc0d64006f0357001bc1504006f0547001bc03e4006f00e3001bc0114006d005181ba801460e7e005182ac80146060a005181ac80146013e005182ad8014601c60051807c80146008a0036801cc0e8400730785001cc0e8c0073039d001cc1b2400730375001cc0e7c00730745001cc0e6c0073073f001cc1e240073078b001cc0d9c00730365001cc0e64007306b7001cc002400730021001cc018400730131001cc014400730039003cc02d400f30079003fc03e400ff0037003fc011400ff00e3003fc01fc016703570059c1764016704dd0059c0a5c0045007f826a801fe0baa007f82f9801fe05320022803cc01e400ff0359003fc135c00ff05d7003fc0a5c00450079826a801e60bda007980fc801e6049a026c801cc0dd400730039003cc010400f30037003cc038c00f300f90067401460746005181ce801460d92005181ba80146073e005183a28014607360051839f801460f12005183c58014604d60051803a8014600a200798120801e6016a007982f6801e600720079807c800da00c303a10030c1e1400c303a30030c0e7400c306c90030c0dd400c3039f0030c1d1400c3039b0030c1cfc00c307890030c1e2c00c303990030c1adc00c300cd0030c0e5c00c300ed0030c02d400c30061003cc02cc00f300e9003cc00d400f3071d003cc07e400f30023003cc0e2c00f300f9003cc1c6400f301c5003cc093c00f3026d003cc092c00f30037003cc01fc00f30123003cc046c00f30385003cc086c00f30723003cc1e1c00f301d5003cc079400f301e7003cc0dfc00f302bf003cc06f400f30079032840186072e006181c9801860746006181ce801860d92006181ba80186073e006183a28018607360061839f8018607320061835b801860e120061807180186008a006180b780186100a0061801b8018600c200ef807c803be01fe00ef80b3803be06fe00ef8078803be0b7200ef81ee803be01de00f380e28013201e303590078c13f401e3064b0078c0a5c004500ef82c8803be09f600ef8328803be0f0e00ef838e803be03f200ef80dc8077a01db03750076c00e401db00410076c00dc01db00f90076c038c01d300e90076c0d6401db03570335403a60cbe00e981aa8199201c706c50071c1c240d7d00cd81d180336073a00cd83648033606ea00cd81cf803360e8a00cd81cd803360e7e00cd83c4803360f1600cd81358033600ea00cd8028803360b7200cd805a80336049200cd801c803360cbe00cd807c800da004b001d0012c002c004b03810012c1ad4004b03a10012c1e14004b039b0012c1cfc004b07890012c0e8c004b078b0012c0004004b00030012c0d94004b039f0012c0d8c004b06ad0012c0094019b005d0066c00b4019b01310066c012c0275002d82ac800b60ac6002d81a880c12004b001d0012c002c004b06b50012c0e84004b07850012c0e8c004b039d0012c1b24004b039f0012c1d14004b039b0012c1cfc004b07890012c001c004b00110012c003c004b00010012c000c004b00050012c0d94004b072f0012c1ac4004b06af0012c0d8c004b06ad0012c0094005b00090016c0084005b002d0066c0e5c019b00cd0071c04c401c700db0071c035401c7002f0071c02d401c700770071c00d401c700230071c1c6401c701c50071c071c01c700df0071c0d4401c705850071c175401c705f10071c1e1c01c702930071c089401c701d50071c1d3c01c7031501304037e0bea00df814b8176a01ab00d5006fc0d4401bf034b02f9403560bea00d581ab81812019b002d0066c0e5c019b03810066c1ad4019b03a10066c1e14019b03a30066c0e74019b06c90066c0e6c019b073f0066c0e7c019b06b10066c1abc019b03630066c1ab4019b00730066c0204019b00c30066c00bc019b00b50066c0324019b03510066c16e4019b03dd0066c1644019b06490066c198c019b06590066c13ec019b004d0066c008c019b01c50066c071c019b02930066c1e1c019b074f0066c0754019b027d0066c0c54019b029f014d403260cce00c98326803260a0a00c9814b8008a005f06b50017c0e84005f07850017c0e64005f06c50017c04dc005f03950017c0e8c005f039d0017c1b24005f06b70017c0e7c005f06b30017c1ac4005f06af0017c00e4005f00410017c0154005f017d0017c2014005f06bf0017c014c005f00610017c00bc019307050064c1c2c019300e30064c1bf402f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x43835a8010e0742004383c28010e0732004383628010e0746004381ce8010e0d96004381cf8010e0e8a004381cd8010e0e7e004383978010e0d6e004383588010e0d5e004381b18010e0d5a004383558010e0e52004381218010e0e7a0043810e8010e042e0043838b8010e0e4a004381b88010e0422004381078010e00a6004383c38010e0272004380a08010e0442004383788010e0ff2004381168010e04560043837a8010e0156004380dd8010e0ebe0043832a81d7200730619001cc0cf40c35003781d1800de073e003783a2800de07360037839f800de0f12003783c5800de0732003781ce800de0d6e00378135800de005200378365800de016a00378020800de01a200378090800de006e0039801c8010e0b86004382e08010e0b7e004381888010e05ee0334801cc0e8c0073078b001cc0e7c00730745001cc1e240073039b001cc1cfc0073026b001cc027400730243001cc02bc0073060d001cc185c007302d3001cc0a64060d003783a2800de0d8a0037835f800de0d860037801b800e60b36003982e1800e60b8200398123800e60622003982dd800e6066600398193800e6035a003981c4800e6070e011e801bc1b0c006f0383001bc1d14006f0243001bc0924006f0619001bc186c006f0613001bc0c44006f07b9001bc06b4006f0333001bc0dfc006f00cb001bc0e24006f0143000a400960d6a002581d0800960f0a002581cc800960746002581ce8009600d2002581b780096073e) (ReplayFast.packedGroup 0 0x10e0e16004383828010e0d86))))
def a20 : List (Nat × Nat) := [(5,0x60826405c02d008803c012005), (14,0x5e01f00ec04001f00e805802800c), (18,0xc105702640f806102f014009002e01600a004001f00c0058012005), (20,0x80030417c0bc05c02b813204001700b005001c), (22,0x6082f81760b8057027813207c030010005c01e), (23,0x8e82000fe07901f00c005c02d0140058012005), (27,0x1b708003781820ae04c81f80f8061028013809003001700b0050024010006802800c), (28,0x80830415c0ac03f01f005c02c), (33,0xb104d81820ae05682a410007903a81840a003e01700b005002000e8058012005), (100,0x7e03041700ae04c82200f806002400b8038018), (106,0x4041820a803e01e00c0028), (111,0x7e036415009903e0180090028), (113,0x9a01f40f203c01b80c8048014), (116,0x4041820ae03c01c00c002e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a8012c0044004b039b0012c1cfc004b03990012c0324004b03510012c1844004b05b90012c0134004b07290012c090c004b024f010e4004607360011839f800460746001183c58004600ea0011830880046047605b88006c002c001b06b50006c0e84001b07850006c0e8c001b039f0006c1d14001b039b0006c1cfc001b07890006c1e2c001b00070006c0004001b00030006c0014001b03650006c0e64001b039d0006c1adc001b06b10006c0d8c001b06ad0006c1aa4001b06a70006c1a94001b03830006c0044001b00250006c04c4001b00270006c00dc001b03810006c0174001b05490006c0244001b05350006c150c001b034b0006c01ac001b00bb0006c02dc001b00bf0006c08e4001b021f0006c151c001b000d001cc09b400730235001cc1b1400730137001cc0224007301f9001cc0dc400730053001cc1b54007304a5001cc024c007306d7001cc1c3400730097001cc02a4011d0037839f800de004e003781cb800de0e8a0037835b800de006e0039811c800e6043e00398136800e6046a00398119800e603e6003981b8800e60712003982a4800e60122003981a5800e6067a00398035800e60a8e00398362800e6026e00398029800e6030a0174801bc1cfc006f03c9001bc167c006f05a9001bc16b4006f0535001bc0cf4006f01c3001bc0ff4006f01f3001bc045c006f005d001bc1c7c006f01ed001bc0a3c006f086d001bc07740571002783a28009e04d60027818f8009e047205348012c0094004f03810013c0174004f054d0013c009c0a6d0025839f80096002600258012800de004e0037829b800de0b7a003781e5800de0b66003782e0800de0386003781fe800de03e60037808b800de00ba0037819e800de0e3e003780f6800de051e00378436800de03ba02b88013c1d14004f073f0013c1ca4004f02430013c0874004f02170013c09b4004f07250013c0844004f020f0013c07cc004f05630013c157c004f03c30013c155c004f07870013c0b34004f02210013c1d74004f02d90115400960e7e0025830c800960c1a0025830a8009607aa002582a680096067a002580e18009607fa002580f980096022e0025802e800960e3e002580f680096051e002584368009603ba02b88009c1d140027026b0009c0c7c0027054d0009c090c0a6d00118005800460d6a001181d0800460f0a001181d180046073e001183a28004607360011839f800460f12001183c580046000e001180088004e002600258007800960002002580018009606ca002581ce80096073200258358800960d5e002581b1800960d5a00258034800960012002580128009e02620027801b8009e004e00398010800e601820039805c800e6017a0039803d800e600720043811c8010e04da004380218011603f20045827080116067a007c8021c1ad4008703a10021c1e14008707890021c08e4008703a30021c0e7c0087021f0021c08cc008703890021c0e6c008702350021c0854008703710021c1c94008703990021c1b14008703970021c1d140087039d0021c1adc008706b30021c1ac4008706af0021c1aac008706a90021c1b2c008700b50021c0104008700550021c0484008706bf0021c1c140087070d0021c1c2c008706d50021c0394008700530021c04e4008701410021c04fc008706f10021c1fe4008700150021c1bd4008700ab0021c063c0087072d0021c1d74008705f90021c0d3c0c01003982d6800e6067a05ae8013c1abc004f06b10013c1ad4004f03a10013c1e14004f03a30013c0e74004f039f0013c000c004f078b0013c1e24004f039b0013c1cfc004f03990013c01a4004f06ad0013c0d8c004f01310013c00dc004f07450013c0004004f00050013c0074004f00450013c1b14004f0027001cc1af400730059001cc01bc007300390021c093c008702390021c087c04690027835a8009e0742002783c28009e0006002783568009e06c6002781cd8009e0746002781cf8009e0f12002780988009e0d5e002783588009e073a002783c58009e0e7e002781cc8009e00d20027801b8009e003a002780228009e06de002780008009e000a002781b38009e004e004381b58010e00c600428022c0e8c008b039f0022c1d14008b039b0022c1cfc008b07890022c1e2c008b00450023c08e4008f026d0023c07e4008f080d0023c0d2c09b9004582d680116069605aa8021c0e5c0087039b0021c0e8c0087039f0021c1e24008701310021c1d140087073f0021c1e2c0087072f0021c0e64008706c50021c00e4008702390021c087c0087026d0021c08d4008702330021c0984008701f90021c093c008703290021c05cc008701370270400e6072e003982d6800e609920039819e800e60046003982d7800e606fa0039809b81f6a004f06af0013c1ac4004f06b50013c0e84004f07850013c0e8c004f039d0013c0e64004f00690013c0074004f039f0013c000c004f078b0013c1e24004f039b0013c1cfc004f06ad0013c0d8c004f01310013c00dc004f03970013c0dbc004f00010013c009c007300d3001cc1e740073037d001cc008c0073080d001cc13240073034b001cc0cf400730239001cc087c007304dd001cc138400730235001cc1b1400730137001cc02540073024f0036400de0e8a00378135800de04d20037811c800de03f2003782d1800de0b5a00378264800de003a003781c0800de0182003782d7800de06220037817780cca004b00090012c1ad4004b03a10012c1e14004b03990012c0e8c004b039d0012c01a4004b000b0012c1e24004b00070012c0044004b00130012c003c004b00010012c000c004b00050012c1adc004b039f0012c0e6c004b06b30012c1ac4004b06af0012c0d8c004b06ad0012c1aa4004b0025001bc0e04006f0021001bc0304006f00b9001bc02f4006f0037001cc0e5c0073005f001cc015c007306cb001cc02d4007306c5001cc010400730055001cc1afc00730705001cc1c34007306d5001cc0394007300390021c010c008b05c30022c0cf40b81) (ReplayFast.packedGroup 4 0xb000d0002c002c000b06b50002c0e84000b07850002c0e8c000b039f0002c1d14000b039b0002c1cfc000b07890002c1e2c000b00070002c003c000b00010002c000c000b00050012c0d94004b03990012c0e74004b06b70012c1acc004b06b10012c1abc004b03630012c1ab4004b06ab0012c1aa4004b06a50012c01a4004b00090012c0094005701310015c00dc005703970015c0354005700db0015c1b14005701370015c00e4005700770015c1b2c0057001b0015c0074005700b50015c0314005700c30015c0104005700550015c053c005706bf0015c014c005707050015c1c34005703710015c1b540057008b0015c02840057002b0021c1bec008707970021c0df40135003980fc800e6004600398136800e601be0039811c800e606a205a4801bc0e8c006f039f001bc1d14006f039b001bc1cfc006f0789001bc1e2c006f026b001bc01d4006f023902d2400960d6a002581d0800960f0a002581cc800960746002581ce8009600d20025835b800960d6600258358800960d5e002581b1800960d5600258354800960d4a0025800880096072e002580398009601020025836280096026e00258012800de0d960037800d800de003a0037805a800de018a00378061800de00820037802a800de029e0037835f800de00a600378382800de0e1a003781b8800de0daa00378045800de014200378015800de0df6003783cb800de06fa))
def a21 : List (Nat × Nat) := [(2,0xc104c81f005c01f008803c012005), (6,0xc104c81f00c202e008803c012005), (8,0x36e10006082b813208e03000b8058028), (9,0x80030417c0bb05c02b813204001700b005001e), (19,0x80030417c0bb05c02bc15009902000b005001e), (27,0x1b7080030415e0a804c8180058028)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf80118003e01c6000f82648003e0082000f800d802d2000b03650002c04c4000b06cd0002c1d14000b073f0002c1adc000b00050007c020c001f00270007c003c002305350008c08e40023021f0008c09b4002302330008c08d4002301f90008c0e240023024f0008c1294002300ad0008c0124002307f90008c0104002301210008c0df4002300e30008c0734002305470008c1cdc002303550008c08ac002305410008c0e1c023d000f839f8003e0386000f80428003e00ba000f842d8003e0702000c8002c0e0c000b03650002c04c4000b03930002c1d14000b073f0002c0024000b00050007c0e5c001f000f0008c08e40023021f0008c09b4002302330008c08d4002301f90008c1c940023024f0008c0944002302150008c0044002704cf0009c136c002704d30009c0bac002702ef0009c0b940027075d0009c0d84002702cb0009c0e3c002702990009c1ddc0615001181c480046072e00118034800460d9a0011835b80046015a0011802480046003a001183fc80046008200118090800460182001181be8004601c6001180e6800460e6e0011811580046070e0011817880046023e00dc8007c1d14001f01310007c0014001f03970007c0e0c001f03930007c1cfc001f03c90007c15fc001f059f0007c168c001f000f0008c1324002300350008c07e4002300230008c07140023024f0008c09b4002302990008c1e1c0023024d0008c0d84002302250008c0bbc045d000f80348003e0d9a000f835b8003e06da000f80248003e003a000f80208003e0182000f80718003e0b5e000f81a0816aa000b00690002c1b34000b073f0002c1adc000b026b0002c09a4000b02390002c07e4000b05a30002c1324000b00490002c0074000b00410002c0e04000b00c10002c038c000b05af0002c16ac000b02ef0002c0bdc0661000381cd8000e0e7e000383c48000e0746000383c58000e06ca000381cf8000e073a000381cc8000e00060005800880016000a000f806c8003e0ffe000f82a68003e04f205368002c0d94000b00110002c0e5c000b03a30002c0e74000b06cd0002c0e64000b06b70002c0024000b00050007c006c001f00b50007c0104001f00e30007c003c002700130010c16e40043035702df4004e07360013839f8004e0746001383c58004e07320013813c8004e02ae001381218004e0e520013812780872001f06110007c0d5c0c2d000581cd800160e7e000580028003e001e001382dc8004e0b66001382658004e052e00228007c0e6c001f073f0007c0e64001f004d0007c093c001f02430007c1ca4043900058306800160c220005827180016052e00228001c1b34000703930001c1d140007073f0001c0d94000706b70001c0e0c000700030002c0e5c000b00050007c0084001f03810007c0174001f054d0007c14dc001f05570007c14bc001f02430007c1ca4001f004f0007c09b4001f021d0007c085c001f01f90007c004c001f024f0007c083c001f02d30007c003c004b039501b0400860e7e0021800680086025a002181be800860f3a0021806b8008601c600218053800860386002180428216a002701f90009c07cc0951000d81b680036015a000d80248003601a2003c8002c000c000b03970002c0e0c000b06cd0002c1cfc000b06b70002c0024000b00050006c1604001b05bd0006c0f2c001b05b30006c16dc001b000d0009c0e04002700210009c0304002700b90009c170c002703410009c16fc002700e30009c0104002700d70009c02d4002704cb0009c00d4002700230009c0714002701c70009c0df4002702930009c1e1c002700cb0009c1d3c002701d50009c0dfc002703190009c09f40535000d8034800360d9a000d835b80036003a000d8265800360046000d81be800360532000d83ce800360b7e000d806b8038a000b00030002c0e5c000b06cd0002c1d14000b073f0002c1adc000b00050006c0e04001b00210006c0304001b00b90006c0034002702430009c1ca40027026d0009c0874002702170009c07e4002707250009c093c0027020f0009c0e140027000f0009c141c0027003f0009c0eec002703450009c038c002707870009c13f4002701250009c08840027011b0009c0e1c0455000f81c28003e072e000f83a28003e015a000f80248003e0ff2000f80208003e0242000f81be8003e01c6000f80e68003e0e2e000f83c38003e0442000f81158003e070e000f81798003e0f3200c68006c0e5c001b03830006c1cfc001b060d0006c1854001b058b0006c0f54001b060f0006c186c001b03410006c185c001b00e30006c0104001b00d70006c02d4001b04e30006c00d4001b00230006c0714001b01c70006c0df4001b02930006c1e1c001b00cb0006c1d3c001b01d50006c0dfc001b03190006c09f4053500058034800160006000581cb800160d9a000583a2800160e7e0005835b80016003a00058002800360486000d83948003604da000d810e80036042e000d80fc800360e4a000d810780036070a000d81dd8003609ee000d80cc800360f0e000d80278003601c6000d81108003609fa000d8092800360456000d81c38046a000b060d0002c138c000b00230002c0df4000b02990002c1e74000b06170002c035c01c5000383668000e0726000383a28000e0e7e0003835b8000e04d6000381348000e0052000380098000e03f2000380568000e0092000380348000e0082000380b58000e003a000380718000e0702000380608000e0006000582cd800160b66000582df800160b86000581238001605320005817b800160b760005818680016066a000580d4800160d86000581c88059a0007073f0001c090c0007060d0001c185c0007061b0001c0b4c000702990001c0bdc061100018005800060d6a000181d0800060f0a000183c4800060746000183c5800060002000380018001606ca000581cf800160736000581b1800160d5a0005800680016000a000f800780096026200258025804ea001f073f0007c00b4001f00130007c070c01c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7450004c1cfc001303650004c0024001f000f0008c0914002302390008c087c002305850008c1754002305f10008c1794002302330008c08d4002302ef0008c0b94002302ed0008c0bac002302510008c0d840023075d0008c0e3c002302990008c1ddc002302cb01854003e0d9a000f835b8003e0b3e000f82d28003e06ae000f814b8003e0b56) (ReplayFast.packedGroup 1 0xe00060005809880016000a0009801b800260012000f806c8003e0ffe000f8122814d2001303970004c0e4c0013))))
def a22 : List (Nat × Nat) := [(0,0x6082640f802e008803c012005), (1,0x1b706082f81780bb05c02dc13208e04402100fa050024010007603701800b8058028012008003001600a004401e00c), (6,0x10007d03081780a003c010007402800c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1082 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 18, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1082 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<82) : outRef i%2≠0 → outRef i/2<1082 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<82 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<82 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<82 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<82 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<82 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<82 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<82 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<82 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<82 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<82 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<82 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<82 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<82 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<82 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<82 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<82 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 58, newAt (1024+i.val)<82 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1082) : newAt i<82 → wantedMask (newAt i)=get4 s23 i := by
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
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<5711 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 18, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<5711 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<82) : outRef i%2=0 → outRef i/2<5711 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.H1 := by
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
