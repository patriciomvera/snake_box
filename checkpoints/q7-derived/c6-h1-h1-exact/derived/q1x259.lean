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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xb1c5ff17f82ca13e92f34b492a105bc3bd05cc17205c52d14a8011c0e9012c048c1560550527148c51f14000940e8c09703100be03043cc014807d0f383cd045409202440af02c80b102c0149014019b03e80f8063818a062415b054414d05300f103a921600100b500840200078062 else 0x2b9138d4db535d4c292f8298c3bf1ef03c40f0c3e51f543de29909f0296d36c4d713094bdc2dd249c2d80b6c9b00b68926249535b4c212f64b552a426c41751ee417905e0177068419e4c1d2f504c07a304dc135057c89922480851f3c0831f202c918002cb13f04fb0b182ce0b344fe) else (if page < 3 then 0x5e817e06dc1b52f94cd333413614bf014004fc167312cc330344bb40338baa022cbc12ef8bbc2ecd39b4e3d35f4c312fa4b652a81bbc6f0270c6f61bd06f31bc87171b686d71b7ca5e1b6c9b226dc6d91b709b32b986de26d4a5d4db935e4be4511145851514c88a014b052b14c489f else (if page < 4 then 0x4b7d2ae33bc6f91c046ff1bf46fb3530d2c503cd5d1a686e51b9c6e9335c6ea1b90cd81b98d1d1ba0d3d3358609182c60e1820c9c1828d0e1834607326c60c34ecc9a34bc50e142050a342c50d1430d1a4a5525a489c2e80b842e50b90c960b9c2e633442e030c8c31324930f4bf4cd9 else 0x34c0d3134cd2633860d1629a8a6c29a4a6d34894444fe13c24e913964de93684c08cf0273c9c927389cc2728d0026f09b933709bb2704cdf336cda626fccdd370493024bc9353288931366093336fd44820a0c413654da34e887bd50413cd4a6525e4ff93be4e813934dd93644c49300))) else (if page < 8 then (if page < 6 then 0x2e1cd8a2e20b8b362cb8e3634dfa2e24d8c3638dfb2e40d8f37f0e2b51b546c519d4474f153b44e9d3994df536b4c653053554b172c4cb112c40b0e357946b51994464f113984df136a4c613044b912b42c00afe2bf4afc2bb4aef2bb0af051153c34e5d3694c0d2e329fca7e29eca7a else (if page < 7 then 0x3f9cef53f88ef33f784eb13b04f813b44f513bcfb63a74fae3a6cfa93de8f6c0af82bf0b082c10b00eb33ad8f0c3d30f3c3cd818106081833d28e973a54eef3bb4f3d3ce4f383a44ee93c88f140504142050c1443c80f153c44f103b98ee33b840e73b2c0a702a0ebe3a1c05e3980b86 else 0x3d41065419cf4e418c91d248c921247c9203ca4f243c99051223088d424cefe4238efc422d08a21ac87121b486f21b907041a07bf1f010693a990613a9105d1e9502f1c0cf6e3f2cf643fecf683d9cfc64034f693f20ff53d986c61b1c6d21b446ce1b24ff917dc5f817f05fb17e45fa)) else (if page < 9 then 0x2de4b952e4502940acb962e4cb972e78b9440b8b9843250282e71103404d016404101143850144065012438901542d50e03f70ad92b74adb2bdcaf13e90a4e2948a4f29c4a7429b8a7343289d02744f7941ecf723dd90a13dd50763de10b23ddd078427cf744278f3426909ab269c9a6 else (if page < 10 then 0x34e0d2a3494d293f58fdb3f5515d3f4d15a4564fd43f6515b3e10f7e3e011883df1154454cf7f45d5174454118f331ccca3320ce0339d17f323cf2e44d51333c18f053c09166459515e309cc2a30a0ed93b6113c3aa913e44f4bc72f38bcd2f18bcc2f2912a44a50242de0b822df0b7a else 0x3830df837dcdf337d8df537d11f437550bf42f119142f50c3464d0be431119447f10aa46050a9461118042a10ae47e8dbc36b508342091634201160457d08145891eb361cd863614d8440c1035472cd5b355901e4081022408d01d463918a4630d4a3515005401d00445f9009470d17c)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x270893622948871f687211bac60f14dc50f0fa82e906e016e0360e59395911a446d11e447111f44852094475120448920a448d2143940e4f3938e4d39311d84820e473918e45390ce444810e3138b50fe44010fd43fd10147291ff38a0e273890e2638950f247d90e643a10e5439d0e9 else 0x2080814201c7f91fa47331b0c6c01af06aa191c63615ac54913984e313784d4133447911a845910c040e089c23008bcb852ba8a672998a6529814704614ccd4490ba84460b8443d8ae14370a58396ce533928e3538b0e1a3844dfd3780dd436ecd903590d5434d8d053178bed2ca89eb) else (if page < 14 then 0x11a046711b04661194464118c462118445c1160457115445b11504531144450113c44e1120447139c4e4137c4d5133847a11ac45a10b842d10ac43210a8429109c425108841d107041b10c440d102c4101024407101840510103fc0fec3f9103c86721908602170856213884320e8830 else (if page < 15 then 0x18c863818c463018bc62d18b062b18886c41b046bd1aac64818dc548151c5461510543150454014e84e113744dc13a04e513604e0135c4d313484d113584cc132c4ca133c4c8130c4c213044bf12f84ba12e44b512c04af12b84ac12ac47811dc47611ec47511d047311c847111c0469 else 0x58a16235861613583960958115ff52d0872529072457c15eb57995e2577d47757740e651d1475576c05d51cc0151afc6bb1ae86c51b086be1ad46b11ac06ae1aa46a81a9c6a51a8069f1a786951a506901a2c68a1a246871a1868519186451910649190c642190464018fc63e18d4634))) else (if page < 19 then (if page < 17 then 0x297050221ece122c30a8c0e983bb1ed83b42c243b61ec49f40ed49f127b87b81ebc3b30eb83ac03e40f601f806a018402b00a402200643a2012c06b00ec03600b001737f965154e964e36f55325929649368152e54b56453649641590151d547163c34e5514544cd185439632342162d else (if page < 18 then 0x44250f443ad0d5414104e40f903c3e68f963e50f8b3e24f883e1cee53b88f8a3bc4e9939d0d133670d12366ce0f3800dff1f58bec369cbea3650dc636ac7233694d97364c53534f853434f0d3a0f9cd1b3464d0f2f002ee016c010181492c2c1860424acae5180c9292b8c5052a14503 else 0x30c146e46b561d46b11e946ad1e8484120c427517342711fd426d1fb47e507141cd1ef41c91ea416113b44e905940e91ed47911e047191c43e7d1383e18f8f3e38f8d3e30c452f50e5d2e950014294ffd4410fff42910f93ff90a343e0fd243b8fd041f90df41f50de3e40fa2416cf9b)) else (if page < 20 then 0x18a46cc38ec4151b2ca781be062011184182c486fa061c41710906c81884a7d1b28e3c38e8b0f39047221bf04111048452109842110684282ffc42c38f86fe2c509cb29f082730a50bb43b412d2e7d10d3e8cae91bb8bd05528e5c00190a651bcb8144642ed1bd4a612c34e842a28b0a else (if page < 21 then 0x4b811b04a8e4b04a402510cc2ea017cb7f2dd8b7e2e004452dd487010587bb26a802813c001f1050b772dcc1262dd03f026a011d10bc53913cc3ec0070f85189c1281b3ce320fe0ff739003f71004e3f04ac4f110643f113c812710203f20fd03ed0fcc1311abc1211ee8b15117c63c else 0x1657048811a00743a5008c12504606d004649c7159092a048012404d062e0ef862a0fb863300904f7273470013d801a)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x3a407280e401c60388070800581a50264026401e810c01fc03f007c01e701d803a807300de01ac035006800ca0184001405f00b804c202d805a00b2007e01f803e007a00f001d803a007200e001b8036006a00cc018002c005600a401100018027006c00d0019002e005000980120022004000700060015 else (if page < 2 then 0x2be0574044872e0e2c1c5038906a20c9818282f205e20bbc17702ed013f0b7000dc2c402630b0c00bc2850007064400a4039801d05d0016419e81c701620124191827a04e409c0136026204b4036c12402440484135c080823a046808b8116021a02060830105020603f407e00fb01f203d807900f001da else 0x13d027984f209e213c027704ea09d21388045407c817102f224f849b012302760c2417e88ac114803ac090889a112c05ac0d98868108420c041708221020201040108000ffc1fd016887ee0fc81f883ef07d20fa01f383e603550ef81dd83ba07720ee01db83b6076a0ed01d983af075c0eb01d303a501c3)) else (if page < 5 then (if page < 4 then 0x29a018c008815301da0cb46d00d9a1b3036586ca0d90043a09441b4837f19e0037403880a118cc31506230c40005630286040c06043230100a280250a1606545a80b0e045a08a400b802300ba00e403a8033021629b05350a6814cc28800d38a0a141028185020a02002600840278311009601ac4f709ec else 0x2da0034194814b020a0cbc827003102a201040ad808500a600d41828167018e3fb87d90fb01f5c3eb07bb0f741ed83da87b40f661ec83d887b00f5e1eac3d480528f2e1e443c8078f0ea21cd439307250e461c8802cc7000dfc1bf037d00ab8df0007602f46f7028f066e37a80f48de21bb8010c6ed0dd8) else (if page < 6 then 0x3065308a5c14b4295452a0a5300a327d04f989f213e227b84e689cb1390271c4e309c51388009a032404b80ab26b04d509a9135026144c1898012ee24b0495892a02eb24a40db49220225244845208a311442284444087d10f821ec024c878009521c04350000800f0012049c09b80f3212c42488460061 else 0x2f405e28bc417862f085e00bbf17582e9c5d28ba417462e88007cb9f006502365c68b8117002dfc5bf0b7d16ee2dd85ba8b7416e62da05ae8b4c16942cb8053cb16162a2c505890b0f161a2c285848b06160a2bfc088c09995d201de03d4ae515c62b780c94a8a15102a145410a7d14f829e0084c00c8169))) else (if page < 10 then (if page < 8 then 0x365c6cb0d941b26015e05dc11e9b0436046c00d7f1afc03da016c10d80bf350469f0d3c1a74348468f0d1c1a36346468a0d131a2434446880d0f1a1a34306850d0901ef04fe6348c5d18b8316c62d0c5918b031246240c46188a31106218c30030d30a45f60beb17d42fa45f40be717ae2f585ea0bd317a4 else (if page < 9 then 0x39dc73b0e751ce839cc7388e6e1cd439a47338e641cbe397872e807e819901fe72e0e4b00ad39087208e401c7e38f871e8e3c1c7638e871c809c830338c812b41a39c4604f605041899c36383c7028e001bfe02c26f9011b9b8e370c6e10dc01b7c04ba6db0da81b4e36946d20da11b3a36706cd8d9a1b32 else 0x3e387c68f8c1f16062e05fc18a83273e280b4c0339f1205d27c40f871f0c3e140a0cf6b1ec23cdc0ce404e81fd060e011cf0e1e123c0477d0ef91dee3bc47780eee1dd63b9c7728ee21dbc02c6031402281cd3aa47510ea11d3e3a6474c0e961d263a3c7470e8c1d123a147420e7d1cf839ec73d0e791cf0)) else (if page < 12 then (if page < 11 then 0x415482a1050209c412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d00b781df403c8008fff1ffc3ff47fc0ff71fe83fcc7f90ff11fa43f407e78fce1f9a3f107e18fc21f823e9c7d30fa51f463e887d08fa01f3e3e787ce8f9c1f363e687cb0f941f2603467c800be9f1e else 0x46888b9917222e245c08b7916e01eb453c8a7114d2298452c8a5113b227444e489c1137226c04b688c910d2212441087c90f821e843b887690eb21be437886d90da21b2435c86a90bb214c429485210a3213a427084d909a025f41fc83f107d00c1005a83a107320e441c40a3505b20b4416482c105720ac) else (if page < 13 then 0x5880b0f961d2c38586caac15572aac5550aa915502a9a5528aa395432a7e54eca9b95332a4c542ca7594e428de51b8908120e241a48308ff11fd23f647e48f811ef23da47b08f511e923d0479c8f311e423c647848f011c9238c47108e111b6236646c48d811ae235a46b08d591aa235246a08d311a52346 else 0x275))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xd043410d043410d040d501940ed0d04341030834109d41b003f81400d040d707c80620d0434104cc341031416b030c05e09982550408136007c035042c0d601b8132035013801a82cb039c06600300e003600c606c80640d041810364000031c0fd052013e00e414701a00260034149 else 0x8bc2310d040b50d0418e0510341063c0fb02a83410d043410d043410d040ee01583410d043410d043410d043410d0416a04bc2560d042cc07c010a0d043410d04341044805f07ec22c05a03410d0411d05e00ec0d042690d0403605a414c05383410d043410d0407d0d041340d04341) else (if page < 3 then 0x9e82810d040b307e83410d040b40aa413f029818004c0341095c21301fc07e04d4341043434103f013706780ff04f03410d040e10d0421a01c034102bc221051434106443410d043410d04341051834102c00a90d0434106bc3410d040b60d043410d04341034c3410d0413b012c051 else (if page < 4 then 0xd042680d043410d043410d0434107701f30be010500c03410d043410aa03410d043410d043410d043410d042540d04341018034102003410d043410d043410d0434102943410d043410d0434103340380a0c3410d043410d042300d040de0d043410d043410d043410d0434105fc341 else 0x76c341086c3410d043400d043410d043410d043410d0434101b00230b4020b0bac3410d043410d040f20d043410d043410d043410d043410d041f90d0434108443410d043410d040db0d040da0d0415806483410d040f307c40e30d0434106083410d043410d043410d043410d04341))) else (if page < 8 then (if page < 6 then 0xd040ad0d043410d043410d043410d0434105702730d043410d043410d043410d043410d0434109d80990d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d0434104202c60d043410d0434109b8341 else (if page < 7 then 0x3c03410d043410d043410d043410d0415a0d040f10d043410d043410d043410d043410d040900d043410d043410d0434108743410d043410d040610d0426a041c3410d0434104e80fa0d0413d09e018a01743410d043410d0434109ec27908640c40d041cc0d040ae099c1310880341 else 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341)) else (if page < 9 then 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341 else (if page < 10 then 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d0434101483410d043410d043410d043410d043410d043410d043410d043410d043410d043410d0421e0d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341 else 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341037c3410d043410d04341)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341 else 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341) else (if page < 14 then 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341 else (if page < 15 then 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341 else 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341))) else (if page < 19 then (if page < 17 then 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341 else (if page < 18 then 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341 else 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341)) else (if page < 20 then 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341 else (if page < 21 then 0xd043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341 else 0x3410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d043410d04341)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x8403e019008e1010807c03b0404201f00ec201f00e8046100f80740331f08ec7c2331f088c7813c03e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e01600747813c05e01f007c0340160074742331d088c7013803c010007403401400647013805c01e008003a01a00a47013805c01e008003a01a00647013805c01e008003a0140065d00e805401bd00d805401b6c07601f00ddb01d8074037d807c03a01bc205901080663009801c008003201600a00223009802c00e004001900b00523009802c00e004001900a0022c80e4032009b201900a8026c806402e0098403e01900bc5812c05600f006002e0120035701b805c00f5c03e01900bee01f00c805e2009002800c004001100700322009002800c004001100700222009002800c004001100600228804401a009a201100780271008803c0130804401e009c402200f006c3811c04e017007801e00a0034f017807c01f3c05e00f005cf00f803c0173c05e011007cf00f804401f7807c02200fba04d00e8036680b402200d9a01d0088036d00e804401b3405a00d005f402200d005c24207080440120050010004801800924032011004c9008802400b48044012005c8044012005c8044012007,0xea80e7b0e4d0e1f0df20dc50daf0d990d830d1f0cbb0c570bf30b8f0b790b630aff0a9b0a3709d309a50979094b091d08f008c2085e07fa07960768073a070c06df067b064d061f05f2058e052a04c60498046a043d041003e3037f0351032302f502c70299026c023e021001e201b50187015b014500e100b300850058002c0000) else (0xbb03d80f40773709acdc25f37096cdc23f3708eff03b80fc06f3603b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d807c03801b809802d6e07701b805edc0ee037013db80dc04e017b703b80fc06f6e07701b80cedc0ee03901bcd425f35096cd423f3508ef102080c4023c4082031016c101880b4023c406202f008f102080c405f0406202f008f101880bc05b0406202f016cbc25b2f08fcbc23b2f08ccbc223c40de031017cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b815c06e01f00bc0540260076f017809c01f780ac04e00f96847e5a11d9602b007803001680a804800c9602b00d803c01800b40540249602b00d803c01800b405400c9602b00d803c01800b404800cc405a02b006eb01d80bc057d80bc05a02bce037013801f380dc05e027dc05e027003e701b80a404f84042019008e1020808403b0404201d008e101080740330404201d00cc201d00c80470808403e0118202100f80470808403e019,0xcc00c910c7b0c650c4f0c390c230bf50b910b2d0ac90a650a360a0709d809a9097a094b0935091f090908f308c508970869083b080d07df07b10783076d07570741072b071506e70683061f05bb055704f304c504980482046c040803a4034002dc02af02810254022601f801cb019d016f0141011300e500b7008a005c002e0000)) else (if page < 3 then (0x5380dc05e028013c09404600753819c06e02f014009e0460076781bc09e00fde05f027803f3c0be04f023e781bc0a204fcf02f814409f4d096d3423b4c06601b00b805002681280194c06601b00b80500268110019b409a045006db0278134097840b2051024e90248114013a40b2049022c9023811401364092047022e7027811c00f8a06502a8117140ca04d022e2815409a045c502a812408b4109bd0426b41096d0423f4108ed0423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f807803001050018008002080f807003001050018008002080f0070030010608204082021fe03f017807ff01b80bc03ffc07e03b00fff01f80ec06ff80ec06e01ffc076037017ff02080fc05f0407e02f00fc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bcec25f3b096cec23b3a03d00f807803b01900a80353a05d01e807c03c01d80c80353a05d01e807c03c01d80a80357607b01d806eec0f603b015dd80ec05601bf603b015806eec07e03b00ddd80fc07602b,0xd5f0cfb0c970c680c3a0c0b0bdc0bad0b970b810b1d0ab90a8b0a5d0a2f0a0109d309a509770949091a08eb08bc088d08770861084b0835081f080907f3078f072b06c7066305ff059b0537050804da04ad047f0451042403f703c9039b036d033f031102e302b502870271025b024501e1017d011900ea00bb008c005e002f0000) else (if page < 4 then (0x16108cd842236007002000c205e02e01600a16007001840bc05c02c01400416007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c01400410206102f81770817c0ba059af854e040fe06102fd781bc07e02f81680ac04e00f7f02f813c03ffc0be05700fff02f816c03ffc0be05b027ff030817c03f840be04f00fff030817c09f840be05700fff030817c0af840be05b00fff030817c0b7840be05b027fd02e813403bf40ba05500efd030817403b840ba04d00efd030817409b840ba05500efd03081740abf40ba05b00edd02d813403bf40ba05b026e102e816c03bf40c205d02de102e816c09b020790308167c81840b2019c20590248067081640aa019f206102c8157c81640ae019c205902b8067c81840b2057a9843ea6109a9840f881840a2011c205102480478814409a011c20510268047881840a204de205102780470814409e011e2061028813e8813c092011e205102781270814409e049c205102781369e11fa78477f81bc0be04f,0xc3d0c270c110bad0b490ae50a810a1d09b9098a095c0946091708b308850857082907fb07cd079f07710743071506e706b9068b065d062f060105d305a505770549051b04ed04bf049104630435040603d803aa037c034e032002f202c402ae029802820254022601f801ca019c016e0140011200e400b60088005a0044002e0000) else (0x7903a81a40b3e40ee06902cf903b81d40b377084c081fc0f2077bb03d80fc07803b81c80cc056fe07702b80dff81dc0ce037f207702b80dff81e40ee037fe07903b815ee2161b88536e2141b884dee2135b884bee212db88476e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3881bc0d2051fe06f02780bf7819c09e02ffe06f033813f881bc09e02ffe07103780bff81c40de04fe206f033813ff81c40de067e206f03580bf881bc0d604ffe07103781afe81b409a02de206d02680b7e81c40da02dfa0710368137881b40ca02dfa0710368197881b40d602dfa07103681aed2163b403a00f00690330190090028f20710348127c81c40d2065f2071034819ece137b303980ec06e034019c08c026b1854ec6145b1843ec6109b0853ec2141b084dec2135b084bec212db0847ec211d,0xb3f0b110ae30ab50a9f0a700a0c09de09b0098209540926091008fa08e408ce08b808a2088c0876081207ae074a06e60682061e05f005c2059405660538050a04dc04ae04800452042403f603c8039a036c033e031002e202b402860270020c01de01b00182016c010800f200dc00c600b0009a0084006e00580042002c00160000)))) else (if page < 8 then (if page < 6 then (0x8103c8184083020790388186040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81840830207f0388186040fe079030c081fc0f20718103f81f40830207f03e8186040fe07d038c081fc0fa079bf85f6fe179bf85c6fe161bf8506fe13bbf84defe135bf84befe12dbf847efe11dbf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03efe077037817efa179be85c6fa161be8506fa135be84befa12dbe847efa11dbe8466fa111be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfe07b02d80eff81ec0d603bfa07b02d80eff81f40f603bbc8586f2141bc84d6f212dbc8476f2119bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038,0xbcc0b9d0b6e0b3f0b100ae10ab20a830a540a2509f609c709980969093a090b08dc08c608b0089a0884086e08580842082c0816080007ea07d40770070c06a8064405e0057c054e05380522050c04f604e004ca04b4049e04880472045c03f80394033002cc029e02700242021401fe01e801d201bc01a60190012c00c800640000) else (if page < 7 then (0x36c17609f04ddd827c13608bdb05d82741377609d04d822eec13e09d04ddc028013209604a0220031b00a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6b82dc13e097b704f825c10fae0b704c825edc132097043db827c132097f106882c4123820b10508247401400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208e0440043401600a00488230110010b10488234113620910478226c412208f046ef833c13e08fb1057824411f4209f048823f3813c090047822810c00ece057024011e08a043003b3815c09e047822810c00ecf057827c11f9e0af047821f3c13e08f043e782bc11e08bcf04f823c1179e0af048823f3c13e091047d7827c12208faf048823c10f5e091047822f7419a09d046d882b412208dac04e024011a08a042003330138090046822810800ccc056024011a08a04200333015809c046822810800ccd056827411b9a0ad04882373413a091046d6827412208dcd05682341175a09d046822f3412208d045e502a813408e046022c015b20c904c8227201500900448218108008c80540260112086042002324152091044d48244112087c6053025811c088043801a4411a089042c081c40c2041,0xf1a0eeb0ebc0e8d0e5e0e2f0dd90d830d2d0cd70c810c2b0bfc0bcd0b9e0b6f0b400b110ae20a8c0a3609e0098a0934090508d608a708780849081a07c4076e071806e906ba068b065c062d05fe05cf05a005710542051304e4048e043803e2038c035d032e02ff02d002a10272024301ed01be0168011200e300b4005e002f0000) else (0x1de0af053823fbc15e0ab053f782c415e0a7b1057829c11f620af055829ef01600ad055029011802cec05e02c015a0aa05200b3b01780b005682a811802cec05e02b41540a404600b3b01780b0056829011802ced05882b411b620ad0528236c415a0ab046d882b41560a5ea05702b01560a204500aba81740ac055828811402aeb05d82bc157760af055822fac1760ad055dd82b415608beb05782b4157760af05682aee01600a90530290110028e805c02c01520a605200a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028f707382dc14f7e0b7057829f9815c0a8053828810c026e605b02a014e0a2043009b9c16e0af053db82bc14e087e705b82a414f6e0a9053821edc15e0a9053f202b01500a50510210049010708304143c00a104f0270130090010708304142091e10608284133820a104c8247841820a104ef0828413a091c10508274123820a104e8267841820a104fe0828413e091c1050827c133820a104f82768413e09d048df028013e09a04b023803dbc0a004f826812c08e00f6f02f814009f04d025803dbc0be050027c13408e00f6f02f814009f04b023803dbc0be04f826812c08e00f6082f414209dbc050027413409404600737014009d04d025011801cdc05e028013a09a04a0073701780a004e826811801cdc05e02741340940460073701780a004e825011801c,0x10050fd60fa70f780f490f1a0ec40e6e0e180dc20d6c0d3d0d0e0cdf0cb00c5a0c040bd50ba60b770b480b190aea0a940a3e09e80992093c090d08de08880832080307d407a50776074706f106c1066b063c060d05de05af05800551052204f304c404950466043703e1038b033502df02890233020401ae0158010200ac00560000))) else (if page < 9 then (0x10006082f01700b00500102020c10508107041620a1020c041820b1050c041820b9050e082e4162041c105e8284083820bd0588106020c105f81070417e0a1020c041820bf050e082fc16204180830417e0b1c105f82c4143820bf05e8106020c105f82f7fc17e0af04fff82fc16e09fbf05b82bc13f7e0bb057827ffc17e0bb05bdf82ec16e09fff06082fc13f820bf057827ffc1820bf05be082fc16e09fc105f82dc15f820bf05d82dfe817c0bc05d82c815409abe05e02ec1640aa04d00ebe817c0bc05d82c813403afa05f02ec1640aa04d00ebec1760ab01ddd82ac13603bf605f02e016e0b2053025af81700b7059029812c036f605f02e016e0b204b00dbd81700b7059029812c036f705b825c06fee0b705380dedc14e09701bdf82dc14e0378083c41820b1c005882b81580a804800c3c01620ae05602a0120030f106082c4123e20c105882a7041620a9048f882c415a091f106082c415b820b10568247041620ad054f882c415e091f106082c415f820b10578247041620af054f882c415e0adb105782b4123820b105782b7b817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02e,0xe390de20db20d830d530d230cf40cc50c960c660c370c070bd80ba80b790b4a0b1a0aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508e60890083a07e4078e075f073006da0684062e05d805a9057a054b051c04ec04960440041103e203b303840355032602f702c80299026a023b020c01dd01ae0158010200ac00560000) else (if page < 10 then (0xfa06f03701b60ca04d016be01c00d906b0350190058e006c83581a80c804c0163e01c00d906b0350130058f906c8324133f20e106c8267841b20c904cfc83841b20c9d906a8324133f20d906a8327841b20d5064ec835c192099e106c835c133c20d906b8327c41c20d1048f88344192091e10688334123e20e1068833f4419e0c9048f8834419e0c9e1068833c193a20cf0668247c41a20cf066f0834419e0cdd10678334193fe0ef06f833fb81a00cf065031811c04eee06f034019e0ca047013bb81bc0cf065031811c04ecf063823c09fbe0cf063813ff41da0dd066f603701a00cd0650230099ba0cd0628237b41ba0cd062f6834419a0c5eb067832c117b60cf065822f3c19a0cb045f5833c19a0cbdb0678334197f20e906c8327a01b00c90630310110048e806c03401920c60440123a01b00d00648310110048e90648314113b20c906282274419e0c9063e7832418e087e7067832418fae0cf064831f3418a085022f2833418a045d5066831408b920c50428117941920c5022e6832418a045e5066832418baa0cd0648316000c105f02f01700b00506082f81780b805802800810006082f81780b80580102000c105f02f01700a00204001820be05c02c0140040,0xe340dde0d880d320cdc0cad0c7e0c4f0c200bf10bc20b930b640b350b060ad70aa80a790a4a0a1b09ec09bd098e095f0930090108d2087c082607d007a10772074306ed06be068f06600631060205d305a40575054604f0049a0444041503e603b703880359032a02fb02cc029d026e023f021001e101b2015b010500ae00570000) else (0x1f80f807a83c81c80d403a4001e20ee07603a01a00708003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c2020f107783a7c01de0ea073033815c06eff077833c15fde0e706782bffc1de0e7067f783ac19e0afff07783ac15ffe0ef075833fc41de0cf057ff83c41de0afff07883bc19ffe0f107783aff41da0cd056fe83b41ca0cdf1076833415bfa0f10768337c41da0e5066f683ac19a0adfd07683ac15bfa0f107683afe81dc0ec075832815406af807483981c80c805401a3e41d20c9054f883a41920a9f907883a4193d20e506482a7e41d20e5064f883a41ca0c9e90738324153f20e90738327e41e20e9073c001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00307083641a20a1e106f836414301070837c1bbfc0e006f83681ac0ce02f70037c1b40d606702780bdfe0df067827ffc1be0d704fff837c1b609fff070837c13fc20df067827ffc1c20df067f0837c1ae0cfe106f836c19ff80e006e83681a80cc02e7003741b40d406602700b9fa0dd0668277f41ba0d504ef0837419a09dfd070837419bfa0dd06d8277f41c20dd06df083741b60cd,0xe890e330ddc0d850d2f0cd80c810c2a0bfa0ba40b750b460b170ae80ab90a8a0a5b0a2c09fd09ce099f09700941091208e308b408850856080007aa077b074c071d06ee06bf069006610632060305ac055504fe04a704780449041903c3036d033e030f02e002b102820253022401f5019f0149011a00eb00bc008d005e002f0000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x15e02fad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e440231e00f8d006c48026020fe07e03e01e00e00404041fc0fc07803801800808083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083f41f20c18083f41f20f18083fc1c20c18083fc1e20c18083fc1f20c18083fc1f20f18083fc1fa0c18083fc1fa0f98003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fa020ff07b837e020ff07d83be000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807c8083f41f60edfe07e03ec1e40ea06d01ebf01f60f2075036817407aff07d836c177fe0fb07582eff41f60db05dfe83ec1d60bbff07e83ec177fe0fd07d836ffc1fa0fb075c001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20f707482e7e41ee0f5074ff83dc1ae0b7ff07b839c16ff20f706b82dfe41ee0e705bff83e41ee0b7,0xd3d0d280d130cfe0ce90cd40cbf0caa0c950c800c6b0c560c410c2c0c170c020bab0b540b240af40ac40a940a640a340a0409d409a409740944091408e4088d083607df07880732070206d2067b062405cd0577052004f0049a0444041503e603b703880359032a02fb02a4024d01f701a00149011a00eb00bc008d005e002f0000) else (0x1800a80498100051740a804980e80516c0a804980d80515c0a804980b8051580a804980b005150093014008ff813c09303f007bf013c09303e007be013c09303c007b8013c093030007ab013c093016007aa013c093014007aa013809301400727813809300f0073f813009303f0063f013009303e0063e013009303c0063c01300930380063801300930300062b81300930170062b01300930160062a013009301400627813009300f00627013009300e00633015009002600a0021500a304800a00215009304800a00219e0c5060813c08a041cf06282ec09e04501de7831416e04f02280df3c1820b7027810406f8a0c105b8114082037cf05d82dc09e03b01bee836fcf06773c09dc5062714089c1060704081bb05d6ec075b705b6dc06d01040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7a40d3c2061df02fee8177640b3a2051cb025e3811efc07f62031,0xaa10a650a2909ed09b109750946090a08ce08920856081a07de07a20766072a06ee06b20676063a05fe05c20586054a050e04c50489044d040403bb0372032902e002970281026b0255023f0229021301fd01e701d101bb01a5018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 14 then (0x1f80ac04c01f0058018f805602600f002c00c7982b013002c00c5602600e602c00c7802b013007001600638015809803000b00319c0ac04c0138058018cc056026009802c00c6402b01300480160062b815809801700b0031fc0a804c01f8050018fc05402600f802800c7c02a01300780140063cc1500980140062a01300730140063c015009803800a0031c00a804c0180050018ce054026009c02800c6602a013004c01400632015009802400a00315c0a804c00b8050018ac054026005802800c7f028c13007e00c7e028c13007c00c7c028c13007800c78028c13007000c70028c13006000c57028c13002e00c56028c13002c00c54028c13002800c7f027813007e00f0063f013c09803e0078031f009e04c01e003c018f304f026003c0189e04c01cc03c018f004f02600e001e00c70027813006000f00633813c09802700780319009e04c012003c018ae04f026005c01e00c56027813002c00f0062a013c09801400780314609e04c0078031fc09c04c01f8038018f804e02600f001c00c79827013001c00c78027013007000e00638013809803000700319c09c04c0138038018cc04e026009801c00c64027013004800e0062b813809801700700315809c04c00b0038018a804e026005001c00c51827013001c00c7f02a012607e0147e02a012607c0147c02a012607801454024c0e6028f0054024c0e0028e0054024c0c0028ce054024c09c028cc054024c098028c8054024c090028,0x10e11098104f10130fd70f8e0f450efc0eb30e6a0e210dd80d8f0d460d0a0cce0c850c3c0bf30baa0b610b180acf0a930a570a1b09df09a30967092b08ef08a6085d081407d8079c0753070a06c10678062f05e6059d0561051804cf0493044a040103b8036f032602dd0294024b020f01d30197015b012c00f000b40078003c0000) else (if page < 15 then (0x7c02a013c078014007bcc15009e014007aa013c073014007bc015009e03800a003dc00a804f018005001ece054027809c02800f6602a013c04c014007b2015009e02400a003d580a804f00b005001efe05182780fc01efc05182780f801ef805182780f001ee005182780c001eac051827805801ea8051827805001efe04f02700fc01e00e7e027813807c00f0073e013c09c03c0078039e009e04e01c003c01ce004f02700c001e00e66027813804c00f00732013c09c02400780395009e04e00a003c01cfe07e02600fc07c00c7f03e013007e03c0063f01f009803e01e0031fc0f304c01f8031f80f304c01f0031f809803e01cc031f00f304c01e0031f009803c01cc031fc0f004c01f80e0018fc07802600f807000c7c03c01300780380063cc1e00980380063f81c009803f0180031f80e004c01f00c0018f807002600f006000c79838013006000c7803801300700300063f819c09803f0138031f80ce04c01f009c018f806702600f004e00c78033813007002700638019c0980300138031fc0cc04c01f8098018fc06602600f804c00c7003301300600260063f819009803f0120031f80c804c01f0090018f806402600f004800c7803201300700240063801900980300120031fc0ae04c01f805c018fc05702600f802e00c7c02b81300780170063cc15c0980170062b81300730170063c015c09803800b8031c00ae04c018005c018ce057026009c02e00c6602b813004c01700632015c09802400b8031fc0ac04c01f8058018,0x1163111a10de10a2105910100fc70f7e0f350eec0eb00e740e380dfc0dc00d840d3b0cf20ca90c600c170bce0b850b3c0af30aaa0a610a2509e909ad0971093508ec08a3085a081e07d5078c0743070706be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01f201b6016d012400db009200490000) else (0xd34687d0c673cb8649c90635c68621c4060dc185f9bf05e5bc85cf114c500a80145ce2dc888e22051008adc1696d21646c815f6be15a6b41556aa14fc417550a83050228015500a56207a7c207a7c52b81810c006a54205810108004fe07e02780fc07c00f7f03e013c07e03c007bf01f009e03e01e003dfc0f304f01f803df80f304f01f003df00f304f01e003df009e03c01cc03dfc0f004f01f80e001efc07802780f807000f7c03c013c078038007bf81c009e03f018003df80e004f01f00c001ef807002780f006000f78038013c070030007bf819c09e03f013803df80ce04f01f009c01ef806702780f004e00f7f033013c07e026007bf019809e03e013003dc00cc04f018009801efe06402780fc04800f7e032013c07c024007be019009e03c012003de00c804f01c009001ee006402780c004800f67032013c04e024007bf815809e03f00b003df80ac04f01f005801ef805602780f002c00f7982b013c02c00f5602780e602c00f7802b013c070016007b8015809e03000b003d9c0ac04f013805801ecc056027809802c00f6402b013c048016007bf815009e03f00a003df80a804f01f005001e,0xd680d500d380d200d080cf00cd80cc00ca80c830c5f0c3a0c160bfe0be60bce0bb60b9e0b790b610b3d0b180b000ae80ac40aac0a880a3f09f609ad0971093508f908bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277023b01ff01b6016d012400db009200490000)))) else (if page < 19 then (if page < 17 then (0xf203901bf203700cf2037014fa81d6f407b720399a01d00780380190090029d402bd404b28057a80f7900af2025ea033cc02bc80cfb01b80ce9404b9405a025aa01d00ad500c8057a01900ad600f005ec01e00b8e017003c7004801fc0120078a009002ca009002d4012005d00480164c0270a005b003c600598016c00bc00b3903c80e5d58e87d08e5a26be8472f9a81d406ae5c719133f2e38df2c38cccc0e603371a38289978c1c0c4cbc60e0b3203900c9c10de3c08ddfbc0db625bddc6d912deee36dcb40da02d6da362895f6c1b0c4af2b03580adb10d5e255d846af9501a8054d5c69b,0x734071306f306d306be06a90694063d06290615060205ee05db05c805b405a1058e056e05590538051704f604d704b70498047704560438041703f703d803ba03a50390037f036c035a03490339031502fd02d802c0029c0277025f0247022301fe01d901c1019d0185016d01480123010b00e700c2009d00790054003c00180000) else (if page < 18 then (0x7a82f7d41737a0b9bb05b82cf941520a5ad0548296ac1474e0a3d504e8257541320959d04c8256cc1273609397049ca824eac11a08b9b046822e8c1272608b93043c98217e81d40abf40ea065f207502af903a8197e81e40ebdc0e7d40e79c08e027ee067023f7037819f4819c08fb40d2065eb035f3819ec407203501980c8022d6067d6065ce065be05b00dfb02f816ee816c037ec0ba05bbe05d02dd902b805fb81640af7c0b2057ea05d02add02a8116a407202d01580a8012a303180cc056024011c00d4403201500980480228013e80f403bf407a02dfa04101ec101e8076080f405bf407a03bf407601df407602d8203d01df901c8067c810407304072019,0x80f07fa07e507d007ae078c076a07550740071e06fc06da06c506b0069b068606640642062d0618060305ee05cd05ac058b056a054905350521050004df04be049d047c04670452040803f403e003cc03ab038a036903480327030602e502c402a30282023801e1018a016901480127010600e500c400a400840063004200210000) else (0x71409a049e7070036dfc0f807b83c81cc0d6ce465dfd07a8357f41ea0e5f907a8357e41ea0e5fd07c83d7d41e7f60eb055fd83ac197de0eb055fd83bc1d7da0eb055fd83b41d7de0ed075f3831c14fde0e7053fb83bc1cfd20e7053f783a41cfca0c5052fa839418bda0e5062f4839414be40ea0730390145d60e7eb072f38397ec1be0dbfb06e836f5418a095f506a8317c81b40d606a024bcc127b6093d7049ea824fa81b40cc0658228095cc0d6064031c10c046e406a03301900c50427203501980c50420113f417a09dfd05e82b6f415a09dfd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe4172099f906082e704172099c105c82a7e41720b7b905b82a7041720b7f405e02e01640a404a7a8257d414b4a095,0x90708e408c108780860083e081c07fa07d807b607a1077f075d073b071906f706d506b30691066f064d062b060905e705c505a3058105450530051b050604e404c204a0047e0442042d0418040303ee03a5035c031302ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa0088003f002a00150000))) else (if page < 20 then (0x1e20b805682a413c08803c012005001edb838413e09a04b023803d0007e83d01e20dc05e02b40f9b708003040e004001600a003c018db837813e09a04b023803d7e0bc01fc0f407903b01d00c205d01f00e2000fe07a03b01840bc05802800f8041820b104f01c005802800f6082c413007001600a0031820b104f026005802800f0062fc07f03d01d80e206f02f00fac006102f01700b00500106dc2020ff070030417c09f04d02580c002800f006002200fe006082c414206001600a003c018fc06082f813e09a04b02380fc07c0270078031fe0cf05f027c134096047007bf01820b104f01f005802800f5e00f207603a01c40b0038e105f027c134096047007a000ff07e83d01b80bc05d81f2000fd07a037019a0bc05681f2fc07f03d01d80dc05e01f4001fa0f4078837019a0bc03e5880fe072037819009e022b001e40e206102f01600a0020f0066030414207002e807803a018cc06082a014209f02e80a003a018c1054028413e0600140063c01820a1038018003c018f006403041420700240078031f80c105882840f80700140078031f80f006082840f807000f0063b81da0e8073833c19a0c9047022009c0488003f41e80e607203701820bb05081f80f801e00c4001fa0f4076037017607cb002000c205e02c01400417e04001fc0f407602f00fae008003881b00d00500185e010007903b01a00b0038b401c00d20660320120051d00d8066832418c0880246dc17e0afdb82fc1735808002080f007603801800bc05a0240100033760c1020edc1820bfde05f028013e09a04b6082ec08203bfe04001fc0f406e02f010407c03c01c00c0041b70628117ab89ce8812408a043021204022009002800c004e702f415bc40db70830417c0bc05c02c0081c20de06e03601a00c1bf03f80fe07d03901c40cc06402f01680a803e01d80dc044012fe07002000fe07d03701840bc05c02800ec06e020bf03f810007f03e81b80bc03b01bdf81fc08003f81d80e206102780fb981ac0ce063821b9c07901cf380fa03d,0x173916bc166516011590153914ae143113db1385132212be126711a8113810a1103e0fdb0f840f2e0eca0e660e0f0dab0d540cf00c800c100bba0b640b010a910a2e09a408ff08a8085107fa07a3074c06f5069f067c065905c2059f057c05330504046d044a043203f603ac03890373031d02d40208016400f30082004600230000) else (if page < 21 then (0x10007f83f41e80bb05602000f806102f0140078030016809004000c8003241780bb05b82b81580a904c01f00ec07103081780a003e01e00ec07003201800b804802000c00500190007a03701780bb05702b013008003e01d80bc03e01e00c005c02400c0032000ff07d03c81dc0d406782f816e09203f4d42020c105d82a013007602f00f807803b01800b405002400c0032020c1054026011c07603a81840bc056028012007c03c01800b805a0280100070030009002edc1c00cf0540278130090047021008002e01600a0040018fa07503901840ba05902b0120030012cf064829812c08e044021c00d0006082f81760b805782a408100070830417c0bb05c0274081c20c105f02ec1700af0548103841820be05e02e015e0ad0206dc2000a804c010005c02c01400636e1000708304132040f106482e015a0a904400a36e0e104f026008002c0140078031bb0bf04b810007f03b01b807c030017809b6e0af05682a411c02ef206a033c1920a9051027c12c0920470078012005b804f82741320960440062020e104f826012c08e027010005801e008802400bc00c105f02ec17009f04c825811c088030010005802800f0062000e106082f81780b804f8102000c105f02ec17009f04c81020209e04c018008003b01800b404801e00c0032000e106082f81760b804c8102020da06082f817009f04e026412c09204702200c001e00e00630417c0b705782a815208e01747007802000e806802800c80838417c0b804f826412c08e0440078031b705c0278138088042012008002c0140078039820b804e826412c08800c6082f81760b804f8270132096047022008002c01400780380188083d017009f04e02580f80400160078038011007802400be40df06a033c13e0928083f41f60f207203241820bb05c02dc1520a204f825811c08801d80a003d4c08003e81e809e04e82600f8050022007803000cdd06d82f817609f04b023803df80fb077837c0f50006082f81780b8050827c13804001700a0038018db83e815409f04ec001fa0fa07a03b017607c80030417c0bc05c027c08002c0140070031f80a104f81f008001c00c4001fa0fa07a037017607ca604001f40f406082f016209803e014008802c01400600196e0a004e826412c08800c4001e80b804f02600f006002400a003c018c105082780c001e00e0062e014009d04c8258110018a604001fe0fd07a030414209e03e01800a004400f0060019c00c1050827c0c001c00c4041820a104f01f80f001e00e0063f81820a104f01f803c01c00c6082c414209e01600a003c01c00c7e030414209e03e00780380189600f006002d01500900190106082780fc07c038007a000c205c02c014007802000e80500192e03700f806002f015009afc07f03d01d80e206e03080fbe01580a104f81e008002c00c4001f00be05d82e015209e03c010005801e,0x20b91fe01e851d921d071c2e1b071a4819cc1969190518a1183e17db176a172016ca165915ce158414e0148a13e5131a12b6125211ba1156108a10270fd00f450ead0e570d8c0ccd0c840b910aec0a890a4d09a8096b09140889083307dc071d06c7063c05e6059004d1047b040a03a7033702d4027d022601a9015200ee008b0000) else (0x1b706082f81780bb05c02dc13208e04402100a004802000ec06e03001700b0050024010006002c014008803c018009002c001f40c205e02800f004001d00a0032f00f807602000f807402c01400660826405c02d008803c0120059a01f40f203c01b80c80480148e82000fe07901f00c005c02d0140058012005bb04001f40f206102f812007603701800b405002401100500197608003e81840b40560280120076030016809004001d00c005002400cde06082f816e09f04c823803df40ea06d03081680ac05002400f004001d00c005002400cb801e40e206e03401840a003080830415009c03e018005001cbe01f40f4074038818407802d8e04001780b805b82a013c09c04c81f00f006102400f0076028010007403601400647013807d03080f004001d00a00323e0bb04001fc0ec05e01f00ec06002d01200336e10006082a0132060014007a3c05e01f008003e01a00b6c82a013c09903c012005001ed806082dc15009904400a003c01c00c4041820a804f01f80f802800f5802020c104c82380f807503081780a003e01800b405002000f0070030009002ec030416e09f04c82200317004001c40dc06802800c2c008003081780b80500106c030417009d04c82200317008803c012005,0xe710cef0c720c030ba00b3c0aa409d908f4089107d40770070c06a8059b052a0492042e03d7037402f702930193013d00e6008f00390000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1371 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5719 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000002598000000200411000000000000101010881511101529220
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5720 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5720 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5720 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5720 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5720 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5720 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5720 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5720 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5720 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5720 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5720 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5720 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5720 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5720 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5720 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5720 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5720 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5720 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<5720 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<5720 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<5720 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 27, refAt (1344+i.val)<5720 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1371) : refAt i<5720 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5720, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1371) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5720, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1371
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88901b4c17f406d3062f01b4c245c06d3090901b4c269c06d3085f01b4c121406d3042301b4c1c2c06d3023101b4c0bdc06d300a101b4c02ac06d300db01b4c081406d3025d01b4c0ab406d30aad01b4c094c06d309b501b4c1c4406d3061701b4c184c06d301c301b4c183c06d301dd01b4c1c5406d3058102de4070e05ee01c382f98070e0c5a01c384448070e0c5e01c380368070e137201c380858070e0c1601c3854e8070e0c36058e8081c2abc020700030081c1c3c020700070081c1c0c020706590081c0014020706d70081c2124020706350081c264c0207063d0081c18b4020708890081c17f40207062f0081c245c0207062b0081c2424020709a50081c269c02070a810081c00b40207002b0081c211c020708450081c210c020707130081c040c0387070900e1c175c0387099100e1c29ac03870a5100e1c108c0387069900e1c1ac40387070b00e1c01440387010100e1c007403870a4500e1c2ac40387070700e1c02a40387060f00e1c135c038700a100e1c18540387023300e1c1c140387050700e1c26ec038705b100e1c263c0387097700e1c1684038704e5049d4040e155e010380018040e0e26010383868040e000e010383818040e10920103831a8040e13260103831e8040e0c5a010384448040e1502010380168040e005e010380158040e000a010382f38040e0c5e010383148040e108e010384228040e1086010382f18040e107e0103841c8040e106e0103841a8040e156a010380818070e0c4e01c382e98070e0b8e01c383888070e0e2a01c380968070e155601c381368070e06d201c382f88070e148a01c3802d8070e00a601c380bc8070e0386051f80ec8147e03aa051f80138147e0346089c81b4c1ac406d3070f01b4c196406d306c901b4c18f406d3062f01b4c245c06d309a501b4c18ac06d3069901b4c0ddc06d3039d01b4c0e6406d3036701b4c0da40a3f0999028fc142c0a3f093b028fc16840a3f0505028fc28b40a3f08e101c24142e11de050b828580e1a02f3088900bcc041c02f3010b00bcc283402f302cd04db4040e155e010380018040e0bc6010384218040e108a010384238040e10920103831a8040e1326010380028040e0056010380178040e005a010385408040e000e010383818040e156a010383588040e0e26010383878040e0cb2010383648040e0dae0103831e8040e0c5a010384448040e0bfa010383178040e122e010383158040e1212010384d28040e134e010382f38040e0c52010382428040e0906010382118040e073a010385178040e0e16010380808040e020601798388805e612de017982a2805e60b2e017982c7805e60c3a01798219805e60b02017982c2805e609da0179838a805e614b20179849d805e605da01798383805e61466017980ec829ea020708430081c2114020708470081c2124020706350081c264c0207063d0081c18b40207062f0081c00ac0207002d0081c0014020700030081c2abc020705e30081c00bc02070a810081c001c020707030081c2ad4020706b10081c26940207062b0081c2424020709a70081c245c020704830081c0e7402070a2f0081c0404020706d70081c1214020704230081c1c2c020707130081c1c3c020706590081c179c020706290081c0bf40207010300bcc183c02f3051f00bcc18fc02f301d900bcc05e40adf071502b7c16740adf05c102b7c16fc0adf043302b7c16240adf058702b7c0e3c0adf056f053ec0dfc14fb095f053ec24ec14fb097705154147e0c1e051f84218147e108a051f84238147e1092051f831a8147e1326051f831e8147e0c5a051f83178147e0056051f80168147e0202051f80018147e0d62051f83868147e000e051f83818147e0cb2051f83648147e1112051f85408147e000a051f82f38147e1072051f841b8147e106a051f80138147e0e0e051f80d18147e0a3a051f838a8147e1556051f80ea8147e03a2051f802d8147e0386089c828ec21240a3b0635028ec264c0a3b063d028ec18bc0a3b062b028ec18a40a3b05e3028ec20fc0a3b0835028ec18940a3b059d028ec17040a3b0431028ec10cc0a3b0a6f028ec27840a3b037d04cc4040e05fa0103843f8040e0e26010383878040e0cb2010384448040e0bfa0103842f8040e14fa0103830e8040e04da0103838a8040e0b3a0103853f8040e0b82010384bb8040e0a3e0103828e824ea020308890080c040402070103055bc2834156f00a9052242ad60e260ab5831e82ad60c5a0ab5844482ad60bd20ab5831782ad60c520ab5809582ad6003a0ab5838382ad6156a0ab7831382ade0ba60ab782e382ade0e220ab7838a82ade03ba0ab7813682ade152e0ab7854982ade020e0ab7808582ade141a0ab78166826da156b0629055ac18f4156b062d055ac04ac156b05f3055ac1844156b0713055ac1c3c156b0659055ac1b5c156b0889055ac17f4156b062f055ac245c156b062b055ac2424156b09a5055ac269c156b0485055ac120c156b0423055ac0ecc156b070b055ac2adc156b0ab5055cc1c441573096f055cc151415730597055cc163c1573061d055cc160415730585055cc13b415730715055cc24ec157302ed055cc141414f50ab5831e82ad6134e0ab5831782ad6122e0ab584d282ad60c560ab5848482ad6090a0ab5821182ad60e160ab5838982ad60c5a0ab5844482ad60bfa0ab5831482ad610be0ab5843f82ad6156a0a7c855bc1c3c156f06c9055bc1b5c156f060f055bc0774156f0715055bc1674156f05c1055bc16fc156f0431055bc161c156f0563055bc252c156f08f7055bc14fc079d0ab5831e82ad60c5e0ab5831482ad60c3a0ab5813682ad60e2a0ab582ce82ad60b820ab582668170a155f08490557c18d4155f09930557c18f4155f062f0557c245c155f062b0557c2424155f09a50557c269c155f0a810557c00b4155f002f0557c00ac155f00030557c0014155f00070557c179c155f062d0557c18a4155f08470557c2114155f08430557c178c155f083f0557c2abc1569) (ReplayFast.packedGroup 3 0x48302b7c108c0adf039d02b7c28bc0adf070b02b7c0bdc15650369836b80da610920369831a80da61326036984d280da60c7a0369831780da60c5a0369831580da60c520369842380da6108a0369842180da610760369841c80da606d2056f8313815be0ade058980ee8162615520589838a816260b96071082b7c189c0adf012b02b7c1c340adf088902b7c17f40adf085f02b7c147c0adf0aad02b7c1c440adf05cb02b7c17640adf071502b7c1c2c0adf029502b7c08c40adf00a102b7c08140adf025d02b7c0ab40adf02cd02b7c2a140adf09b902b7c094c0adf0a9d02b7c27ac0adf08a505384147e0be6051f84448147e01b2051f806d8147e00da051f80838283206d3062d01b4c04ac06d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x56f82fe815be122e056f8484815be0ade058983138162615660589834c8162606ee058981ce81626090e058981cc81626085605898219816260e16058981188162601420589806d81626040a0589812e81626155a05898542816261372058984da816260e2205898306816260c160589830981626070e058984828164a0adf06d702b7c12140adf) (ReplayFast.packedGroup 0 0x15be0d62))))
def a0 : List (Nat × Nat) := [(128,0x17603f01d80c005a024010007402800c), (129,0xc105701f005c02d008803c012005), (188,0x5d82000fe07602f00f8076030016809003600c), (225,0x6ec2f816008f04001f20e805c01f40f007103081780a003e016808003e016), (436,0xc105702600fa061028012006002e01680a004001f00c0058012005), (645,0x3f41aa0bc050027413401c), (654,0x2000ff07e837819e0c905f028813e0920470078012005), (655,0x9a82ec0bc03e01d80c005a024010007c02c00c), (695,0xc105f02ec16e0ae04c02380fa06102f014008003c01b80c806002e01680a004802000f006002800c), (1367,0x30413202e008803c012005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bc80d2c0bdc034b06e700d2c18b4034b088900d2c2acc034b069500d2c0e74034b06ad00d2c04ac038501a380818068e109201a3831a8068e132601a3831e8068e0c5a01a384448068e155e01a384d28068e134e01a385408068e005a01a380178068e005601a380018068e000a01a380038068e0bce01a383148068e10be01a383178068e0c5601a384238068e108a01a384218068e0bc601a3841c8068e106e01a3841a8068e06d201a382728068e0c4e01a381288068e0dd201a383718068e0ba601a382e38068e0baa01a382eb8068e0dce01a383758068e0dc201a3836f8068e10fe01a380968068e155601a381368068e034a01a380ea8068e03a201a380ec8068e004e01a380d1813ae113a04eb8468813ae035604eb8439813ae051e09dc80d2c2124034b063500d2c264c034b062900d2c09b4034b063d00d2c18b4034b012d00d2c21fc034b062700d2c2224034b085f00d2c18bc034b084700d2c2114034b084300d2c05e4034b0a7700d2c2914034b087300d2c29d4034b01a50275c273c09d709f30275c081409d701090506413960bc604e5842181396108a04e5842381396109204e5831a81396132604e58314813960c5604e5831e813960c5a04e5831781396000e04e5800281396000604e5801581396005e04e5801681396150204e584d381396134a04e5855781396020604e581b481396111204e5848b81396121204e582f381396107e04e5841a81396090a04e582418139614da04e5820a813960d5a04e58374813960d8a04e5836c813960caa04e5837081396139204e581ce81396145e04e5826b8139609ca04eb8307813ae09d6050783738141e12de050782568141e0862050782198141e0b02050781c78141e0dd6050781be8141e03b2050784cc8141e0dba0507824f80c1209d7060f0275c001409d700030275c212409d706350275c264c09d7062b0275c242409d709a50275c18f409d709a70275c18bc09d709170275c120c09d70aaf0275c1ab409d7039d0275c28bc09d709c90275c1b8409d706e30275c00b409d7002f0275c00ac09d705e70275c18a409d7062d0275c217c09d708470275c211409d708430275c20e409d708370275c20d409d7087f0275c0bf409d708730275c21e409d708d10275c13ac0a0f01d50283c07440a0f01d90283c22740a0f01a30013413ae0dc204eb8374813ae0dd604eb82ce813ae13b204eb82da813ae0b7e04eb8306813ae0c2a04eb830b813ae00b604eb812d8094a09cb08430272c211409cb08470272c212409cb06350272c264c09cb063d0272c18b409cb062f0272c040409cb06e90272c222409cb062b0272c139409d706e70275c25bc09d704ad0275c187409d705810275c1bac09d702ed0275c05e409d704eb0522412b60b2e04ad82568165209d705fd0275c02a409d702010275c028409d70a850275c185409d7060d04dd41396108604e5842281396108e04e58424813960c6a04e584c9813960c7a04e58316813960c5e04e5826b81396020204e5837481396111204e582fe813960c5204e5842f8139610fe04e5817e8139610e604e5843c8139614fe04e5837581396155604e581368139602f20a44826bc222409af00d7026bc036c09af0a45026bc041c14190369844480da61212036982f380da602560369800e80da606d204d7826b8139604a204e5836f813960bae06e8826bc222409af05fd026bc245c09af0485026bc29b409af0415026bc1b7c09af06e9026bc1b9409af06d9026bc195409af06dd026bc1b8409af0a6b026bc135c09cb06950272c014409cb0ab10272c291409cb060f0272c02a409cb00a10272c185409cb02330272c1b6c09cb05070272c263c09cb05b10272c139409d704eb02b8c168412750369809580da61112036981b4815c60c4e05718128815c60dd2057182e9815c60b8e05718373815c60dd605718136815c603ba056f80bc815be152e0a928128c189c04a309090128c0ee404a304110128c291c04a304030128c0f4c04a303cd0128c23cc04a305fb0128c0f7c04a306170128c23dc04a306130128c255404a305710128c283404a3094b0128c097404a30251039d40da6122e0369848480da6090a0369853680da6082a0369837480da60dba0369837080da606d2056f8307815be03ba056f8375815be0b3a056f82b6816fa06d306e901b4c04ac06d3036902b7c1b9c0adf056f02c4c0bb40b1306eb02c4c16740b13056d02c4c16040b85056f8374815be0dce056f84b7815be0be6056f8444815be0bfa056f853f815be0dd6056f82b78162600da058980838162602f205898506816260c3a05898102816260b2a05898305826e20adf020302b7c2a5c0adf09b902b7c18740adf060b02ca40da602560369828f80da60dd20369844480da60bfa0369842f80da610fe0369817e80da610e60369843c80da614fe0369837580da604da036980bc80da6152e0a928081c2124020706350081c264c0207063d0081c18b4020708890081c17f402070aaf0081c18bc020709170081c18ac020709090081c2694020709a70081c2a040207002d0081c00bc0207002b0081c000c020700050081c001c020705e70081c18a40207085f0081c211c020708450081c210c020706d70081c040c06d3036902b7c1c240adf099102b7c108c0adf070b02b7c08c40adf00a102b7c02a40adf00db02b7c2ab40adf071102b7c176c0adf0a6b02b7c29440adf069902b7c1ac40adf0051052240da610920369831a80da613260369831e80da60c5a0369844480da60c5e0369848b80da60c560369848480da6134a036984d380da60c520369842f80da6108e0369842280da610860369841d80da61072036981b4815be0d62056f82b7816260c1e058982c481c160c4e0705855481c160e22070582e581c160e2a070580ea81c1603a20705855381c160d32070581bb81c16073a039282c4c1b5c0b1305fd02c4c12140b13048302c4c108c0b13039d02c4c28bc0b13070b02c4c2a640b13023102c4c02a40141) (ReplayFast.packedGroup 3 0xab00e1c0b34038708d300e1c23540387006d00e1c0154131901a5831680696111201a582fe806960c5e01a5848b80696121201a584d380696090a01a582418069614da01a5820a806960dc201a5811880696014201a5805480696034a01c384e48070e0dbe01c383568070e14d601c3834a8070e00a20a4480d2c18b4034b085f00d2c2224034b05fd00d2c1b84034b023100d2c0284034b00db00d2c2ab4034b06e700d2c0ab4034b025d00d2c0814034b00ab00d2c2424034b09a700d2c18bc034b091700d2c120c034b02f700d2c094c034b09b500d2c185c034b061300d2c06940387060f00e1c070c06d301dd01b4c075406d301d101b4c1ab406d30aa701b4c0e74145d01c383758070e0b02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6350055c264c015706290055c18f40157062d0055c04ac015705f30055c1b8c015706270055c2224015705fd0055c217c0157062f0055c18ac015708470055c2114015708430055c20ec015708390055c147c01570aad0055c1b9c015705cb0055c1764015706eb0055c1b840157056f0055c08c4015700df0055c09c4015700a10055c21cc0157) (ReplayFast.packedGroup 0 0x55c21240157))))
def a1 : List (Nat × Nat) := [(85,0x4041820a804c01f40bc03001680a004001f00c0058012005), (129,0x6082b805c02d008803c012005), (209,0x6081f005c02d008803c012005), (210,0x37610006082f816e0af04c01f40a004801b80c005c02d014009004001800b005002400c), (296,0x4041820be05d82dc15e0a904c023811005001e00c005c02d014009003000c), (598,0x4001f20f607a0324170078), (619,0x26a0bb01d80c005a024010007402800c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17100d1c03e4034700a900d1c04a4034705e700d1c20fc0347083b00d1c20e4034701a300e1c070c043b0213010ec09b4043b01d5010ec0744043b00f1010ec2274043b00af010ec025c043b0217010ec0b14043b0299045c4084e0f46021383d78084e1426021383de8084e00b6021380e38084e0c1a021383d48084e13760213830a8084e0aae021381278084e04a6021384de8084e0c260213830b826fa0387063500e1c264c0387063d00e1c18bc0387059d00e1c276403870a2b00e1c1834038704c100e1c18540387005b00e1c05ac0ead01a3843f8068e0c1e01a381d28068e025201a383d68068e0f7601a385078068e148a01a3802d8068e037201a380e38068e0bde01a380858068e0c1a01a380f68068e0f4e01a380d18070e0c4a01c381368070e048602c480d1c1f0c0347067100d1c1e840347076b00d1c1f2c034701a300e1c06cc038704e900e1c13bc0387093b00e1c1694038704af027f406ce099e01b384d7806ce094e01b3824f806ce093a01b3824d806ce091601b38246806ce133201b384a5806ce127601b38259806ce0b4604fe80d1c184c0347053900d1c14fc034709b300d1c252c0347061d00d1c168c0b8100ab8315802ae121200ab84d2802ae0c7a00ab84d3802ae0c5e00ab848b802ae090600ab81d2802ae090a00ab8211802ae149e00ab8316802ae111200ab804d802ae141a00ab8166802ae04ba00ab8102802ae01f200ab806d802ae015200ab8314802ae025200ab842f802ae015601a380d1806ce020601b380d2806ce05da01b384e2806ce0f7201b382a2806ce09ee01b384b78163a034b063d00d2c18bc034b062b00d2c06940367096f00d9c06cc038707a300e1c1514038704f702c7406ce12de01b3831e806ce0c5e01b38315806ce0b3a01b382c0806ce095a01b382e0806ce0b8601b3826681e62034b08f900d2c1f04034b07ab00d2c1da4034b066f00d2c1d74034b07c900d2c2914034b005b00d2c1674034b05ef00d2c1834034b0a2500d2c111c034b05b100d2c25dc034b097500d2c258c034b0a7900d2c15a41295010383d08040e0f8e0103827b8040a03470a0d00d1c08140347091700d1c2424034709b900d1c182c0347010300d1c068c034b09c500d2c1ee4034b054500d2c25bc0b1d01a385068068e040a01a384dc8068e0c1601a385428068e0c1a01a381668068e04ba01a380628068e034601a5831280696048601a5815f8069601ce0a0680d1c17f4034701a300d2c25bc034b058f00d2c29fc034b054503d14068e0bfa01a383e08068e0f5601a383378068e0f9201a382ce8068e14fe01a382d88068e12ee01a3830a8068e14f201a3830b8094a020707a10081c1f1c020705450081c16440207058f0081c10c40207090301e7402ae122e00ab843f802ae10e600ab843c802ae01560103817e8040e0366010381758040e1386010384f48040e0f7a0103830682762015708790055c21fc015705fd0055c26e40157027f0055c09ec015700f10055c02bc01570aa10055c270c01570a7f0055c0afc0f79002784248009e0c6a002784c98009e0c7a002783178009e122e002783158009e1212002784d28009e134e002785408009e005a002780178009e0056002780018009e000a002780038009e0bce0027847c8009e0c52002782f18009e107e002785578009e0156002780818009e03460027836a8009e0d8a0027832a8009e0dae002785338009e0816002781ea8009e0dbe002782028009e080e0027830b8009e0bee002782178009e077e002784cc8009e004e01a580d28070e0d5a01c381be8070e088e01c381c78070e0c420a3080d2c17a4034b05e700d2c17cc034b001d00d2c29cc0db9002783718009e0c4e002782f38009e0c520027831e8009e0c5a0027842f8009e10760027841b8009e106a002782e98009e0b8e002782ea8009e0dce002783758009e0dc20027843f8009e025a002781368009e01e2002781318009e05a6002781298009e15420027815f8009e140a002784c38009e117e0027810e8009e03ba0027814c8009e004e01a58109822e20347062b00d1c2424034709a500d1c18f40347062f00d1c068c034b041100d2c0ee4034b0a4700d2c296c034b040300d2c0f4c034b03cd00d2c23cc034b03df00d2c1bec034b095500d2c23dc129501a3848b8068e121201a3847c8068e0d9201a3832c8068e0e0601a383878068e0dda01a3820c8068e11ea01a381e98068e079601a381de8068e077601a3829f8068e133201a384a58068e07b201a381fa8068e07e601a3846f8068e12c204468081c18f40207062f0081c245c0207062b0081c2424020709a50081c269c020704850081c2994020704190081c29b40dd900ab8557802ae109200ab831a802ae132600ab84d2802ae150200ab8016802ae005e00ab8015802ae000600ab8002802ae000e00ab82f3802ae0c5200ab831e802ae0c5a00ab842f802ae0c5e00ab8315802ae108e00ab8422802ae108600ab82f1802ae107200ab82fe802ae111200ab8081802ae034600ab80d2802ae04a200ab80558070e0dbe01c382ee8070e0bb601c383708070e0dce01c381188070e155a01c3806d80282015705e30055c210c015708470055c2124015706350055c264c0157062b0055c18f40157062f0055c26940157062d0055c2224015708390055c2114015706290055c0694015702510055c1954015706c50055c189c015706230055c17f40157083f0055c20ec015700ab00e1c1ab4038701c301b4c1a5406d30a9901b4c2acc06d300a901b4c2aa406d300a101b4c1b9c06d3023101b4c17640dc101c384d28070e0c7a01c383178070e0c5601c383148070e073a01c381bb8070e073201c381c98070e06ce01c382178070e133201c381ee8070e145a01c382008070e0c420a308055c189c015708490055c18d4015709930055c18f40157062f0055c18b4015706290055c211c015708450055c210c0157083b0055c02ac03870aa900e1c0774038706e700e1c172c0dd5) (ReplayFast.packedGroup 3 0x1a384d38068e0c5e01a3848b8068e090601a381d28068e090a01a382118068e149e01a383168068e111201a3804d8068e141a01a380548068e034601c3817e8070e03de01c3802d81d6a0347084700d1c21240347063500d1c264c0347062900d1c18f40347062d00d1c217c0347084500d1c22240347084300d1c00b40347002700d1c026c03470a0d00d1c036c0347087f00d1c21cc034708cf00d1c2344034708c900d1c21e4034705e300d1c001c0347000500d1c000c0347002b00d1c00bc03470a8100d1c007c0347001b00d1c02ac0347062b00d1c2424034709a500d1c269c0347062f00d1c245c0347048300d1c0e940347048500d1c108c03470a4f00d1c0b340347028d00d1c09740347))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25300e1c281c0387061300e1c1854038705f700e1c039c038703cf00e1c28140387090300e1c18840b6901a382f18068e108601a384228068e108e01a384248068e0c6a01a384c98068e000e01a380028068e000601a380158068e005e01a380168068e150201a380138068e003e01a3800d8068e015601a383158068e121201a384d28068e0c7a) (ReplayFast.packedGroup 0 0x387024300e1c2a1c0387))))
def a2 : List (Nat × Nat) := [(19,0x18202e008803c012005), (85,0xdb84001820a904c82200f806102f014009c04801800bc05a028012008003c01800b005001e00c), (129,0x2000fc05c02dc15209e04c82200f807802400dc05001e), (209,0x80030415209903e01e40c202d008803c012005), (210,0x1b708e04001fa0be05e02e015209e04e02640fc07c03c013809003c010007802800c), (217,0xff07903a01bc0dc06c033c19a0c905d828813409204402100b4048), (225,0x5f82e012e08003f41e00bc05c02dc15208804001fc0f8071030814007c03701800bc054028), (265,0xb804702000fe07e83d01e00c105d828413c09c047022010007e03e01840a004e02400f006002000f006002800c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21d8116808761172021d81128088a03df090900f7c1e8403df07c700f7c172c03df05d900f7c151403df04f700f7c1f2c03df07bb00f7c06cc03df024300f7c11e403df0a0700f7c17dc079901e98544807a6154a01e98305807a60c1e09b880bcc211c02f3084900bcc18d402f3099300bcc18a402f3063d00bcc18b402f3085f00bcc211402f3088900bcc210c02f3002d00bcc009c02f3009b00bcc283402f300db00bcc21fc02f3087300bcc233c02f308d100bcc232402f300ab00bcc189c02f302cd00bcc03e402f3001b00bcc007c02f3012900bcc269402f30a8100bcc00bc02f3002b00bcc000c02f3000500bcc001c02f305e700bcc18bc02f3062b00bcc178c02f3083f00bcc20ec02f3083900bcc040c02f3017900f4c171c03d301e900f7c282c03df026d00f7c074403df01d500f7c03c403df089d00f7c02bc03df009700f7c085c03df02c500f7c0a64117101e982ea807a60b8e01e98307807a6108e01e98424807a60c6a01e984c9807a60c5201e9831e807a60c5a01e9842f807a6108a01e98444807a6108601e9804d807a6141a01e9806d807a610fe01e98439807a6119e01e98468807a6119201e98308807a60c4e01e9812e807a6040a01e9807c807a6018a01e98054807a6025201e98315807a6121201e98317807a60bc601e9841f807a603da01e983b6807a60ce601e983d1807a60f8a01e983d7807a603d201ef851f807be150601ef81b1807be06ca01ef8305807be09de01ef84cc807be03e201ef849d807be096a01ef81bc807be0c1a01ef8454807be0b4204fe80f6c18a403db087f00f6c18f403db062d00f6c04a403db085f00f6c20ec03db083900f6c09b403db01d100f6c090c03db01d500f6c03c403db025300f6c227403db009700f6c08a403db0217045c407a60b8e01e98313807a6121201e983b0807a60eda01e98339807a60f8a01e983d7807a6148a01e9802d807a6037201e980e3807a60bde01e98306807a60f5201e98267807a6034601e980d2807a608f201e980d9807a609d201e98277807a6127601e982d0807a6095e04fe80d9c0dac0367036d00d9c24040367042f01e740696079a01a581e5806960bee01a581de8069611ee01a5850380696129601a5830b80696096204c880d1c133c0347061300d1c14e40347053f00d1c2a1c0347094b00d1c185c034704b10264405e610fe0179807c805e61212017983d0805e60f5a017980bc8068e0c3201a382158068e0a8601a385058068e079a01a381368068e0bee00f080bcc1f0c02f3067100bcc1e8402f3076b00bcc183c02f3061f00bcc184402f3062700bcc081402f3090900bcc1eec02f305e100bcc05e403470a3f00d1c2a0c0347036300d1c0d940347060b00d1c13bc0347099900d1c07c40347093b00d1c12d40347037900d1c1834034708a900d1c169409fd017983e1805e60ce2017983d0805e60ed601798307805e60152017983af805e6148a0179802d805e60372017980e3805e60bde01798306805e603da017983d3805e602f201a380d98068e09d201a382778068e127601a382d28068e095e04fe80bcc189402f3028d00bcc097402f3061300bcc14e402f3053f00bcc26cc02f30a8700bcc252c02f3061d00bcc185c02f305a302dd4040e108e010384248040e0c6a010384c98040e0c520103831e8040e0c5a0103842f8040e108a010384448040e1086010380168040e004e0103804d8040e141a0103806d8040e10fe010384398040e0c4e0103812e8040e040a0103807c8040e01520103800d8040e0252010385408040e005e010380158040e0006010380028040e0bce010383178040e1516010384dc8040e148a0103813f8040e04f6010380788040e02f2010380578040e150e0a0a8055c210c015708470055c00b4015708490055c18d4015709930055c18f40157062d0055c2224015700270055c026c01570a0d0055c036c015700a90055c006c0157062f0055c245c0157062b0055c2424015709a50055c269c0157002f0055c00ac015700030055c0014015700070055c18a40157085f0055c2114015705e30055c120c01570a4f0055c298c015703a50055c02ac0207079b0081c28740207005b0081c18340207010300d1c2ab4034707b300d1c1514034704f700d1c16440347058f00d1c10c40347090301e74040e0c6a010384c98040e0c7a010384d38040e0c5e0103848b8040e134a010383158040e1212010382428040e0846010385318040e149e010383da8040e020601a383d98068e12de01a382a28068e09ee058e8081c1ed4020706350081c264c0207062b0081c2424020709a50081c18f4020709a70081c18bc020709170081c120c020709c70081c18b4020708890081c026c02070a0d0081c0974020701710081c036c020706290081c217c0207087f0081c21cc020708790081c2864020709bb0081c1edc020706150081c0ba4020702430129402ae109200ab831a802ae132600ab8315802ae121200ab84d2802ae0c7a00ab84d3802ae0c5e00ab848b802ae090600ab81d2802ae149e00ab8421802ae108e00ab8016802ae0c5a00ab8444802ae004e00ab804d802ae141a00ab806d802ae015200ab800d802ae005600ab8002802ae000e00ab8314802ae10be00ab8422802ae0bc600ab80558040e155a0103854c8040e0eaa010383ae8040e0a8a0103827b8040e0b22010382c78040e08620103848180f3a015708490055c18d4015709930055c18ac015709090055c26940157063d0055c269c0157062f0055c245c015704830055c0e94015704850055c108c01570a4f0055c210c015708470055c00b40157062d0055c2224015700270055c026c01570a0d0055c0b340157025d0055c0314015700a90055c006c0157001f0055c18a4015701290055c2a040157002f0055c00ac015700030055c0014015700070055c2114015705e30055c02ac020701a30081c040c034b01a500f4c07a403df01c300f7c271403df07b900f7c151403df04f700f7c25bc0b1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x66f01b4c1e7c06d3025101b4c28fc06d30a8301b4c10cc06d3036501b4c13bc06d305bb01b4c169412750251854c81d72043b0627010ec2424043b0ab3010ec26e4043b0a15010ec182c0365017982f1805e610920179831a805e6132601798315805e60bce01798001805e6005601798017805e6134a01798013805e6003601798421805e6108e01798016805e60c7a01798316805e611120179804d805e6141a01798102805e6015601798313805e603d20179812e805e6018a01798314805e6025201798002805e6000e0179841d805e602f2021d80f7808760ba6021d82e3808760baa021d83df808760f92021d83dc808760486021d850380876150e021d812980876012e021d8309808760452) (ReplayFast.packedGroup 2 0x6d3079d01b4c1ee406d304f701b4c2a0c06d30a9903ad408760c46021d8308808760c4e021d8484808760c32021d811880876049e021d8129808760c26021d830b808760486021d810e80da60c1e036981b480db60bc2036d83d180db609ee036d854180db61532076081b4c242406d305cb01b4c1f0406d3))))
def a3 : List (Nat × Nat) := [(85,0x10006082a413202d008803c012005), (129,0x101060827813207c03c81840bc02d008803c012005), (188,0x1820a904c81f00c202d008803c012005), (209,0x5c01e40e906f033c19a0c9054828811c080038814009c030), (210,0x9703c81d00de068033c19a0b805b82c01520a2047022009c03e01800bc054028), (217,0x3a01b00b805b82a414009904400dc050018), (244,0x2c00c105f02dc13e0990470220100061028008003c018), (246,0x6dc2e013607802000fe07903901c40c806102f81500a003001780b402c005), (247,0x9704041f80c105b82a413c09904401f00f004801f00dc06002f01500a003c018), (270,0x1700b004702020c105f02ec16e0a904f026411007d03c01c40c205002400f006e03001780b405002000f006002800c), (296,0x8e03e013c09c03e81e00c203c010007802800c), (436,0x2380f006082e013c09904401f40f0070030812007802000f006002800c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1798313805e60d7601798421805e6108e01798424805e60c6a017984c9805e60c7a01798316805e611120179804d805e6141a01798166805e604ba0179807c805e601b601798314805e602520179842f805e6108a017982e9805e60b8e017982ea805e60d7e01798361805e60d720179843f805e6048601798136805e610e60179815f805e611a201798467807b2020706ad0081c1844020706350081c264c0207063d0081c18b4020708890081c026c02070a0d0081c0b34020702ad0081c0974020701710081c036c020700c50081c18bc020709170081c18ac020709090081c2694020709a70081c18a40207085f0081c1214020704830081c108c020703b30081c1ae40207010300bcc2ab402f302f700bcc08c402f3036d00bcc1afc02f3025300bcc1b0c02f3061700bcc160402f304ad00bcc170c02f3087900bcc18841539010383568040e0ca60103835e8040e0c6a010384c98040e0c7a010383178040e0c56010383608040e02060179835f805e612de017982a2805e6095a017982c7805e6146a017982c2805e609da017982d0824ea020706c10081c1ae4020706ad0081c18d4020709930081c18f40207062d0081c18a4020701290081c217c0207062f0081c18ac0207087f0081c0bf4020708730081c070c020708790081c1b0c0207059d051a402ae108600ab8423802ae005a00ab8424802ae0c6a00ab84c9802ae0c7a00ab8316802ae111200ab8013802ae013600ab8506802ae015200ab82fe802ae003600ab82ff802ae0c5e00ab848b802ae0c5600ab8484802ae134a00ab84d3802ae005600ab8001802ae000a00ab82f4802ae0bce00ab8422802ae0bc600ab80558040e02060179854a805e6051a017983bb805e61322017982ee8109a020708430081c211c0207002d0081c2124020706350081c264c0207063d0081c18b4020708890081c009c0207009b0081c2834020702050081c006c0207062b0081c2424020709a50081c269c0207002f0081c00ac020700030081c179c0207062f0081c178c0207010300bcc293c02f3062700f44040e0156010384218040e108e010380168040e10920103831a8040e13260103831e8040e0c5a010384448040e004e0103804d8040e141a0103806d8040e01520103800d8040e0c56010384848040e0056010380018040e000a010380038040e0c520103842f8040e108a010382f18040e020601798556805e6152201798541805e615320a8e8081c210c020708450081c211c020708490081c18d4020709930081c18a40207062b0081c18f40207062d0081c17a4020700070081c00140207002b0081c00b4020709a70081c26940207062f0081c245c020700270081c17fc0207001b0081c17f4020708890081c026c02070a0d0081c02a4020700db0081c02ac020701790081c189c0207077b0081c0974020700f90081c2a040207002f0081c217c020707810081c2a34020705d30081c17540207077f0081c1de40207087f0081c040c03df087300f7c234403df08cf00f6405e612120179842f805e6090a01798241805e6084e017981d2805e60ea60179854c805e6148a0179802d805e6038e017983c0805e6153601798306805e60ee60179843f805e613a60179830d821ca015708430055c211c0157002d0055c2124015706350055c264c0157063d0055c18b4015708890055c009c0157009b0055c28340157025d0055c036c015700a90055c006c015709a50055c00bc0157002b0055c000c015705e70055c18a40157085f0055c18bc0157062b0055c2114015705e30055c02ac02f3062700bcc05e403df028d00f7c07bc07730aad01dcc0da40773036d01bfc0dfc077305dd01dcc17640f65037f83dc80dfe0bb607b081b6c186406db023101b6c090c04a50369812880da60f6e036982ed81f2204a305cf0128c172c0f6501ef82f1807be108601ef8422807be109201ef831a807be132601ef8315807be0c7a01ef8317807be0bce01ef8001807be005601ef84d2807be004e01ef800d807be0c5a01ef8444807be108e01ef8016807be013601ef8506807be015201ef8055807be02f201ef8146807be018a01ef8314807be025201ef8002807be000e01ef8128807be03de036982e980da60bae07b28146c2424051b03610146c0e7c051b0a570146c0dd4051b03990146c238c051b05ef0146c0dfc051b0a45052440946108e02518424809460c6a025184c9809460c520251831e809460c5a0251842f80946108a025184448094610860251801680946004e0251804d80946141a0251806d8094610fe0251843980946119e025184688094611920251843c8094602f202518055809460c4e0251816680946051a0251812e8094601f20251805480946003602518094809461502025180178094600560251800180946000a02518003809460c5e02518315809460bc60251841d8094610720251810e809460c4a025181368094601e20251804b8094604a20369805780da6057e0369816280da605320369845780da611720369810b80da6044a0369844e80da6136203698451826ca04a3021d0128c189404a306270128c222404a301290128c245c04a309090128c186404a302430128c0b1404a30a870128c094c04a306210128c042c04a306130128c185404a302330128c291404a30a1d0128c06cc04a3025101b4c175c06d305af01b4c1d6406d3050d03d2409460f6a0251827981e82043b021d0128c171c04a305d703db408760f6a021d82e781f2a02f300ab00bcc189c02f3084300bcc211c02f3002d00bcc212402f3063500bcc264c02f3063d00bcc18b402f3088900bcc009c02f3009b00bcc283402f3025d00bcc081402f300db00bcc02a402f3001b00bcc18bc02f3091700bcc18ac02f3090900bcc269402f309a700bcc00bc02f3002b00bcc000c02f3000500bcc001c02f305e700bcc18a402f3085f00bcc211402f305e300bcc07a402f30179010ec2ab4043b021d0128c0da404a3042b0128c176404a304870128c0e9404a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x28d830980a360c2e09be80f7c18d403df099300f7c18f403df062f00f7c167403df09d900f7c28ac03df060d00f7c130403df061500f7c016c03df016b034e405e60e9201798368805e60e3a01798396805e6144e017983a8805e6148a0179802d805e6038e01798290805e60bde01798391805e6071e017980d1805e6085e01798219805e6079e017982de805e611ee017982b4805e60ac6094a8081c210c020708470081c2124020706350081c264c0207063d0081c18b4020708890081c026c02070a0d0081c0974020700db0081c18a40207085f0081c2114020705e30081c1acc0207010300bcc189c02f3017900f7c1b0403df0aad00f7c1afc03df05cb00f7c176403df06c300f7c0db40d71) (ReplayFast.packedGroup 2 0xa360c6a028d84c980a360c7a028d84d380a360c5e028d848b80a36134a028d831580a361212028d824280a360846028d824180a36073a028d831480a3602f2028d80f780a360e3e028d839780a360d52028d802d80a36038e028d830680a360e4a028d84dd80a360c2a028d82ab80a36049e028d812980a36137a))))
def a4 : List (Nat × Nat) := [(85,0x30413202d008803c012005), (129,0xc104f0260120061028012006002f01680a004001e00c0058012005), (188,0xb804702000fc05f02e016e0a9050827c138098047022010007e03e01c40c2050027012008003c01b80c005002000f006002800c), (247,0x14c08e04001fe0fd07a02f013809803e014008803c010006002800c), (270,0x40418209e03f01f00c001e), (296,0x4041fe0c104f01e00c001e), (326,0xb8053023810007a030415209f04c023811008003f01f00e2061028013809004401e00c005002000f006002800c), (436,0x40418209e03f01e00c001e), (438,0x17004001fc0fa07102800c005e02d), (447,0x40418209e03c01c00c001e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c700d2c0bac034b09cf00d2c07c4034b060f00d2c07b4034b06d300d2c1c7c034b066300d2c06940773039301dcc0e440773037d01dcc0d9c133101a58397806960da601a583a5806960c4e01a584848069608f201a581ce806960d5201a580e3806960e4a01a5826780696034601a48175c18a405d7087f0175c097405d700f90175c18f405d7062d0175c04a405d7085f0175c09fc05d7027b0175c2a1c05d700af007840a360c32028d831380a360c22028d833080a360da2028d838e80a360e5a028d82f080a360a42028d814680bae072602eb81c880bae06fa02eb81b382662051b072d0146c1b44051b07490146c189c051b09090146c11e4051b039d0146c289c051b005b0146c071c051b07230146c133c051b01a300d2405e60bd201798003805e6000a01798001805e6005601798017805e6005a01798540805e6004e0179800d805e6015601798081805e6108601798423805e610920179831a805e613260179831e805e60c5a01798444805e6013601798506805e604ba0179806d805e601520179800f805e60c5e0179848b805e60c5601798484805e6134a017984d3805e60c520179842f805e6108a01798242805e60906017981ce805e602f2028d855680a361532028d834a80a360d3e028d835380a360846028d835180a360462028d817b80a3604a6028d81b680a360c2e028d835480a360a42028d82c0816f202f305e900bcc001c02f3000500bcc000c02f3002b00bcc00bc02f3002d00bcc2a0402f3002700bcc006c02f300ab00bcc040c02f3084900bcc18d402f3099300bcc18ac02f3090900bcc269402f3063d00bcc269c02f3062f00bcc245c02f3048300bcc0e7402f3048500bcc210c02f3084700bcc18b402f3088900bcc026c02f30a0d00bcc0b3402f3025d00bcc05c402f300c500bcc02a402f305fd00bcc007c02f305ff00bcc179c02f3084500bcc0bac02f301790146c109c051b06950146c1ba4051b06e70146c016c051b09cb0146c25bc051b060d04e9405e610920179831a805e6132601798315805e61212017984d2805e60c7a017984d3805e60c5e0179848b805e60906017981ce805e6000601798002805e6000e01798314805e6108a01798421805e60bc601798146805e602f203b9817680ee6077203bf81df80f760e9603dd836980f760e3e03dd833180f760e9e03dd839780f7612de03dd82a280f76095a03dd82c780f76086603dd827682962077f084501dfc210c077f084901dfc07bc077f096f01dfc1b3c077f065f01dfc1cac077f071b01dfc14840a3903b9838e80ee60e5a03b9851380ee60e9a03b983a880ee6148a03b982a280ee60b0203b9829080ee60bde03b9825680ee6071e03b9848180ee6085e03ce8146c2124051b06350146c264c051b063d0146c269c051b062f0146c245c051b09a50146c18ac051b09090146c1214051b04230146c120c051b00030146c001c051b06290146c1cfc051b06cd0146c1974051b073d0146c2714051b073b0146c1ca4051b096f0146c1514051b04ad0146c163c051b04330146c13b414b101798424805e60c6a017984c9805e60c7a017984d3805e60c5e0179848b805e6134a01798315805e6121201798242805e6084601798241805e60c5a01798314805e6025201798422805e61086017982f1805e602f2028d831280a360386028d812180a36144e028d850380a36148a028d807380a36021602c480bcc212402f3063500bcc264c02f3062b00bcc242402f309a500bcc18f402f309a700bcc18bc02f3091700bcc120c02f3039d00bcc18a402f3084500bcc210c02f305e300bcc05e4051b028d01dcc25b40773097701dcc25bc077306cf01dcc197c0773072b01dcc1c6c0773074f01dcc28e40a3902eb82f480bae000e02eb800280bae000602eb801580bae005e02eb801680bae150202eb801380bae003602eb805580bae020602eb842480bae0c6a02eb84c980bae0c5602eb848480bae134a02eb831e80bae134e02eb831780bae122e02eb824180bae073a02eb824280bae108602eb842380bae0c5a02eb844480bae013602eb850680bae01b602eb805480bae0bfa02eb82ff80bae0c5202eb842f80bae108a02eb843f80bae10e602eb843c80bae05d603b9821380ee60d2a03b9837480ee600b603b984e580ee60c1a09d28175c211c05d708490175c18d405d709930175c18a405d7063d0175c18b405d7085f0175c211405d708890175c210c05d7002d0175c009c05d7009b0175c283405d700db0175c21fc05d708730175c21e405d705e90175c001c05d700050175c000c05d7002b0175c00bc05d70a810175c006c05d700ab0175c040c05d7062b0175c242405d709a50175c269c05d7062f0175c245c05d704830175c0e7405d704850175c05c405d700a90175c108c05d703b90175c0bf405d702eb01dfc1cfc077f01ef03a040ee6109203b9831a80ee6132603b9831e80ee6134e03b9831780ee6122e03b984d280ee60c5603b9848480ee6090a03b9821180ee6108e03b9831480ee60c5a03b9842f80ee6108a03b9844480ee6108603b9801680ee6004e03b9804d80ee6141a03b9806d80ee610fe03b9843980ee610f203b982f480ee6000e03b9800280ee6000603b9801580ee6005e03b9854080ee6003603b9805580ee6020603b9824180ee6073a03b9816680ee602e203b9807c80ee6015203b9800f80ee6025203b982f380ee6077203bf839f80efe0d4603bf80f780efe148a03bf83a080efe021603bf813680efe01e203bf805780b120773084901dcc18d40773099301dcc18f4077309a701dcc18bc0773091701dcc26940773062b01dcc24240773048501dcc108c0773084701dcc18a40773062d01dcc217c0773084501dcc22240773084301dcc026c07730a0d01dcc036c0773087f01dcc21cc077308cf01dcc2344077308c901dcc21e4077302cd01dcc09740773017101dcc03e4077300a901dcc04a4077305e301dcc0a340773062501dcc090c0773026d01dcc07b4057d) (ReplayFast.packedGroup 3 0x8b90146c085c11390205843f808160e3a0205839f808160856020582e6808160a86020583a880816079a02058136808160bee00f080d2c211c034b084900d2c18d4034b099300d2c18a4034b063d00d2c18b4034b085f00d2c2114034b088900d2c210c034b002d00d2c009c034b009b00d2c2834034b00db00d2c21fc034b087300d2c233c034b08d100d2c2324034b061f00d2c05e4034b062700d2c17a4034b000700d2c0014034b000300d2c00ac034b002f00d2c2a04034b001b00d2c02ac034b010300d2c1844034b025d00d2c0814034b00f900d2c0314034b00a900d2c007c034b012900d2c2694034b09a700d2c179c034b062f00d2c18ac034b05e300d2c20fc034b061900d2c0a34034b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6290057c04a4015f062b0057c2424015f0a810057c000c015f00050057c001c015f085f0057c2114015f05e30057c20ec015f08390057c21fc015f08730057c2324015f08d10057c233c015f01a50057c0814015f05c70057c1754015f07410057c09b4015f00f10057c02bc051b00970146c0b14051b02bf0146c0a64051b08af0146c0754051b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xab0057c210c015f08470057c00b4015f08490057c18d4015f09930057c18f4015f062d0057c2224015f00270057c026c015f0a0d0057c0b34015f00f90057c036c015f) (ReplayFast.packedGroup 0 0x15f01790057c189c015f))))))
def a5 : List (Nat × Nat) := [(87,0x1820a903e01e40c202d008803c012005), (188,0x8003040c202d008803c012005), (258,0x26c10107e03041700a904c02200f8079038012007c03701900a0030016)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63d0055c18b40157085f0055c211c015708450055c210c015708890055c026c01570a0d0055c036c0157025d0055c02ac015f00af0062c040c018b06270062c0314034b0aad00d2c05c4034b036d00bcc05e4034b05dd00d2c17640e690179839e805e60bb6073080b8c03e402e3074f00b8c176c0e7100f982e7803e60b9607348062c210c018b08470062c2124018b06350062c264c018b063d0062c18b4018b09a70062c040c018b0a4d0062c2224018b009b0062c2834018b02cd0062c0974018b00f90062c036c018b00c500b8c02a402e3062900b8c04a402e3085f00b8c211402e305e300b8c20fc02e3083b00b8c05e402e301a500b8c05c403db087f00f6c21e410e501798374805e60bae06de80b8c18f402e3062d00b8c18a402e3012900b8c18ac02e3090900b8c217c02e3017100bcc186402f305d50102405c60c7a01718316805c60c5201718094805c60c5601718484805c610be017180b8805e60e62017982eb8081202e3011500b8c189c02e3063d00b8c18b402e3088900b8c18a402e3012900b8c18bc02e3091700b8c269402e3017100bcc05e403db05d700f6c1ce403db024300f6c09b403db025300f6c0b1403db061500f6c08cc03db062100f6c042c03db072100f6c16bc03db0a4500f6c14340d410179831e805e60c5e01798315805e60e6e01798330805e60da201798396805e60a32017981c9805e60722017981be805e606ce099880b8c189c02e3012900b8c0ed402e30a1700b8c1ce402e30a4500b8c090c02e3026d00b8c042c0589011582e7804560b8e07368081c210c020708470081c2124020706350081c264c0207063d0081c18b4020708890081c026c02070a0d0081c0974020701710081c036c020700a90081c18bc020709170081c18ac020709090081c2694020709a70081c18a40207085f0081c2114020705e30081c1214020704830081c0454020704230081c271c0207010300bcc2ab402f3017900f6c294403db0a1700f6c1c5c03db072700f6c1cd403db0a4500f6c17bc03db01ed00f7c1ce403df02e301b6407b60a8a01ed82c0807b613c201ed8256807b6085e01ed848180f3a02f306b300bcc1adc02f306bf00bcc287c02f304f100bcc151402f3090300bcc164402f3043101e74040e10920103831a8040e13260103831e8040e134e010383178040e122e010384d28040e0c56010384848040e090a010382418040e022a010382118040e0c52010384238040e108a010384218040e0206017980bc807b614a201ed8399807b60cb601ed8365807b60e2e01ed8393807b60e6e01ed839a807b612de01ed82a2807b6095a01ed82c7807b6086601ed82768296202f306c100bcc1afc02f3096f050f4040e0c6a010384c98040e0c520103831e8040e0c5a0103842f8040e10fe01038081805e60c360872808ac27240d590103831a8040e1326010383158040e1212010384d28040e0c7a010384d38040e0c5e0103848b8040e0906010384e38040e02060115852880456142e011581ce804560e6e0115802d8045603de01158306804560e72011584dd8045605d201158121804560c2a02528081c18d4020709930081c18ac020709090081c26940207063d0081c269c0207062f0081c245c020704830081c271c020706b70081c2874020706c10081c29ac0207005b0081c07bc0207060d0081c1b0c020709bb0081c0ba4020702430081c185404a500af8055802be108600af8423802be005a00af8424802be0c6a00af84c9802be0c7a00af8316802be111200af8013802be013600af8506802be04ba00af808a802be01b600af8054802be003600af800f802be0c5e00af848b802be0c5600af8484802be134a00af84d3802be150200af8017802be005600af8001802be000a00af8003802be0bd200af82f3802be0c5200af842f802be108a00af8081802be02f200af8313802be015e01ed8556807b6044601ed80f680896044a02298375808a606da06e08112c2224044b02230112c026c044b01290112c0894045101ed8215807b60bb201ed8243807b6073a01ec8114c24240453085f0114c1974045307190114c1cec045307290114c1cf4045307410114c1514045302950114c0444045305ef0114c08a4045b039d0116c0e4c045b03990116c28e4045b04330116c25cc045b04ed02c9408a6153206a28112c088c044b06230112c189c044b06110112c2424044b06190112c0db4044b05e10112c1d2c044b071f0112c198c044b072f0112c1514044b02250114c0e74045303770114c0e4c045303990114c28e4045304330114c25cc045304ed02c940896153206a88111c172c0447072b0111c1484044701ed0111c0e740447037701c9407b6153206a68057c05e4015f06270057c02ac015f08430057c211c015f002d0057c2124015f06350057c264c015f063d0057c18b4015f08890057c009c015f009b0057c2834015f02cd0057c0974015f00f90057c036c015f06290057c04a4015f0a810057c00bc015f00030057c0014015f085f0057c2114015f00af00f6c1b8c03db06e900f6c174c03db05c700f6c175403db06e700f6c1bac03db06e100f6c21fc03db024300f6c09b403db087300f6c0afc03db08d100f6c233c03d900af80bc802be015600af8421802be108e00af8016802be109200af831a802be132600af831e802be0c5a00af8444802be004e00af804d802be141a00af812e802be018a00af8314802be025200af8017802be000600af8002802be000e00af841d802be015e01a580d28088e0446022582e9808960baa073c8111c1d34044705d9039f406960c4e01a5830c80696034a022382e98088e0b8e022383a18088e0e9e022381218088e140e022385438088e04a60223804b8088e0c26022381148088e045a0223845c8088e044a022280d2c1864034b062700d2c1d1c034b071d00d2c1d34034b05cb00d2c1514034b075100d2c090c034b0a0700d2c2a1c034b025300d2c025c034b022900d2c08b4034b08b900d2c08940445) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf84c9802be0c7a00af8317802be0b3a00af84ec802be145600af8306802be098200af830a802be02d607728056c0b24015b016f0056c0304015b06350056c264c015b063d0056c269c015b062f0056c245c015b09a50056c18ac015b09090056c1214015b09df0056c0bf4015b06190056c18b4015b06290056c04a4015b04190056c02bc015b07970056c070c015b02430056c09b4015b00ad052e402be0c6a00af84c9802be0c7a00af8317802be0b3a00af84ec802be145600af8306802be098200af830a802be02d607868055c009c0157001b0055c007c01570a810055c00b40157002f0055c00ac015700030055c0014015700070055c179c015708490055c18d4015709930055c18a40157) (ReplayFast.packedGroup 2 0x15b06350056c264c015b063d0056c269c015b062f0056c245c015b09a50056c18ac015b09090056c1214015b09df0056c0bf4015b06190056c18b4015b06290056c04a4015b016f0056c0b24015b00ad0057c02bc018b07830062c090c018b026d0062c094c018b02c50062c1854018b062102da402be0c6a))))
def a6 : List (Nat × Nat) := [(85,0x18202d008803c012005), (86,0xb804742000f4060827811007c03c81c40c205002200c005e02c014007801e00c), (124,0x4041fe0c104c01e00c0018), (138,0x4041fe0c104c01f00c0018), (184,0x40418209803f01e00c0018), (188,0x40418209803c01c00c0018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb848b8036e0c5600db84848036e090a00db84f68036e145200db84458036e090600db81ce8036e13f200db83148036e025200db80038036e108a00db84218036e01b600dd836a803760db200dd8374803760dce00dd84b780376095a00dd830e803760b0200dd837580376048600dd806e8040e00b6010383068040e13ae09ca806ec18d401bb0993006ec18f401bb09a7006ec18bc01bb0917006ec269401bb062b006ec242401bb0485006ec05bc01bb02c9006ec288c01bb062105024036e000a00db80018036e109200db831a8036e132600db831e8036e134e00db83178036e122e00db84d28036e0c5600db84848036e090a00db84f68036e090600db80038036e0c5200db820c8036e0df600db83778036e0d8e00db832b8036e140600db83798036e0dfe00db84b78036e0a8a00db82568036e0b1e00db82198036e09da0a588062c2124018b06350062c264c018b063d0062c18b4018b09a50062c269c018b062f0062c245c018b062b0062c2424018b04850062c27b4018b0a290062c222c018b04830062c0e74018b06290062c217c018b08470062c2114018b08430062c031401b70aad006dc035c153100c58424803160c6a00c584c9803160c5200c5843f803160c7a00c5831680316134a00c584d3803160c5e00c5848b803160c5600c5848480316090a00c584f680316145200c5844580316090600c581ce8031613f200c580948031610be00c5842380316108a00c5842180316018a00db836a8036e0dd200db806d80376148a00dd802d80376021600dd830680376139600dd84eb803760ab200dd843c803760b6200dd8439803760b3a00dd816880376015e06ea806dc1ba401b70635006dc264c01b70629006dc21fc01b7063d006dc269c01b7062f006dc245c01b709a5006dc18ac01b70909006dc121401b7062d006dc04a401b7085f006dc035c01b7016f006dc0b2401b70873006dc21e401b70a23006dc188401b7059d006dc02bc0dd500c58424803160c6a00c584c9803160c7a00c584d38031613f200c5817e803160c5200c5843f803160c5a00c584d2803160c5e00c5848b803160c5600c5848480316090a00c584f680316145200c5844580316090600c581ce8031610be00c5842380316108a00c58421803160bc600c5820c803160df600c58377803160d8e00c5832b803160de600c5837f80316018a00db85228036e00b600db80858036e0c1a00db80e38036e0de200db806d8037610f200dd84818037612ee00dd84398037614b200dd851c8037604c200dd821780376034603ce806dc1bfc01b702fd006dc186401b7063d006dc18b401b70629006dc04a401b7062f006dc26ec01b709d9006dc185401b70701006dc090c01b700af006dc0b6c04a500c5837f803160c6a00c584c9803160c5200c5843f803160c7a00c584d3803160c5e00c5848b80316134a00c5831580316121200c58242803160c5a00c580948031610be00c5806b8031602de00c581648031610e600c5843c80316144600c58310803160b3a00c5805781c02015b06350056c264c015b063d0056c269c015b09f90056c1864015b062b0056c2424015b09a50056c18bc015b09170056c120c015b04850056c17fc015b062d0056c18a4015b0a4f0056c0e94015b0a110056c222c015b00ad0062c031401b70623006dc0bdc01b70a99006dc072401b70ab3006dc096c01b702a9006dc282401b7060f006dc182c01b700db006ec1dc401bb00dd0081c21e4020709050081c0a840207036f0081c1884020702950081c10cc020705c103c1403760efe00dd8256803760b1e00dd82c0803760c2600dd83c18037604860a86806dc245c01b70909006dc121401b70419006dc280401b70785006dc151401b7058f006dc164401b70903006dc10c4079d00c5831e803160c5e00c584d3803160c5600c5848480316134a00c5852780316122e00c582428031613be00c580628036e0ec600db83b88036e0efa00db85488036e0efe00db82138036e12de00db82568036e0b1e00db82c18036e0a7a00db84a58036e0b3e00db82a6828aa018b0a4f0062c245c018b04850062c1064018b0a010062c1e14018b096f0062c13dc018b054502c7402b60c6a00ad84c9802b60c7a00ad8316802b6134e00ad8317802b6122e00ad84d2802b60c5600ad8484802b6090a00ad8241802b6149e00ad8508802b6111600ad81d2802b60c5200ad842f802b6015a00c585568031601ae0a988056c18d4015b09930056c18a4015b087f0056c18f4015b062d0056c269c015b062f0056c245c015b09a50056c18ac015b09090056c1214015b04830056c293c015b0a110056c222c015b03a50056c27e4015b01290056c217c015b09df0056c02b4018b025b0062c0984018b02db0062c2914018b005b0062c21cc018b010b0062c1834018b08790062c2764018b00af0062c1e0c018b041903cb402be048600af813682812015b06350056c264c015b063d0056c269c015b062f0056c245c015b09a50056c18ac015b09090056c1214015b0a4f0056c277c015b09f90056c0bf4015b06290056c21fc015b062d0056c120c015b0a110056c222c015b03a50056c1864015b01290056c17fc015b085f0056c02b4015f08790057c25b4015f09770057c21cc015f00d70057c0374015f028f0057c0b44015f0a450057c016c015f01070057c042c015f060d0057c071c015f00af0062c109c018b07730062c1564018b05b10062c1674018b07830062c09b413e900af84ef802be0c3200af848b802be121200af820c802be038600af8335802be0f1200af83cb802be0b3a00af82d8802be14f200af830a802be0c2e02528056c18d4015b09930056c18f4015b09a70056c18bc015b09170056c2694015b062b0056c2424015b04850056c293c015b09df0056c27e4015b02fd0056c18b4015b04830056c2844015b088b0056c0e94015b06190056c179c015b00ad0057c016c015f060d0057c26ec015f09d90057c1854015f02130057c090c04a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xad0062c27b4018b0a290062c0e74018b088b0062c031401b700db006ec188c01bb02f7006ec2a6401bb01c9006ec2acc01bb02a9006ec282401bb060f006ec182c01bb00dd0081c1b14020706d90081c1954020706dd0081c1b9c0207010300b5c12b402d7087900b5c0a8402d7062100b5c0a5402d705c103754040e10920103831a8040e13260103831e8040e0c5e010383158040e0c52010382f18040e107e0103841a8040e0862010382198040e14de010384fb8040e06fa0998806ec242401bb0419006ec1bbc01bb0a03006ec151401bb058f006ec164401bb0903006ec10c4079d00db84248036e0c6a00db84c98036e0c7a00db83168036e000a00db80018036e134a00db84d38036e0c5e) (ReplayFast.packedGroup 2 0x56c02ac015b00270056c006c015b001f0056c2124015b06350056c264c015b063d0056c18bc015b09170056c18ac015b09090056c2694015b09a70056c00b4015b002f0056c00ac015b00030056c0014015b00070056c17a4015b05e70056c18b4015b06290056c211c015b08450056c210c015b05e30056c1214015b04830056c27e4015b))))
def a7 : List (Nat × Nat) := [(86,0x400182061008803c012005), (87,0x17e03f81e80f207103080f806e02f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7730081c0b3c020702d10081c156402070a070081c21cc020705f70081c21e4020705af0081c10fc020703f10081c0c5c020709990081c0d8c14dd00c18313803060ef600c18546803060f0200c182e3803060baa00c183bc80306012e00c18424803060c6a00c184c9803060c5200c181368030610fe00c1831580306121200c1831e803060c5a00c1842f80306108e00c18422803060bc600c1823c8030601820103843c8040e120a010384398040e06d6010381478040e0c1609dc8060c1dbc0183077d0060c19a4018307630060c2124018306350060c264c0183063d0060c18bc018309170060c18ac018309090060c23e4018305e30060c20fc018308370060c0304020707530081c2a3c02070a3f0081c23ac020704ef0081c13a4020703630081c241c0207093b0081c2664020703e50081c0fa40207037b0081c12d4062100c18121803060ede00c183c0803060efa00c18334803060ec600c18424803060c6a00c184c9803060c7a00c18316803060c5200c18094803060c5e00c1831580306108a00c18421803060bc600c1841f803060be200c185228030600b600c1808380306021600c1830680306038e00c18057803060ee600c18167803060ab200c1826780306140e00c182d7803060bee00c1821f803060b4200c180608040e1202010381f48040e06ea0103825f8040e06c60103825982662018308490060c18d4018309930060c18ac0183063d0060c18bc018308f90060c178c0183083f0060c20d4018309070060c0fbc018308ed0060c0c5c0183093b0060c2664018303650060c126c0609009784248025e0c6a009784c98025e0c520097843f8025e0c7a009783168025e10be009784238025e108a009780608025e01ae009781648025e10e6009784688025e119e0096806dc212401b70635006dc264c01b7062b006dc242401b709a5006dc18f401b709a7006dc18bc01b7062d006dc178c01b7083f006dc036c0207086b0081c222c020700ff0081c040c02d7036100b5c295c14790103831e8040e0c5a010383148040e0252010383178040e122e010383158040e1212010384d28040e134e010385208040e11d6010381d28040e090e010384f88040e0832010384ef8040e0b8e01038081805ae0f2e016b816e802ba01b70849006dc18d401b70993006dc18a401b7087f006dc189c01b7062b006dc242401b709a5006dc18f401b709a7006dc18b401b7085f006dc18bc01b70847006dc211401b70843006dc178c01b700dd006dc036c02d7087900b5c240c02d7090500b5c21cc02d7028f00b5c05ac02df09f100b7c277c02df05c70081405ae10fe016b830f805ae07a6016b81e5805ae085e016b8309805ae06de016b830580a020207087f0081c11e4020704190081c0dac020707970081c182c0207026d04ee40376121200dd81b080376073e00dd852b8037603d200dd851e80376073200dd8100803760bde0a44806dc212401b70635006dc264c01b7063d006dc18bc01b70917006dc18ac01b70909006dc269401b709a7006dc18b401b70845006dc210c01b705e3006dc20fc01b700db006ec0374020709f10081c121c020703a50081c29040207005b0081c18340207010300b5c175402d7078d00b5c273402d708f500b5c156402d703f300b5c10fc0b5d010383ca8040e0f42010385308270201bb061f006ec189c01bb0611006ec212401bb0635006ec264c01bb063d006ec18b401bb0629006ec04a401bb062f006ec245c01bb062b006ec242401bb09a5006ec269c01bb0845006ec210c01bb05e3006ec20fc01bb00dd0081c121c020703a50081c290402070a450081c016c020701070081c042c0207060d0081c071c0207010300b5c171c02d7016b00b7c090c02df00af00b7c0b3c02df0a0700b7c17dc02df02db00b7c0f3402df06130543405ae0c5e016b8316805ae0f2e016b83d4805ae11ea016b82ac805ae07e6016b821f816ba020706190081c189c020709090081c1e540207076b0081c1e84020707c30081c1eb4020705e10081c0314020707a70081c23d40207025f0081c0f4c020703cb0081c17dc020703bd0081c14fc02070a070081c252c020706170081c08ec020703db0081c153c020705a30081c12c40a9100dd8424803760c6a00dd84c9803760c5200dd843f803760c4e00dd831e803760c5e00dd848b803760c5600dd848480376134e00dd83168037610be00dd842380376108a00dd8421803760bc600dd841f8037608f200dd820c8037613be00dd83c8803760cd600dd83c2803760f1e00dd82e3803760f2e00dd81218037601ba0103812f8040e04c20103816d8040e10e6010384688040e119e0096806ec186401bb063d006ec18bc01bb062b006ec18a401bb0a87006ec094c01bb0613006ec185401bb01b3006ec13bc01bb04e9006ec24ec01bb05a1006ec16bc01bb060d006ec141401bb005b05204036e109200db831a8036e132600db83148036e10fe00db831e8036e0c5a00db80948036e0c5600db84848036e10be00db84238036e108a00db82f18036e018200db806b8036e01ea00db812d8036e059200db84398036e119200db84688036e119e00db806d8037613e200dd85058037604da00dd8078803760bee00dd81e68037607a600dd847a803760f0a00dd82a181e3201b70627006dc212401b70635006dc264c01b7063d006dc18bc01b70917006dc18ac01b70909006dc178c01b7083f006dc031401b705c7006dc025c01b70797006dc1db401b70673006dc106401b708f5006dc0f4c01b703cb006dc0eec01b70613006dc266401b709b5006dc0f6401b7061501f94025e0c7a009783168025e0c52009780948025e10760097841c8025e0486009781368025e015e0097852e8025e057e0097814c8025e115e0097804b8036e03aa00db844e8036e042e08b88062c245c018b09090062c1e54018b09df0062c1dac018b06710062c23d4018b03d30062c0f2c018b03bb0062c184c018b09990062c26d4018b03d90062c185407e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc18094803060c5e00c18315803060bc600c183c080306151a00c183ba803060baa00c18136803060ef200c180608040e10d6010384458040e01fe010385478040e015e010383058040e05ba02848060c2a34018307810060c1754018307790060c090c018305c70060c1dbc0183077b0060c19a4018307710060c1d8c018308490060c18d4018309930060c18a40183087f0060c189c0183063d0060c18b4018301290060c18bc018309170060c18ac018309090060c2694018309a70060c217c018308470060c2114018308430060c178c0183083f0060c20d4018300970060c0304020704870081c0e9402070a410081c29140207005b0081c041c0207010b0081c1834020701c70081c02bc0207) (ReplayFast.packedGroup 2 0xc182f180306108600c1842280306109200c1831a80306132600c18315803060c7a00c18316803060c5e00c184d380306134a00c183138030601ba00c1806d8030201bb0909006ec0d8401bb0a57006ec03740207088b051e40306109200c1831a80306132600c183148030610fe00c1830f803060c4e00c1831e803060c5a))))
def a8 : List (Nat × Nat) := [(75,0x11d07f02000fe07903901c40c203c01800bc012005), (96,0x80830413208e03e01e40c2050027012006002f01600a004001e00c0058012005), (98,0x17007e03041760b7054827811008404001f00e205001800b005001e), (110,0x6082f81760b704f826411c08804001840a004001d80b005002000f006002800c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf8435802be111600af807f802be01fa00af8243802be073a00af8513802be0d2e00af82e3802be0baa00af847a802be0d5200af8351802be079600af8136802be015e016f8309805be05ba0286807ec245c01fb0479007ec106401fb06fb007ec195c01fb06f3007ec1bfc01fb0697007ec0ddc01fb050b007ec28e4072500f582f3803d60bd200f58003803d6000a00f58001803d6005600f58013803d6003e00f5800d803d6015600f58308803d6005e00f58016803d6150200f58056803d6018200f58062803d6109200f5831a803d6132600f5831e803d60c5e00f5848b803d60c5600f58484803d6134a00f584d3803d60c5200f58423803d6108a00f58421803d60bc600f5841f803d602de00f58243803d6073a00f580d1803d611ea00f581e9803d611e200f58217803d601ea00fd8513803f60d3e00fd8328803f60d3600fd8352803f6147600fd84bb8296201eb062b007ac242401eb08f5007ac0f2c01eb0613007ac0f4c01eb03bb007ac18a401eb042f007ac17dc01eb08f1007ac18f401eb062f007ac245c01eb09a5007ac269c01eb0487007ac0e7401eb087f007ac189c01eb062d007ac04a401eb08f9007ac217c01eb01a5007ac070c01eb00f5007ec03f403cf020b00f3c0b4c03cf0a4500f3c21cc03cf05ef00f3c042c03cf087900f3c27dc03cf090700f3c183c03cf08e300f3c26e403cf099900f3c09ec03cf03d900f3c26dc03cf03f300f3c111c03cf05ab04f14070e10fe01c381028070e01e201c382e38070e0baa01c3813681d02034b087f00d2c187c034b062700d2c1844034b012900d2c245c034b085f00d2c1864034b01a500e1c29140387005b00e1c17bc0387010b00e1c071c038701c300f3c171c03cf01e700f4c090c03d300af00f4c0b6c150d01e783318079e0e4a01e784cc8079e0ab201e781ec80fca0387062700e1c1cb4038709e102f04069601ae01a5812d8069610e601a584da8069610f201a5830a80696120e01a581f98069611c601a581ec826620347062700d1c21240347063500d1c264c0347063d00d1c18b40347062900d1c04a40347062b00d1c24240347062f00d1c21140347084300d1c178c034706f900d1c1bfc0347069700d1c171c034705d500d1c1c04034706f700d1c025c0347024300d1c29140347010700d1c042c034700af00d1c0b3c034702db00d1c281c03470aa100d1c17dc0347061301e6405be0c4e016f8424805be0c6a016f84c9805be0c7a016f8317805be122e016f84d2805be0c5a016f8314805be108e016f8422805be1086016f84f7805be08f2016f820c805be0df6016f832b805be0df2016f8379805be0dfe016f82e3805be0e02016f804b805be01ba016f8522805be0d2e016f81bb805be0a16016f851c80e4a01bb0243006ec21fc01bb0129006ec217c01bb05ef006ec042c01bb0393006ec02bc01bb060f006ec0b4401bb02d9006ec0b6c01bb09b9006ec21cc01bb027f055040316109200c5831a80316132600c5831e803160c5e00c5848b803160c5600c5848480316134a00c584d3803160bc600c5841f80316106e00c584f6803160d7a00c58355803160ca600c58356803160d6600c5835a803160d5e00c582438031611ea00c581d98031607a600c581e580316077a00c581dd803160a7e00c584cc80316129600c581ec80316062a00c581bc80316096e03108060c189c018308490060c18d4018309930060c18ac018309090060c26940183063d0060c269c0183062f0060c18b4018308450060c210c018305e30060c20fc018308390060c0374018300c10062c031402df062300b7c223402df016f00d1c1dfc03470a9100d1c172c03470a8300d1c2a3c0347078300d1c2a64034701c900d1c2acc0347029500d1c0754034701d100d1c0aa4034702a100d1c2a8c053d016f831e805be0c5a016f8446805be0c56016f8317805be134e016f84d2805be0c4e016f806e805be122e016f8484805be0c52016f8081805be090e016f81d2805be1482016f854c805be0392016f8559805be04b6016f8504805be0c1e016f8305805be02d6016f80b78068e034601a584ff80696138a01a582a281ee20347078500d1c15140f25016f80b5805be0c26016f84da805be0c2a016f8117805be02de01a3847a8068e07a601a381f98068e11e201a382178068e077601a381ec8068e06de01a384718266202df079100b7c1d9402df078500b7c1e2402df01a303c3405ae079a016b81e5805ae085e016b848080dba020709090081c11e4020704190081c1e14020707930081c13dc0207054500d9403160c7a00c5831780316122e00c5831580316121200c584d280316134e00c583168031602d600c5808180316018a016f82e9805be1116016f83c9805be0eba016f820c805be074a048680b5c1dfc02d705d303c0403160c7a00c58316803160c5200c58094803160c5e00c5848b803160c5600c5848480316134a00c584d380316020600c582e9803160b8e00c583c9803160f9200c5820c8031611ea00c582438031607a600c581d2803160bee00c5852080316018a016b82ea81ee2018b00c500b5c096c02d7025f00b5c090c02d70a0700b5c041c1489010383ca8040e13be010383d08040e0f8e0103847a8040e0a8a03ca8062c189c018b09090062c0314020705d30081c171c020707930081c1f24020704190081c23d4020702430081c0f2c020706130543403060bc600c1842180306108a00c18424803060c6a00c184c9803060c5600c1831e803060c5a00c1831780306134e00c184d2803060c4e00c1806e803060c2200c1848b80306121200c183148030610be00c1842380306107e00c1841c803060c3e00c1843f803060182010384468040e155a010384668040e01ae010381048040e051e0103806d8040e1482010381d28040e1506010382438040e0c16010384f88040e050a010384e78040e03e2010381378040e0c1e010384548040e0382010384658040e04da0103844e8040e03d601e6806dc17c41531) (ReplayFast.packedGroup 3 0xf58556803d601ae00f5806d803d601ea00fd8243803f6073a00fd834b803f60d3e00fd8328803f60d2600fd834d803f611ea00fd8530803f607a600fd82f0803f6085e00fd81dd803f613c200fd81be8266201eb0627007ac10ac01eb0479007ac106401eb05e1007ac1bcc01eb0697007ac148401eb037701c9402be109200af831a802be132600af8314802be10fe00af830f802be0bce00af82f4802be000e00af8002802be000600af8015802be004e00af800f802be003600af8055802be0c2200af8017802be005a00af8540802be015a00af8060802be018a00af8313802be0c7a00af8316802be025200af8317802be122e00af8315802be121200af84d2802be134e00af82f1802be01ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf800f802be003600af8055802be0c2200af8017802be005a00af8540802be015a00af8060802be018a00af8313802be109200af831a802be132600af831e802be0c5e00af848b802be0c5600af8484802be134a00af84d3802be0c5200af8316802be10be00af8423802be108a00af8421802be0bc600af841f802be015e00f58311803d6111a) (ReplayFast.packedGroup 0 0xaf830f802be0bce00af82f4802be000e00af8002802be000600af8015802be004e))))
def a9 : List (Nat × Nat) := [(87,0x6082a40f2061008803c012005), (96,0x2020c104c82380c2050027012006002f01600a004001e00c0058012005), (98,0x38018209e04c024011c04e02400b005002000f0060012005), (109,0x8e01f40c203c010007402800c), (110,0xbe05d828013e08e04001fc0f2071030814007803b01b80c005e0240100078036014), (129,0x4041820b705882a413c09904401e009003701600a003c018), (181,0x3a01b00b805b82c015209904400dc050018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc10062c031401bb06c5006ec1b7401bb06df006ec272401bb0519006ec295401bb0393006ec0d9c01fd00c58424803160c6a00c584c980316000a00c58001803160c7a00c584d380316004e00c5800d80316015600c5804b80316107e00c582f180316108600c5842280316108e00c58314803160c5600c58316803160c5e00c582f380316000e00c5801580316005e00c5801680316150200c584d280316015a00c5805780316018200c5831380316003e00c5848b80316121200c5847c80316018a00dd84c8803760dea00dd8399803760cb600dd8365803760e2e00dd847a8037614c200dd81e980376079600dd821780376077600dd829f8037601fe00dd84cc8037613ce00dd81ec80376088e00dd851b803760a8a05e08062c2124018b06350062c264c018b00050062c000c018b063d0062c269c018b00c10062c02b4018b09a50062c18bc018b062b0062c20fc018b04790062c1064018b06c70062c1bcc018b06f50062c1464018b0a550062c0e4c018b0367007f4030614be06b68057c189c015f01290057c245c015f09090057c217c015f00c10057c02bc018b07710062c1ddc018b04f30062c175c018b09910062c176c018b05cf0062c2a3c018b07810062c27c4018b077f0062c1e0c018b088b0062c2ab4018b02950062c09b4018b02430062c0b44058900c184848030606c200c185218294a015f09170057c2424015f00af0060c040c018309910060c1e2c0183079b0060c1ecc018308f50060c1514079500af8313802be025200af848b802be121200af842f802be015e00c1831180306111a00c1855680306119a00c1806b8030604c200c1815880306018200c5824380316132200c5850e803160f1600c583b3803160cda00c585228031611ea00c580858031607a600c5815180316077600c5830a80316133200c581ec80fca018306270060c2424018304790060c27c4018304190060c1e140183078b0060c13cc018305cf0060c06cc018307970060c184c018302430543402be10fe00af8313802be043a00af8136802be015e00c184c8803060f1600c183cd8030611ea00c185308030607a600c181e5803060f6200c182fb803060c2600c181218030601e200c1813182a1a015f04190057c277c015f05d703c5402b60c7a00ad8317802b6122e00ad8315802b6121200ad84d2802b6134e00ad8242802b6090600ad84f2802b6149600ad85288297a012f00ab004bc009c012f001b004bc007c012f0849004bc18d4012f0993004bc18f4012f062f004bc245c012f09a5004bc2a04012f002d004bc00bc012f002b004bc000c012f0005004bc001c012f05e9004bc179c012f062d004bc18a4012f0845004bc210c012f0839004bc1844012f00ad004bc189c012f00c1004bc0314012f00970057c02bc01bb06e5006ec195401bb06dd006ec1b9c01bb05d3006ec172c01bb05d9006ec1ba401bb06eb006ec1b8401bb088d006ec0a5401bb0243006ec037401eb0695007ac0e7401eb0377007ac0e4c01eb060f007ac28e401eb098b007ac23bc01eb060d01c3402be0c4e00af8424802be0c6a00af84c9802be0c7a00af8317802be122e00af8315802be121200af84d2802be134e00af8316802be0c5200af8422802be108600af82f1802be107e00af841c802be015e00f58446803d601ea00fd8243803f6073a00fd807e805be11ea016f81e9805be0796016f8478805be085e016f81dd805be01fe016f84fb805be0c1e016f8559805be0d4e016f82a281a6a01ff08e7007fc0df4133100fd81ce803f6111a00fd8313803f6140600fd834b803f60b9600fd82ec803f60e0200fd837b803f6052a00fd81218037201eb088d007ac189c01eb0909007ac27bc01eb042b007ac11e401eb0419007ac1bec01eb06ef007ac195c01eb06f3007ac1bf401eb05cb007ac151401eb0701007ac0a5401eb0243007ac037401eb0697007ac0ddc01eb0393007ac0e6401eb0a39007ac10cc01eb0973007ac13b40b2500dd831180376039200dd85598037601b600dd80ea8037603a200dd812d80376055200dd812980376154602a08057c245c015f09090057c23e4015f00af006ec106401bb08f5006ec0f4c01bb03cb006ec23c401bb042f006ec0eec01bb00dd007ac174c01eb0745007ac197c01eb071b007ac266401eb053f007ac0f6401eb037d007ac28dc088d00dd838e803760a8a074c8057c1bfc015f05d3037e4025e0bce009782f48025e000e009780028025e0006009780158025e004e0097800f8025e0036009780558025e0c22009780178025e005a009785408025e015a009780608025e018a009783138025e10920097831a8025e13260097831e8025e0c5e0097848b8025e0c56009784848025e134a009784d38025e0c52009783168025e10be009784238025e108a009784218025e0c3e009780578025e0dba0097804b803760c4600dd844680376155a00dd806b8037601b600dd834a80376073a00dd81bb80376090e00dd81c980376085600dd829081782012f0655004bc1b94012f0849004bc18d4012f0993004bc18f4012f062f004bc245c012f09a5004bc18b4012f06e9004bc025c01bb088b006ec1a5401bb039d006ec0ddc01bb050b006ec28e40725009783748025e0baa009783708025e0b8e009783758025e0486009784248025e0c6a009784c98025e0c52009781368025e0dc60097832a8025e0d8a0097836a8025e10fe009783138025e0c7a009783168025e0252009783178025e122e009784d28025e10be009783158025e108e009784228025e10860097841f8025e012e00dd806e803d608f200f581ce803d60d2a00f58522803d600b600f582f7803d6021600f58306803d6139600f58502803d60ab200f58168803d605b200f5816d803d610e600f58543803d610f200f5813f803d60b5e00f584e7803d6087e00f58307803d607e200f581c7803d6062e00f581b38266201bb0655006ec1b9401bb00dd007ac291401eb0695007ac0ddc01eb050b007ac28e40725) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f82f5800fa011302830044c03a40095002f81aa800be06ae002f8181800be060e002f818982662005b08f50016c1254005b093f0016c24f4005b06350016c264c005b062b0016c18f4005b090b0016c18bc005b08f90016c2464120d002b8329800ae011206648003c0cdc000f033b0003c0ccc000f064d0003c192c000f064f0003c12641331000581b1829ba00070a810001c00b40007002f0001c00ac000700030002c0014000f0007004bc179c012f0849004bc18d4012f0993004bc18f4012f062f004bc18b4012f062b004bc18a4012f0847004bc2114012f0843004bc178c012f083f004bc269c012f09a5004bc009c012f001f004bc006c012f00ab004bc025c015b00ad0057c02bc0183) (ReplayFast.packedGroup 2 0x24e0c760093831c8024e04e20093845d8024e10f6009380498031601de00c5810d8031605a600c5810c8031602ee02be8060c243c0183063d0060c26940183062f0060c269c14d100af84a0802be128605328056c140c015b059b02d9402ae048a00ab80c582a1a012f0245004bc063c150d))))
def a10 : List (Nat × Nat) := [(1,0xc1008803c012005), (2,0xcf06482dc14c099047022010e006), (3,0xcf06282a013e08f0260114050010), (21,0x278138098049810404201e), (22,0xd5066831415a0a9), (23,0x1a00cd05802a41440a0049024411c010), (31,0x4580ac01e00c005c024006), (68,0x2f011807c02dc13008003c81a00b003801b8080032014), (73,0xe783f816c08003f81b80d006701f00dc064029), (75,0xb802000e2068030813c06002f), (85,0xb802000e2068027812406002f), (86,0x8003fc1fa0f4070836c17807c), (87,0x4001f60e106d8360140060), (96,0x1b7070830415e0a9), (127,0x1760a204f826c10c084)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b809d805360716014d81c3805360bca014d81a68053606a2014d818d805360c1a014d8341805360a22014d8182805360606014d80a580536041a014d818a80536029a0195832a8065614420195817e8065606e60195831580656122201958305806560c66019580f88065612fa019580c3818e2029b030300a6c0a44029b020d00a6c0534032b014b00cac051c032b067700cac1844032b060100cac17b4032b031700cac1a34032b01b100cac07c4032b01950194c061c065306890194c18e4065304250194c105c065306330194c19e40653097d0194c18a40653062b0194c18f40653062d0194c26a40653086d0194c21bc0653004b0194c03a405090317847480c5e11c60317846e80c5e11ae0317830080c5e12de0317818b80ca60cd20329819680ca60c720329819480cbe1326032f84be80cbe0c6a032f831b80cbe12fe032f831980cbe0d02032f823a80cbe0922032f848380cbe10ba03b68194c25bc065306770194c23a4065308e30194c18ac065303290197c2434065f05d10197c241c065f06890197c2174065f0233005040cb6030e032d80ed82a12065306690194c187c065305ed0194c1844065308e90194c238c065306290194c18ac0653063d0194c048c065300390194c2434065303130194c18b40653062f0194c241c065306910194c2174065301dd0194c283406530107003640c5e12de0317830f80c5e0c220317847380c5e11ca031782f980c5e072e0317818380c5e0c1e0317823480c5e03ee031780fa80c5e0c660317830580c5e035e031780ca80c5e030e0317834080c5e0d120317831c80c5e0a82031782e880c5e12fa031784d58163a062b0611018ac239c062b08e5018ac189c062b02ff018ac0bbc062b0301018ac1a34062b0691018ac1a24062b096f018ac1094062b0417018ac18cc062b0679018ac0c24062b05ed018ac0c4c062b062b018ac19ec062b097d018ac0484062b063b018ac0c44062b05f3018ac1484072d0313849a80c4e1266031382c080c4e121a031382ca80c4e095a03138305813ea062306690188c18ac0623067b0188c25f4062300390188c18e4062301db0188c009400d10309832a80c26122a02fc8183c239c060f08e50183c17cc07310303847380c0e11ca0303830080c0e06060307818080c1e0d120307821280c1e082e030780a080c1e0cf20307830180c1e024a030781cc819a2060b08750182c220405f90303847380c0e11ca0303830080c0e026e030380a180c0e08d20303820980c0e0cf20303809280c0e07320668817ec239405fb08e3017ec0dd40ca9013b8333804ee11ce013b8472804ee11f6013b8490804ee1236013b8494804ee0c66013b8317804ee0cfa013b8347804ee0c7a013b817d804ee1326013b84be804ee0c72013b831d804ee05fa013b809d80c0e0c060303808e80c0e023e0303833480c0e0d22030381998278205fb068f017ec19dc05fb0667017ec184405fb0937017ec24cc05fb08e7017ec238c05fb014d017ec083405fb02b3017ec0bf4060706830181c08d4060701c50181c0bac060705110181c21bc060703890181c1794014102fd833380bf60c2202fd847380bf611c602fd818d80bf603d602fd81c480bf60d0202fd830680bf6031202fd80f880bf60c1602fd80d780bf605d206548175c08d405d701c5014e40ba611ca02e9847180ba60bda03708169c24d405a709330169c239405a708e30169c182c05a704f90169c13f405a705ed0169c128c06e902d1833380b460caa02d1834380b4611ce02d1847280b4611c602d181c580b46070e02d181a880b46063602d1830680b4606e602d181ba80b460d0602d1830580b46135602d180fd80b4612fa02d180c3818e2056308e70158c238c056309250158c0ca40715028f833380a3e11ce028f847180a3e10ee028f844780a3e0716028f8194819da051b09030146c23f4051b05f901e840a0e0c320283820f815d202c7060704984058609a6016182a9815f202bf016300afc05840091015d80ae8057e02be0048813fc08e404ff023f013fc20ac04ff09490411408f60972023d825d814b2046f023d011bc08dc04ff0823013fc25241055027b830c809ee0b1e027b82c8809ee0ae6027b82ba809ee12e2027b84af809ee12b2094a8131c0c2404c7042101aa409860c0a089a812fc243c04bf090b012fc18cc04bf062b04be409760ac6025d82d181522019306190064c063c019302450129402960bfa00a5806480296013600a4812dc18ac04b7063d012dc18bc04b70457012dc189404b705cb012dc16040b81022d848f808b60452022d823c808b6070a022d81c0808b6087a022d848080fba045303f10114c0fb40453043d0114c240407050225848f8089608320225847a80fb2044709930111c25f4044706350111c18dc044706390111c191c0c75021b83148086e0c7a021b84c4818b20433008f00f44084e1326021384be8084e0c6a0213831b8084e0c7202138322818ea040b061f0102c188c040b08cd0102c2ab4040b057f0102c2174120d01ef8314807be0c5601ef831e807be0c5a01ef831f818ba03db04d100f6c0ebc03db017700f6c24ec03db051500f6c139c0a5d01eb831a807ae091e063680f4c18b403d309a700f4c046403d30887009e4079e0bda01e784268079e109e004c80efc259c03bf095504a540666065a0199819782662027f0199009fc0354027f013f00efc0994136901cd82f480736075201cd826f807360636035280e1c18b40387088b00e1c18bc0387062300e1c2334038701cd00e1c0a840387010b002f40696027a01a580a380696052201a580248069610e2028080d1c23e40347090900d1c245c120d01778289805de0a02053080b7c159c02df056b04a54040e016e01038429802ca01fb033d007ec0ce4133100f5814a803d605ce02c28077c0a6c01df01df015e403760c6e00dd831a80376092600dd824c803760f0a00dd84bf81e1a018b05fb01f04026604e20099804c803ba007b003d0062c09cc01d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x62f018bc115c062f059d0223404e60c9601398300804e603fa01398106804e6006e01398019804e60bc601398182804e6051e01398183804e60cd20139800d804e60cf201398205804e60c660139809c80c5e12fa03178091818a2051f06010147c180c051f0469009c406560c96019580cb8065611ce01958472806560c720195831d8065603de019584c9806560c6a0195831b806560c92019580a68065603fa0195810680656006e0195801980656003a019582f1806560cd2019581cc80656060a01958301804e2029b08e700a6c2394029b0a8500a6c0cb4029b060f00a6c0e5c0cd1013b8333804ee0c22013b849b804ee1266013b8473804ee11ca013b8471804ee0c02013b8147804ee0562) (ReplayFast.packedGroup 2 0x273064b009cc065c02730611009cc180402730195009cc04e4065f0a850197c07c4065f03290197c11d4065f06330197c25f4065f03170197c26ac065f06910197c0c1c065f01dd033440ca60c160329847480ca611c60329848380ca605d2032984b780ca60d1a032980d881952062f08e9018bc239c062f062b018bc18f4062f))))
def a11 : List (Nat × Nat) := [(30,0x13605b01fc0ae03e01c00dc064007), (76,0x13605b01fc0ce03e01c00dc064007), (82,0x9601c40d803c01d80bc05a024), (98,0x1d40ba05602ac14408a), (100,0xb802000e206c030813c06002f), (110,0x38a0ac04f021405801e), (119,0x17e07f01fc0ec06e02d813c07c03b), (122,0x17e07f01fc0fa07602f010407c03b), (126,0x19e0af051024811e084), (129,0x9702b80dc03e01800bc04c00b), (156,0x3f41780b105682a81500a4050024c12008e04001840b804d02080a004000c), (157,0x1620a8050024c12206102080a004001c), (159,0x30010007103601a009a04101f00f0070011), (166,0x160054028012608e04001840b80500278134050020), (174,0x11804c012408e04501c0080032014), (175,0x11804c01a409204501c0080032014), (176,0x8003f41e20ee074033c19a070), (177,0xea06d033019608a), (183,0x1e40ef072033c15e0a2), (187,0x8003841b60d00678334140060), (204,0x15e0a2049024411e084), (209,0x1e80c105d82dc148094), (210,0x1f00c004c02000f206802c010407c03c01c0080032008), (225,0x6ec2f811c04e02000fa079026808003a014), (230,0x1c20cd0580274122088), (239,0x1e40ef07483901560a2), (243,0x46008e0380100064028007), (244,0x6ec28008002080e006e020), (245,0x71419a0c9), (246,0x2000f2070835019e0cd0608264124060), (247,0x6dc19e04f), (258,0x2680f207203501780b805902500fa07901e00dc064014), (265,0xe006d816e037), (268,0xdd850010006102080e006e01d), (269,0xdb85f81fc08003f81f40dc05e), (273,0xe006d817603b), (274,0x1d80c105682a411802c), (276,0x3b01b80bc05d82c015a09d04600ec05801c), (278,0x4041d80dc06082ec15a09d04600ec05801c), (283,0x26a13301fc0e206f), (286,0x8003b41c20d80668314140060), (301,0x36e0ff07d03e41bc0c1), (302,0x7f83b01d60cf06502ec15406a), (303,0x7381720a9), (304,0x28c06602b012008e006), (305,0x6803241820a9050024411c010), (317,0x4001f20f207883a01b00d005c02c0144078), (319,0x26a13301c40de04f), (321,0x4001e20ee074034015a091), (326,0xf507402c01520a6), (327,0x50017e0b10400104070020), (344,0x2c415a0a004e824c12201c), (360,0x7002c00e005f82f01620a8050024c12208002f00a0038018), (361,0x3e01c00d906282e0140093), (372,0xd805c0280132093), (373,0x17c07e02000fa074030813407802d), (382,0x2e01500a00498220050018), (385,0x14005882a014009304882380c204101e00e0050020), (386,0x2a01400930440104072028), (387,0xbe050027c12608e), (388,0x3e41500a00498220050018), (392,0xe0047816c0a804f024c0c203e01780a0040019), (393,0x10007f83e41e80e005b8260126078), (394,0x23c0fd05882a014009304882381100810308104050020), (395,0x36e0ff07e82f0154093), (404,0x1fa0bc05c02a01480a004981840b2028), (406,0xb002000c205c027813404001f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x333004ac19e4012b0669004ac04a4012b030d004ac0c54012b0327004ac1a44012b01dd004ac01a4012b00f7004ac052c012b0337004ac19fc012b09a5004ac245c012b043b004ac1874012b00f1004ac02540673000b019cc210c06730ab1019cc199c067303a7019cc0e2c0673034d024340cde0c7a0337831480cde05de01e88193c18f4064f062f0193c18ac064f090d0193c23a4064f08e50193c1604064f0457021d40c5611ba0315846c80c560bee03c48186c1274061b0537025440bfe0c1e02ff847380bfe11ca02ff831d80bfe0d0a02ff80ec80bfe03b602ff834880bfe0cd202ff81a380bfe134602ff822e80bfe08a602ff831580bfe0c66097c80e3c19a4038f012500344042e0c5a010b8085818ba028b060d00a2c071c028b01c900a2c1a0c028b09d30347404ee11ca013b8471804ee11b2013b846b804ee0caa013b817e804ee06e2013b8187804ee0bc6030c809cc24dc02730933009cc23a4027308e3009cc254c0273094f009cc241c027305ad009cc24340273060d009cc143c0273062b009cc125c0273063504c94046e11d2011b84718046e11ba011b846b8046e083a011b823a8046e120e011b842e8046e12a603b68031c00cc00c705f10031c184400c708e90031c238c00c708dd0031c235c00c706270031c0bfc00c702ef0031c0c0400c702fb0031c1a3400c706910031c1a2400c7068f0031c25bc00c703030031c18bc00c7063d0031c264c00c706370031c018c0237097d008dc18cc0237041d008dc11d402370907008dc21740237095301db4018e0272006383258018e0c22006380198018e0be2006383138018e05f6006381778018e0d22006383478018e05fe006383468018e12de006381818018e0c5e0063831e8018e13260063831b8018e0c6a0063833e8018e0602006383448018e0c020063831c8018e0c76006380c88018e0c920063818a8018e0646006380318046e028a00368031c224400c706010031c04ec00c70063008dc046c064f04290193c0c94064f01410193c180c064f011d0193c19a4064f033f018340c9611d20325847180c9611ba0325846b80c9610ce0325843a80c96120e032584a980eda0237068f008dc2244023705f1008dc18040237040f008dc27ec02370679008dc18340237011b0192c016c064b086900a040c8e0d12032382ae80c8e0d1e032384b780c8e12720323846e80c8e002a0323800980c8e0d060323833b80c8e0ab20323824b80c8e02c2032382da80c8e0a6a032382cc8252a0277064b009dc224402770601009dc04ec064700370191c19e4064700130191c103c0ced0315831d80c560c72031582f380c56003a031580fe819a20277064b009dc046c0277001f009dc050402770035009dc178c060901398308804e60066013982f8804e60c4e0139817d804e605de01398348804e60d1e0139817f804e60d1a013984b7804e6060601398317804e60c7a013984c9804e60c6e0139833e804e60272013b8180804ee0d12013b8448804ee11d2013b8471804ee11ba013b846b804ee0c02013b8212804ee082e013b81af804ee083e013b8319804ee0cf2013b808d804ee12fa013b831c804ee0c76013b809d80c560296031580a080c5610ce0315843a80c56120e031584a980eda0277011b009dc00cc0277013b018ac0d3c062b01fd018ac19a4062b01db018ac0094062b0051003540c0e126e0303849980c0e0b3a030384ec80c0e0b6a0303830680c0e0982050e80fec239c03fb08e500fec17cc03fb052101cb404ee0bd2013b8346804ee0c22013b81ad804ee0612013b82f6804ee0626013b8315804ee0cf6013b84be804ee0242013b831d804ee06660310809cc0bec0273068f009cc0bfc0273068d009cc25bc02730301009cc1a24027302ef009cc1a4402730627009cc00cc02730891009cc17c402730139009dc0d3402770351009dc0c1402770315009dc052c0605013982f2804e611b60139846b804e6064a01398193804e613a6013981f3804e6097a0139818b804e60c6e09928019c239c006708e30019c236c006708d70019c199c0067013b0019c00cc02730627009cc0bfc027302ef009cc0c04027302fb009cc1a3402730691009cc1a240273068f009cc24a40273038b009cc0e1c027305e5009cc143402730683009cc0c8c027303eb009cc0f9c0273041d009cc0c5c02730633009cc264c0273097d009cc25fc0273063b009cc1a040273055d009cc13640273054102be400ce027600338325800ce0cce00338308800ce126e00338499800ce11ce00338471800ce11b20033846b800ce0c020033809c800ce0d1e00338449800ce006601fd81c5807f6071201fd847d807f6124201fd848d807f60c1a01fd8319807f60c5e01fd8288807f60c7a01fd84c9807f612fa01fd80f5807f60c7201fd8340807f6032201fd8197807f603e201fd8106807f6026e01fd8182807f60bc6030c8019c04e40067068f0019c224c0067013b0019c192c006706670019c1844006708e70019c2394006708e30019c236c006708d70019c1804006705e50019c0654006703230019c0cac006703870019c23ec006709210019c246c006706330019c10a40067062f0019c18f4006709930019c25f4006701eb0019c18e4006706810019c06440067032f0019c00cc03fb01f300fec183c03fb01d900fec076c03fb069100fec19a403fb045f01ca400ce0c96003380fe800ce041a0033801980cde026e033782f180c12065f060b0197c06bc065f02e9032a40656126e019584998065611ce0195847180656124a0195818f80656070e01958306814420273013b009cc192c02730667009cc1844027308e9009cc239c027308e3009cc236c027308d7009cc180402730929009cc0e2c02730387009cc17940273060d009cc143402730323009cc1a0c027303e9009cc0f9c02730197009cc04e4032b05e700cac00dc032b014500cac07f4032b01f100cac0ca4032b087500cac11d4032b028f00cac04dc032b088700cac11140cf9) (ReplayFast.packedGroup 3 0x525019dc04b40677033b01a0c0cdc0683014b01a0c0cf406830455019c40cf600d20668819dc0bfc06770937019dc24d406770611019dc149406770691019dc1a14067705e7019dc18f40677062f019dc18b40677062b019dc243406770629019dc236c067708d9019dc19fc067709a5019dc245c06770339019dc0d0406770349019dc121c06770485019dc0e9c06770627019dc174c067705d9019dc199c0677068f019dc1a24067701c9019dc063c0677024104c540ce611ce0339847280ce6068e09a2804ac179c012b0629004ac18f4012b062d004ac217c012b062f004ac18ac012b090d004ac1a04012b05e3004ac17a4012b08e9004ac239c012b08e5004ac238c012b04db004ac0cd4012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31501a3c0cc4068f03ff01a3c19a4068f052301a3c04ac068f006901a3c16f4068f014b01a3c189c068f05cb01a3c07a40cfd0341849980d0611ae034184a280d060a6e034184ae80d060956034184d780d06133a092a819dc0bfc067705e7019dc18f40677062f019dc18b40677062b019dc18a406770611019dc24dc06770935019dc1a440677) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x62b004ac18a4012b0681004ac178c012b0611004ac24dc012b0935004ac179c012b0095017fc0bfc068f033b01a3c1894068f058101a3c115c068f032701a3c0d04068f) (ReplayFast.packedGroup 0 0x4ac18f4012b062f004ac18b4012b))))))
def a12 : List (Nat × Nat) := [(25,0xb1054028012606102080a004001c), (49,0x1780b105402801260810308104050020), (74,0xdb84201f20d8054024c12208f03081200700280100058028009), (133,0x6ec0f601b), (141,0xf407883141820bc05882a0126041), (156,0x4001fa0f907a03941c00c505e027012607c), (157,0x2e01500a00498240050018), (162,0x2000f407882f0150093030817405001d), (202,0x7e038015a0a004e824c11a01c), (227,0x47815009e049817808202f014008002c00e), (254,0x1fe0cf050027c12608e), (385,0x2000ff07e83d01c00bc05d827012607c), (390,0x7c839c1b00d00678324110048), (394,0xe605702a014e093), (401,0x4001fe0f906783141780a804981f00e0045014007402200d), (402,0x3d018a0bc05602a0126039), (403,0x1b707f83e414c093), (407,0x5c02a01400930308164092028), (411,0x6dc28007f0308104070020), (412,0x1bc0be04f824c12208f), (413,0x1b707f03e419c0a8049824411e06101c00a0040016), (414,0x23c0a804f024c0bc03e014008002c00e), (416,0x1b707c839c1b00c9053824c110048)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11982b1804660232024980a08092602fe024980c280926041e024980fa8092602a20249833f809260306024983018092608a6033c80a8c0c0402a302fb00a8c1a2402a3068f00a8c150402a3054b02be40506047e01418124805060d120141833c805060a820141820b815d202330627008cc172402330a85008cc1a240233020f008cc09fc02fd00ed8443803b60d1a00ed8189803b6095a00ed833d803b60c3a00ed842f803b6023200ed80768050602a2014080c1c1a340307067f00c1c244c030705cb00c1c0a5c0307042500c1c0d740307068900c1c120c0307027f00c1c21dc0307091700c1c24840307017f00c1c19f40307066700c1c060c06c30053002f40a5e0d1a0297833f80a5e0b960297848980a5e090a0297824080a5e10ee0297847f80a5e122e029781c680a5e1246029781d080a5e06260297833e80a5e0cce0297834780a5e0cd20297833d80a5e10be0297802880a5e00be0297814b80d860256036180898043a048f068d0123c1844048f09390123c2374048f024701b0c05fc06c3020f01b0c07d406c3062701b0c0bbc06c302ed01b0c19fc06c3068901b0c244c06c3042501b0c150404f500958346802560d02009582f1802561272009584748025611ce009584728025611ba00958314802560c560095831e80256121a00958316802560c5e0095804a80d86049e0361834880d86025a0361814d80d8603a2036181a680d86069e036181ad80d860c3a036181a380d860876036184a580d86062a036182ff80d8607be036181af80d860cd20361802a80d8600da036180a580d86066e0361833f80d86122e0361820980d86088e036184b28101206bf063d01afc18b406bf030701afc0e8406bf039b01afc19fc06bf066701afc221c06bf033701afc014c06bf01b901afc052400bd035b834880d6e069e035b80e880d6e0c7a035b831680d6e0536035b831480d6e025a035b81a880d6e06aa035b833480d6e060e035b81d080d6e0cfe035b817780d6e066e035b816b826da06ab0055054940d460c7a0351831680d460c520351834880d46025a0351831780d4602960351816580d46066e0351816180d460cfe0351831380d4605da0351848b80d46090a0351821281a22069f01d101a7c18f4069f062d01a7c18a4069f012d01a7c18bc069f062b01a7c1154069f09a501a7c19a4069f067f01a7c0154069f0a9301a7c052c066d034d831e80d360c5e034d831680d360d1a034d831580d36121a034d834080d3611d2034d847280d360b06034d829b80d360682034d82c880d360b26034d821d80d360c4e034d843c80d3612de034d822a80d360d1e034d833480d36111a034d80db80d3600aa034d854980d36055602a0813ac20b404eb0827013ac207404eb0821013ac09d4069b082501a6c2514069b094901a6c20bc069b081b01a6c22d410550349846d80d2611ae034981a480d36106a034d841e80d360f9a034d83ec80d360f9e034d83ee81f4a069305e301a4c236c069308d901a4c1f440693000b01a4c1f540693083701a4c1f740fb10265831e809960c5a02658314809960d2202658096809960c5e02658315809960d1a0265849c8099611ba0265829b809960a820265829e809960d12026584a58099605da026580a78099604ca034981a480d36135a034d822a80d36134a034d833c80d360cd2034d833f80d360486034d80ee80d36110e034d819b80d36019a034d84cf80d360296034d8085801b20693069101a4c0bb40693090d01a4c23a4069308e701a4c2394069308e301a4c2374069308d701a4c10ec0693061d01a4c162c0693090701a4c2174069303b701a4c0f6c0693044701a4c18840693059f01a4c25840693096501a4c1a3c0693088d01a4c0d24069b041b01a6c1804069b040d01a6c19fc069b013701a6c19e4069b02d701a6c090c0589034982fe80d260d220349817680d2607e20349820480d260bca0349818c80d260cf20349833380d2604860349806d80d26059202c48132c0bb404cb063d0132c18bc04cb062d0132c21dc04cb09170132c246c04cb091d0132c246404cb067f0132c199c04cb068f0132c19dc04cb03370132c072404cb02950132c08c404cb02b3014f4053e1272014f846e8053e1296014f845e8053e0d22014f83448053e05da014f831e8053e0c5e014f83468053e0c56014f84868053e0c52014f83088053e11d2014f84738053e0bee014f82188053e085a014f818a8053e0bfe014f81ef8053e029e026582028099612ca026582238099611fe0265848b80996123a026582ef81652029f063d00a7c18b4029f062900a7c04b4029f085f00a7c18bc029f067500a7c1a2c029f08e900a7c238c029f08dd00a7c235c029f041300a7c1034029f067f00a7c19dc029f088700a7c0cdc029f014f0132c054404cb00f10132c09c404cb08b90132c216c04cb08730132c0edc04cb08790132c234c04cb09070132c24740d1d024f831e8093e0c5e024f83168093e0d1a024f83158093e121a024f83408093e1272024f84748093e11ce024f846e8093e0c4a024f82c08093e08ae024f81938093e0682024f818a8093e0bfe024f81a38093e1296024f81ef8093e0b46024f82b28093e088e024f82e18093e080a024f82dd8093e10ee024f847f8093e122e024f848d8093e123a024f83138093e0b92024f83008093e0b26024f833f8093e0cce024f83478093e026e024f83098093e0392024f80a48093e04ca024f812780d260a420349802f80d2600a206688127c1a24049f09350127c2364049f063b0127c1a14049f09850127c0bfc049f09950127c19dc049f0231012740d1e12e20347829e8164a04eb082d013ac209c04eb081d013ac208404eb0825013ac20a404eb082f013ac208c04eb08b3013ac22dc04eb081b013ac251c1055017d8314805f60c7a017d8316805f60256017d842f805f600d2017d807b805f6030a017d8078805f604ea017d8461805f6118a017c817fc1a0405ff0609017fc063c05ff04a9017fc15040d11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb84cd8002e1062000b813a8002e1032000b84168002e11ba000b833a8002e0fd2000b83f68002e126e000b81a48002e0fbe000b83f08002e0fc6000b83f28002e0fce000b83f58002e0fde000b83f88002e0fe6000b83fa8002e0fee000b83fc8002e0ff6000b84bc8002e0ffa000b83ff8002e1002000b84038002e101a000b84088002e102e000b840a8002e101e000b804a8002e1326000b84be8002e0c6a000b831b8002e03d6000b831c8002e0c76000b84248002e0922000b83418002e039e000b80c38002e09b6000b80058046602ae011980da8046602ce0119818680466109601198426804661036011984a580466103e011984128046610520119841780466104601198123804660d22) (ReplayFast.packedGroup 2 0x4ac1a34012b0681004ac1844012b04db004ac0c34012b0823004ac22dc012b082b004ac158c012b0141004ac05fc012b0185004ac083c012b01f5004ac0544012b067f004ac060c012b0603004ac114c0679000b83468002e0d02000b82f18002e0bd2000b83088002e1272000b83458002e1066))))
def a13 : List (Nat × Nat) := [(5,0x4ae2550e004201b00a804c024c12207803081200700280100058028009), (74,0x4d426608003fc1b00cf054026012609104401e00c205e02e016c0a004f025012008c028010005802800e), (118,0x2000ff07a03801920c005c02a013009303c010407603801800a0040016), (160,0x8003e41dc0d006482a0126091037819c09e028), (167,0x6dc2c40fe07803981c80d8054029c12609104701e00c2038014008002c014), (168,0x8003e41dc0eb06803241500930408184082028), (190,0x36e17607b033813c07e03c01c80bc056028013c070026010007c02c00e), (291,0x3601a00c9054024c12207f03c019c0c205e02e014009e04a02300a004000e), (295,0x36e0ff06c02a012608e04401e00c204801c00a0040014), (306,0x1b70b103f81d20d806482a012609104701e00c2038014008002c014), (314,0xe84705), (331,0x3fc1c00be05802a013009304881e00b805b02000a0040014), (383,0x3e41b00c6054024c110061028813c090028), (419,0x3e41ec0e506c0324170078), (422,0xdb839c1b00a804982200f407803081780b604801f00a0040016), (423,0x6dc17e0a804981fc0c205b01c00a0040016), (424,0x6dc23e0fe05f02e015009304881e80ec06102f00e0050020), (426,0x8f01780b603e01d808003e016), (429,0x36e0fe05c02a012609104701d80c205b01c00a0040016), (431,0x36e0be054027c12609104701fc0c205b01c00a0040014)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x218341800861296002180ab80086030e0021845e8008613a2002180fa8008611720021810180086004200eb82f3803ae066a00eb8199803ae067a00eb833c803ae026606688010c1844004301cf0010c189c004306810010c07bc004309930010c07ac004306830010c061c004301f50010c09a4004302010010c059c004306350010c2124004304db0010c1a34004305e30010c17a4004300210075c12a401d706130075c150401d706890075c2a1c01d702590075c180401d701690075c08bc01d702330075c0d6401d7068f0075c19dc01d703190075c174c01d706670075c19fc01d70891002d4008e0d1a002383408008e11d2002384728008e0c72002383428008e01d6002384be8008e09b6002381868008e0d22002383148008e0c560023831e8008e069e002380e88008e121a002383168008e0536002380968008e01da002381af8008e06b6002383348008e0c3a002381aa8008e068e0023821d8008e0296002380a78008e066e002382ec819fa002309350008c20240023000b0008c08440023000d0008c1a34002306810008c178c002300110011c1a44004701d10011c008c0283063900a0c1a140283097d00a0c136c0283030d00a0c18ac0283063d00a0c0d3c0283090d00a0c18b40283029b00a0c03b40283026500a0c0d6c0283061d02c8403b60c5200ed8348803b60c7a00ed8316803b6025a00ed8315803b611d200ed8472803b60bce00ed819a803b6066600ed819e803b6062a00ed81a8803b60c3a043a8011c1a44004701d10011c1a34004706810011c178c004706110011c19d40047068b0011c24e4004708dd0011c03b4004709930011c25f4004706350011c18dc004701eb0011c18ec004708490011c1244004706830011c136c0047030d0011c252c004701570011c061c004708bd0011c2744004708b90011c008c028305e700a0c13140283033500a0c0ccc028304a900a0c19e40283066900a0c15040283013300a0c01a40283068900a0c080c028302ed00fa4008e0d06002380c38008e02ce002383408008e09b6002383488008e03a2002383468008e0bc6002382f48008e0c220023849b8008e1266002380108008e0952002383098008e0a82002383448008e05da002385428008e04d2002385438008e04b2002383008008e0c2a002381178008e0466002381ac8008e0d1e0023833b8008e0632002384b78008e124e00238287816b2004304db0010c1a44004301d10010c19d4004308e70010c2394004308410010c1814004304c30010c091c0043084b0010c265c004300230010c00840283085100a0c214c0283067900a0c19a40283038f00a0c11440283060300a0c116c0283045900a0c19fc0283067b00a0c19f4028302ef00a0c221c0283027100a0c0a6c0283010d00a0c0b54057d00ed8346803b60c5600ed80f7803b6121a00ed819d803b606b600ed8132803b60c3a05908008c178c002300eb0008c073c002100eb8346803ae0d0200eb831c803ae0d0a00eb84be803ae09b600eb8186803ae064e00eb8127803ae066a03148008c1a34002306810008c178c002309350008c2364002300110075c061c01d702ff0075c1a0c01d701eb0075c264c01d703270075c07bc01d7034104c240046126a001184048004600160011800680046012a0011813c800460d02001182f180046127200118345800461066001184cd800461062001184168004611ba0011833a800460fd2001183f68004611ae0011808c80046002200eb80f7803ae105200eb84c9803ae0c6a00eb831b803ae03d600eb8424803ae092200eb8341803ae0f9a00eb80ab803ae0f9e00eb840d803ae02fa00eb840f803ae0fbe00eb840b803ae0fc200eb8408803ae0fc600eb8406803ae0fca00eb8403803ae0fce00eb8400803ae0fd600eb83ff803ae0fde00eb83fe803ae0fe200eb84bc803ae0fe600eb83fd803ae0fea00eb83fc81fda012b05e3004ac19d4012b08e7004ac2394012b0841004ac179c012b084b004ac093c012b0993004ac25f4012b0635004ac18ec012b0849004ac265c012b0023004ac0084012b0679004ac19a4012b045f04f040046126a001184048004600160011813c80046001a00118346800460d02001182f1800460c220011849c800460d1600118419800461336001184188004611ba0011833a800460fd2001183f68004611b20011846b8004610820011808c8004609b6001180f780046061a001184c98004610460011831a800460c6e001180f58004611660011842480046092200118341800461036001183e6800461296001183e7800460ac6001180a08004602fa001180b3800460fbe001183f0800460fc6001183f2800460fce001183f5800460fde001183f8800460fe6001183fa800460fee001183fc800460ff6001184bc800460ffa001183ff8004610020011840380046101a0011840880046102e0011840f80046104a0011841780046012a0011830280046118a001184638004602b600118460800460952001184cb800460a82001183448004602fe0011833d80046078600118076800460cf2001180c1800460cfe00118008803ae052e00eb8301803ae08a600eb8075805b601ee033c8008c1a24002306830008c18040023041b0008c19dc002302330008c004402db025500b6c099c02d9018381808060e019a018385428060e04d20a868076c158c01db06250076c1a3401db05ff0076c0cd401db01830076c100401db04030076c25ac01db03df0076c180401db04130076c170c01db067d0076c19fc01db058d0076c162c01d90183833d8060e0c060183822f8060e01d60183807b80cf202ff08e900bfc239402ff021300bfc243402ff058100bfc10d402ff043700bfc0f1c0629017d83e9805f611b6017d846c805f60fb6017d83ee805f60fae017d83ec805f6107a07d0808cc18940233068d008cc1a040233068b008cc18ec0233097d008cc18ac02330327008cc093c02330581008cc17dc02330341008cc0c5402330331008cc05f40cd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xeb8106803ae132600eb80bf803ae027a00eb809b803ae0c6a00eb831b803ae0cf600eb8301803ae024200eb8300803ae01a600eb8248803ae0cf200eb833b803ae129600eb819a803ae0aca00eb81eb81012004305e30010c008c004301cf0010c189c0043068d0010c24d4004308d90010c1a44004300210075c18ec01d7097d0075c18a401d7063d0075c0d3c01d7033b0075c18b401d7035f0075c0a6c01d7012d0075c19a401d7034d0075c0d5401d709850075c080c01d702ff0542400860d22002180e7800860c4e00218346800860d02002182f1800860c220021833a800860d160021849c8008611ba0021826d8008603de002181868008613260021831a800860c6e002180f5800860922) (ReplayFast.packedGroup 2 0x36126a000d8404800360016000d813c800360422000d8006800460d1a00118340800460bc6001183088004612720011846e80046002200218313800860046002180e7800860042009582e5802560b8a009582e480256012a00eb833f803ae0d1e00eb8344803ae112600eb80c7803ae023200eb80fa803ae09b600eb80f7803ae061a))))
def a14 : List (Nat × Nat) := [(6,0x9543800d8054026012609103c01840b805b02b01200700280100058028009), (190,0x1550a56093), (191,0xe006d81fe0f907302dc150093)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66680c2c049c030b068d00c2c2424030b061d00c2c059c030b027300c2c09c4030b062500c2c060c030b063100c2c084c030b063d00c2c18bc030b091700c2c18b4030b00e300c2c0384030b00e700c2c05d4030b08e900c2c2394030b043b00c2c19d4030b068b00c2c24e4030b093700c2c239c030b08dd00c2c236c030b084100c2c1214030b060100c2c0504030b087900c2c25bc030b068f00c2c0a54030b098100c2c0614030f067900c3c0c54030f094900c3c16a4030f044700c3c17ec030f03e300c3c1074030f03e700c3c1a24030f02e300c3c090c030f0a0700c3c045c030f02af00c3c0b3c030f011100c3c0a84030f02a300c3c0b04030f08b100c3c1834030f022b00c3c089c030f002300c3c22e4030f01cb00c3c085c113901858484806160c3a018580b38061602ea01858093806160d1a018580c1806160c6201858109806160c7a0185831780616122e018584748061611ca0185821d80616090a018580a08061612de018583478061613020185831680616052a018584b88061610f2018582418061606ba01858325806160c02018580718061601d20185849c8061611ce0185846e8061608160185820a806160782018581fc8061607f6018581fb806160cee0185834480616129601858223806160462018581718061612d2018581518061605560185815a80616056e0185816f80616030a018783098061e0b22018780c3806860c1e01a1815d8068604a601a1830480686032601a1826481a12030f060b00c3c17d4030f062500c3c0b04030f024100c3c0934030f068500c3c26e4030f068700c3c14a4030f052b0264406160d120185848b806160906018582428061606ba01858325806160c02018582fa80616136a0185812b80616033a0185815d806160d0e018581d18061614d6018583348061600da018580288199a028308e900a0c238c028308dd00a0c235c0283090700a0c165c0283085d00a0c25340283095700a0c0edc0283040b018a4024602b600918347802460d0e009183488024602da00918243802460282009181608024604860091833c80246082600918205802460c960091809d802460cee009180ce8024601220185811880616150a0185815a80a7a030709a700c1c18f40307099300c1c18d403070641031b405d60c720175831d805a60c86016980f7805a60c62021280b3c23a402cf08e500b3c10dc0cf5012781368049e026e01278484819ea009f06910027c1764009f068d0027c013c024f026d0093c04dc024f0909033d4013e0d22004f82ee8013e0d0e004f80b48013e02da004f82ea8013e02b6004f83478013e0bb2004f83468013e119a004f81508013e05be004f815c8013e0856004f84db8013e024e004f80a78013e0c62004f82438013e12fa004f843a8013e1222004f80b38013e050a004f80278195202db08e700b6c239402db060f00b6c077402db03950334405a60baa016980ad805a60d1e016982ec805a60d1a01698466805a605420169815c805a60bba01698343805a60d220169823b805a6026e016980b4805b603b2016d80ee805b60c72016d8334805b61306016d81cf805b6050a016d80d88195202d3047d00b4c18c402d305d900b4c1a3402d3069100b4c11dc02d3013700b4c17d402d305d500b4c056c02d3068f00b4c233402d302a100b4c0b7c02d305dd00b4c059c02d309b700b4c053c12f9016783438059e0d220167831c8059e0c76016780ab8059e0d12016782ea8059e0bb2016783478059e0d1a016784668059e02b6016781508059e056a0167816f8059e150a016780ba80b1a02b7068f00adc24e402b7093700adc23a402b708e700adc223402b7089500adc19f402b7044300adc111402b7067700adc0f6c0b51015781208055e031e015781638055e05b201f480a7c18a4029f063d00a7c04b40c59014b83058052e0362014b817481952028302df00a0c0b640283068700a0c04f4028301f500a0c07ec0283060b00a0c013c028302e9032a404f60d1e013d80ce804f6031e013d8325804f60c72013d820d804f61302013d833b804f60462029e8093c1a44024f09390093c24dc024f08e90093c239c024f0127009ec047c027b0679009ec19f4027b0443009ec04640b5101378474804de11ca0137830e804de04da0137821b819ea026708e70099c238c0267060d0099c06d4026701bd0099c06ec02670387054f4049603c2012580e9804960d22012582e781a1a024708e50091c238c024706550091c2444024703710091c0c3c14350121832a8048601d601218488804860826013a808cc23a4023308e7008cc2684023303df0222403b611d200ed8472803b6024a00ed8091803b60cf200ed833d803b6078200ed8484810e201d708e50075c238c01d706550075c244401d703710075c0bf401d7030f0075c1a0401d7097f0075c264c01d7063d0075c269401d7062f0075c269c01d7091702434025609b60095826a802560d02009584bf81a0a008f045101834011611b20045846b801160bc6030a8021c1864008706110021c0c04008700d30021c07cc0087026901294008e11ce002384718008e070606668010c25bc004306230010c22040043087d0010c19fc004306290010c174c004309930010c275c00430325031b4004612de001183118004611d2001184718004611ba0011846b800460c560011848680046120e0011842e800460022002182d68008613ae002182ab80eda0023063d0008c18a4002306270008c174c002301e9033f400360c1a000d84738003611c6000d80da800360372000d80db800360d06000d8333800360d1e000d849480036063603828005c17b40017068b0005c24d4001709330005c239c001708e30005c21040017060b0005c013c001701af0005c06b4001701a70005c011c001701b10005c010c001700450005c200c001708090005c002c001b01a10006c2274001b000d0008c1834002301b50008c06e4002301b70008c1a0c002306670008c1a3c002309290008c0c6c0705) (ReplayFast.packedGroup 3 0x18783ef8061e0fc2018783f18061e0fca018783f38061e0fd6018783f78061e0fe2018783f98061e0fea018783fb8061e0ff2018783fd8061e12f2018783fe8061e0ffe018784008061e1272018783458061e1066018784cd8061e10620187813a8061e10320187849b8061e126a018784998061e11ce018784718061e0c1a018780db8061e0382018780e48061e101e018784018061e0cce0187840a8061e100e018784908061e070e018784068061e08d6018784048061e04e6016680bec236c02fb08d900bec235c02fb017d00c3c1f3c030f07cd00c3c20d4030f083700c3c1f44030f07d900c3c1f740fa900918347802460d0e009184738024611c6009180488061e0c1a018780e48061e070e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64b0036c0eb400db03a10036c195400db06690036c01b4036b000b00dac2154036b007300264069e040201a7815a8069e00be01a7843880a82034305f500d0c0e9c0343039d00d0c192c0343066900d0c06740343035500d0c080c1509018782e98061e0d1e018782ed8061e0d0e0187830e8061e0fda0187846e8061e0cea018783f48061e02fa) (ReplayFast.packedGroup 1 0x29c17d400a7068f0029c223400a702950029c1a1c00a701d10029c068400a706670029c014c00db01a70036c07d400db01f70036c067400db))))
def a15 : List (Nat × Nat) := [(5,0x1c0054024c12206102c80a0032009), (6,0x2a012609103081740b6028), (8,0xdb85001fa0f906e03341780a804980e0050020), (16,0x1fa0f906e03341780a804980e4050019), (17,0x3701780a8049823005001c), (33,0xe206e03601840bc058028010405a020), (34,0xc80540260126089), (35,0x1820af050027c12608e), (39,0x8083f81e20c105f02f015009304001e80b8028), (41,0x1c007e03801820a8050824c10007f03881700b603e01d80e0050016), (72,0x7f03f01c00c105f02f01700a8050024c10007a038810007c028), (74,0x7141a20cf054024c122028), (117,0x6082c01500a00498134050018), (118,0xe706082f815009302080fc05001f), (140,0x75830417c0bc05d82bc126041), (144,0x6082bc1500a00498134050018), (145,0x6483041500a004e824c050018), (146,0x80830415009302f816c05001f), (147,0x6082f815009303f81e40ee028), (153,0x2020c105e02a014009302e816c09a028), (155,0x5f02e015009303f81e40ee028), (158,0x17c07e03041620a804982000f407103081700a2028), (160,0x8003e41ec0f406082f01700b1054029c126078), (165,0x5c02a014009303c81840b2028), (167,0x6dc0fe03f), (171,0x7f038010007f03d01d80e206102f017009e020), (173,0xfe07e02f81780a804981e807a028), (179,0x3d817c0b8054024c06c028), (180,0xcf06082dc09e037), (182,0x5f02a014009303f81840be028), (186,0xe7830416e037), (190,0xaa8093), (193,0x6082dc082037), (194,0x10006082f816e0a804981fc0ee028), (195,0x2020f906082e015009303f81dc0ba028), (211,0x5841f809c04001f40f405c01e008003a01a)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1849b802c611b600b18059802c6016e00b182f3802c6004a00b1800d802c6013600b18342802c60c9600b1833b802c6012a00b181ab802c6099600b1818e8058a001303150004c256c001309570004c2514001305f70004c2694001309930004c18dc001306350004c19e4001306690004c019c001306250004c1874001307ed0004c2374001306750004c1fa40013017d0004c1f7c001307e10004c1f8c001307e50004c1f9c001307eb0004c1fbc001307f10004c1fcc001307f50004c1fdc001307f90004c1fec001309790004c1ff4001307ff0004c2004001309390004c1a2c001308330004c266c001308310004c24d4001306310004c25f4001306390004c18ec001301e50004c00940013024b0004c00240163068d0058c09ac016302770058c2024016301330058c0b04016302cf0058c02c4020b00b30082c026c020b06010082c19dc020b00f30082c247c020b0105023f404ce100a01338405804ce1292013384a2804ce04ea0133840c804ce126e01338499804ce05360133814c804ce101e01338415804ce102a01338409804ce105e01338406804ce102e01338412804ce100e0133840f804ce1006013380ac8206a020b05f50082c19e4020b06690082c0b2c020b02cf0082c01ac020b00b30082c0144020b00cf0082c199c020b03a70325400260cf2000984d2800260c62000984be800260c720009812580026004a000980f2800260c760009818a8002612b6000984ab80026128a000982fb8002613260009831b800260c4a0009830f800260b2e000982c88002610f20009847f800261206000984b7800260d1e0009814a80026111a000980048041608ca010580798041605c60105816080416059e0105816f80416016201058151804160bf60105804d804160c2a010581f9819da01e709330079c235c01e706890079c15d401e704d90079c134c12590009833c800260496000980128002603ca000983128002608fe000983008002601660009805e80026059e000981608002605c600098172800260d120009834380026084a00098278800260c960009809d800260d020009803f80026001200f380c6800d200cf061d0033c180c00cf00f300b34014e1212005383168014e0cfa0053831e8014e0892005380b38014e0306005383188084a008306270020c18940083061d0020c2424008308e90020c2394008300410029c1a2400a7042b0029c177400a705d50029c176400a706870029c1a3c00a7068d0029c0a5400a708cd0029c223400a7026d0029c04dc00a706290029c10d400a7044d0029c11ac00a7044b0029c11bc00a709930029c19a400a7014b0029c068400a706790029c0c5400a706310029c18dc00a709570029c256c00a7097d0029c0b4c00a706390029c0ba400a7024b0029c195400a702c10029c020400a702d90029c0b7c00a701f30029c0a8c00a706090029c18540af100418313801060c4a0041830e801061212004183f68010611ba0041833a801060fd2004180be801060fbe004183f0801060fc6004183f2801060fce004183f5801060fde004183f8801060fe6004183fa801060fee004183fc801060ff6004184bc801060ffa004183ff8010610020041849c801060d1600418419801061336004184188010604ea0041840c80106126e0041849a801061266004184748010611ca0041830c8010600a6004183468010604da0041813580106026e0041831480106086a0041840480106089a004182338010608d6004182258010608de00418230801061326004182fb801060cd20041833c801060c620041831a801060c6e004181218010612fa0041831c8010603ca0041801280106020a0041844f8010610060041840380106101a0041840a80106101e0041814d80106115a0041809980106058200418341801060596004181678010605b6004180f58010600d60041803380106016200418340801060082018782fd8061e0136018781108061e03160187809d8061e0cee0187812c8061e063a0187830a80fc2020b06690082c0794020b06790082c090c020b068d0082c189c020b06250082c0414030f05d700c3c1a3c030f029500c3c2334030f088d00c3c0b04030f02df0150404160cd20105833c80416004a010580f280416048601058346804160c4a010583438041605a6010580a580416031e010581748041603f60105832a804160406010581038041605b2010580408041600d60105805880416020a02c08029c189c00a706250029c187400a709090029c176c00a705d30029c1a1c00a7068f0029c0a5400a701870029c014c036b006d00dac0684036b01b900dac059c036b01b500ddc060c0377091700ddc18c40377062f00ddc18f4042501b982f8806e60d1e01b98446806e60d0e01b98313806e6134a01b98226806e608de01b98334806e60c6201b9803e806e600a201b984be806e6034e01b9831c806e6031e01f480dac2424036b016700dac060c012101a180b68068603ba01a18226819a200db09370036c24cc00db08e70036c238c00db06670036c248400db03870036c0e2c00db032b02884014e1212005380c38014e0ba6005383478014e111a0053814a8014e0bb6005383438014e0c4e0053830e8014e0fda0053846e8014e0cea005383f48014e02fa005383ef8014e0fc2005383f18014e0fca005383f38014e0fd6005383f78014e0fe2005383f98014e0fea005383fb8014e0ff2005383fd8014e12f2005383fe8014e0ffe005384008014e1272005383458014e1066005384cd8014e10620053813a8014e10320053849b8014e126a005384998014e0bea005382358014e08fa005380b38014e0c620053806f8014e01d2005381398014e101200538029801b6101e006d840a801b6101a006d8403801b61006006d846a801b60542006d8153801b60552006d8036806860cce01a181d2806860caa01a1842b80686035a004a8036c17d400db05f10036c216400db005f0036c014400db06690036c0e7c00db06550036c06b40095) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8310004c09d4001308190004c19a4001307ed0004c2374001306750004c1fa40013017d0004c1f7c001307e10004c1f8c001307e50004c1f9c001307eb0004c1fbc001307f10004c1fcc001307f50004c1fdc001307f90004c1fec001309790004c1ff4001307ff0004c2004001309330004c2694001309930004c0414001308030004c201c001301530004c18dc001306350004c19e4001300670004c1874001305f70004c0c54001309450004c25240013095d0004c255c0013095b0004c00240163046d0058c11a4016300c70058c032c016300cd0058c02c402ab027700aac0b9c02ab068d00aac165c02ab096f03474054e126e0153849a8054e03c6015380f08054e1012015384078054e102a080c8082c18dc020b06350082c054c020b01550082c1a04020b01eb0341403360c3a00cd83f68033611ba00cd833a803360fd200cd80be803360fbe00cd83f0803360fc600cd83f2803360fce00cd83f5803360fde00cd83f8803360fe600cd83fa803360fee00cd83fc803360ff600cd84bc803360ffa00cd83ff80336100200cd849c803360d1600cd841980336133600cd841880336126a00cd814a80336026600cd834780336101200cd8135803360d1a00cd84b78165a019702430065c092c019700f30342402c60c4a00b18160802c6059e00b08063c24cc018f08d70063c0334018f00cb0063c031c020b06890082c15ec020b064b0082c19dc020b05750082c1554020b04e10496402c60cf2) (ReplayFast.packedGroup 0 0x1309390004c1a2c001308330004c266c0013))))
def a16 : List (Nat × Nat) := [(4,0x10006082fc1700ae054029c13c09303f81dc076028), (32,0x2020c105b82a012607f03b80f8076028), (41,0x3d81820b7054024c074028), (51,0x2e015009303f81dc07e028), (54,0xfc07003041500a0049817005001c), (99,0x8003b81d00e406282c015009302080c405e028), (121,0x4001dc0e8072033c18a0b0054024c0e0028), (130,0x1c5054024c0aa028), (153,0xe846af12b839c18a09303f81ec08a03b), (169,0xde06c504981fc0be01f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1005ec0ad4054100bb8343802ee0c4e00bb8334802ee0d1e00bb8446802ee0d2200bb8474802ee11ce00bb8028802ee039200bb8058802ee088e00bb804e802ee0c4200bb82f3802ee054200bb8155801ba016306870058c1a3c0163088d0058c1a440163043f0058c0ff4016303d50058c16ec016306770058c183c016302310058c07d4016302b5014e402760bfe009d84748027611ce009d8223802760b6e04048033c01c400cf068f0033c18f400cf062f0033c245c00cf009d0033c264400cf04870033c17d400cf039d0033c0e7c00cf03a10033c199c00cf00670325402760be6009d8038802760d1e009d84738027611ca009d82098027607f2009d832580276060e009d84fe802760bea009d81ce80276073e009d80338199a00e3063d0038c18bc00e309170038c171c00e303170038c0fdc0909006783438019e00820067832a8019e10aa0067831e8019e0c5e0067848b8019e03920067802b8019e090a006782e68019e0b96006783448019e0d1a006780ce8019e0362006780258019e03fe01f0802bc17cc00af08e7002bc239400af040b002bc105400af03f9002bc19dc00af0689002bc27dc00af0013002bc067400af060f0559401060c7a0041831780106122e0041831380106090a004181fb80106082a0041818b801060d120041817b81a3a003f0917000fc1874003f0167000fc1a44003f0679000fc0c54003f0945000fc2524003f0957000fc256c003f0041000fc015c003f05bd000fc170c003f0483000fc1214003f0a4f000fc2944003f060f000fc1484003f0621000fc1674003f05f5000fc0e74003f03a1000fc1804003f0655000fc1a1c003f0685000fc1a3c003f0667000fc192c003f001f0033c072400cf08550033c064400cf00590033c0bcc00cf068d0033c164400cf060b0033c07e400cf01ff00254016603920059844680166150a0059810380166034e00598083802e200af0939002bc24cc00af08e9002bc239c00af08e5002bc238c00af08dd002bc236c00af08d9002bc235c00af0627002bc173400af05cf002bc171c00af05cb002bc1a2400af068f002bc1a3400af088d002bc233400af057f002bc241c00af085d002bc0edc00af0057002cc121c00b30307002cc268c00b3041b002cc179c00b3034b01a14015e0d0e0057849c8015e1266005784748015e11c6005782fa8015e073a005781cf8015e0742005783338015e0caa005783258015e03920057842a8015e0362005780ce8015e040a00578104807c2008306790020c245c0083061d0020c059c008306910020c24e4008309350020c24cc008308e90020c238c008308dd0020c235c008306690020c010400af0627002bc173400af05cf002bc171c00af05cb002bc1a2400af0687002bc1a3c00af068d002bc223400af026f002bc233400af0809002bc15fc00af0907002bc217400af03b7002bc016400af00570033c17d400cf00670038c033c00e3064b0038c0eb400e303a70038c195400e306670038c072400e300510038c215400e302050038c035c00bd006784748019e11c6006784998019e1272006783488019e0b96006782e38019e0d1e006783468019e119a006782bf8019e120e0067842e8019e111a006782e68019e0d12006782e78019e0c4e006783348019e02ce006783458019e1066006784cd8019e106200678033801c60c1e00718038802760b76009d8412802760c42009d8417802761056009d811380276013a00b18151802c6055e0a06802bc1a1c00af0669002bc19e400af08e7002bc238c00af0487002bc052c00af0601002bc106c00af064b002bc04ec00af001b002bc021400af019d002bc17b400af00b3002bc02f400af00bf002bc030c00af0207002bc00dc00af004b002bc01bc00af01f1002bc015c0163060d0058c0e1c0ccd0059846b8016611d2005984718016612660059849c801660d22005982e5801660b8e00598347801660d1a00598466801660afe005984838016610ba0059846e80166076e005982e7801660d0e005982e6801660d1200598313801660cd2005980b3801660d1600598419801661336005984188016601760059811d8016610560059841780166104a005980388016600ce005982438016608360059832580166010a00588038c1fb400e308dd0038c19d400e307e90038c05f400e307df0038c1f8400e307e30038c1f9400e307e70038c1fac00e307ef0038c1fc400e307f30038c1fd400e307f70038c1fe400e307fb0038c25e400e307fd0038c1ffc00e308010038c201400e3080b0038c1a4400e305c70038c1a3c00e305cb0038c1a3400e308cd0038c173c00e306870038c173400e306890038c189c00e309390038c1a2c00e308330038c266c00e308310038c09d400e308190038c24dc00e309330038c183c00e301250038c16ec00e3080f0038c188400e308150038c204c00e3080d0038c205c00e308070038c207c00e308030038c206c00e301c10038c06ac00e3021f0038c0a8400e302b901404019e0bea006783438019e1272006784998019e11d2006784718019e00b2006781d68019e074e0067832a8019e0cce006780d88019e03920067842a8019e03ee006781048081200b30687002cc19a400b3064b002cc006c00b3019d002cc0cf400b30071002cc036400b30203002cc00dc00b30aad002cc07d400b305e5002cc016400cf060d0011401060cd20041833c80106122e00418348801060b7a004182e180106090600418242801060c1e004182ce801060bea004183008010606ba00418347801060c960041800d80106067a00418038801060186004181018010601660041805c8010601360041833b80106083a0041834480106048a00418342801060a2e004183438010605ee004180ce8010603ea0041801b801060c1a004180e4801060bca00228004c1874001300530004c2424001308e90004c2394001300670004c0104001301850004c26940013044d0004c112c001300090058c10d4016301830058c18c40425) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x65849c801960d1600658419801961336006584188019604ea0065840c80196126a0065824280196132200658243801960b9a006582e5801960d0e006582fa801960d12006583468019604de0065840480196017e0065805880196033a0065832580196075a006581d3801960caa006583338019603620065842a8019600a20065802f8019600ca004a8058c1a3c016306910058c172c0163068d0058c2334016305cd0058c1a24016305f50058c1a1c016306270058c2234016309170058c23a4016308e70058c02ec016306670058c0e94016306550058c06c4016300b10065c02f4019706210223402fe126e00bf8499802fe038200bf80db802fe100600bf8407802fe100e00bf840a82032017b) (ReplayFast.packedGroup 2 0x1960cd20065834780196111a0065848b801960c3a006580b3801960d22006583f68019611ba0065833a801960fd2006580be801960fbe006583f0801960fc6006583f2801960fce006583f5801960fde006583f8801960fe6006583fa801960fee006583fc801960ff6006584bc801960ffa006583ff801961002))))
def a17 : List (Nat × Nat) := [(4,0x30416e0a804981fc0ee028), (15,0x1820be05d82e015c0a8053824c0fc07702000f807603801900a004c016), (32,0x1b707f830417c0b805782a014e0930408184080028), (43,0x1b706082c415e0a8053827c12608003e81840780280100074028011), (44,0x1f80bb057027010007d03d01840bc05001f00ec06002f013008003a00e), (50,0x3f01820be05d82e01600af054029c13c09303f01dc08003e01d80e0050016), (51,0x6dc1fe0c105f02e015e0a8053827c12604001e00e0050016), (56,0x36e0ff07e830417c0b8057829c126040), (78,0x2020ff05f02f01760b005782a812608e), (94,0x7e038010007d03d01d00c205c02c0140078020), (95,0x1bc0d5e25704981f40c205d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7180c1801c6122e0071821b801c60cfa007182c0801c60d1a0071817a801c6119a00188033c239c00cf08e50033c0e8c00cf051b04d140196134e0065831e8019613260065831b801961272006584748019611c60065846e80196122e0065808c801961296006584a98019612a20906800cc112c00330909000cc2394003308e9000cc060c00330437000cc16040033068d000cc220c00330439000cc0f24003309a7000cc18f400330993000cc173c00330009000cc238c0033011d000cc019400330921000cc11cc0033091f000cc199c00330051000cc019c00330143000cc0a44003300190038c0a1400e305ed0038c182c06e10067833b8019e0c6e0067846d8019e11ae006780698019e01a2006783448019e0c96006782af8019e09c6006782bb8019e0aea006784a78019e0c26006782a38019e094a006780f58019e06a6006782f280c8200cb011d0032c268400cb05f30032c112c00cb09090032c239400cb08e90032c060c00cb04370032c160400cb068d0032c220c00cb09a70032c18f400cb09930032c18dc00cb04390032c0f2400cb05cf0032c17fc00cb00090032c24e400cb08e30032c237400cb08db0032c236400cb04890032c0ebc00cb03b10032c0eac00cb06550032c192c00cb06670032c014400cb08550032c00dc00cb06770032c006400cb01430032c035400cb06890032c157c00cb00610032c1a1400cb001d0032c0d1400cb04050032c0f5c00cb094b0032c254c00cb09510483401860c4a0061849c80186126e0061828b8018609ba006182df801860aee006183108018612c205a6800cc195400330667000cc21540033068d000cc18d400330147000cc052400330291000cc29140033005f000cc0a1c003300190030c057c00c306830030c07ac0d0100378068800de0026003780a1800de02920a44800bc112c002f0623000bc0024002f0909000bc1fb4002f08dd000bc19d4002f07e9000bc05f4002f07df000bc1f84002f07e3000bc1f94002f07e7000bc1fac002f07ef000bc1fc4002f07f3000bc1fd4002f07f7000bc1fe4002f07fb000bc25e4002f07fd000bc1ffc002f0801000bc24e4002f068b000bc20cc002f099b000bc20c4002f0275000bc2064002f0937000bc24d4002f0933000bc23a4002f08e5000bc1804002f040b000bc104c002f0415000bc19dc002f0689000bc08c4002f0017001bc269c006f0183001bc11ec006f0471001bc0be4006f063d001bc10dc006f0439001bc04ec006f0993001bc1604006f03f7001bc0fe4006f0881001bc0414006f068d001bc0c1c006f0803001bc2334006f0669001bc201c006f0035001bc0474006f0143001bc0a44006f02b3001bc2774006f029d001bc0a8c006f01a9001bc22ac006f0809001bc203c006f08150406400d611d200358473800d6088a067c800fc269c003f063d000fc264c003f0637000fc18d4003f0639000fc19240c750017820a8005e0d12001782058005e0cee001781188005e0826001783258005e0c02001782e78005e0896001783118005e1212001784748005e11ca001783188005e002e001f821d8007e0872001f82c08007e0426001f83468007e0c7a001f85318007e05e2001f84668007e0c5a001f83178007e0caa001f848b8007e14d6001f85288007e0cce001f83348007e00a2001f80098007e10aa001f80308007e0152001f81548007e0146001f808480a8a002f0631000bc1054002f0689000bc102c002f0677000bc08c4002f0413000bc192c002f0601000bc173c002f0625000bc112c002f0623000bc19d4002f068b000bc0f04002f03fb000bc007c002f0993000bc25f4002f017f000bc18d4002f0105000bc18e4002f063b000bc1a34002f0193000bc145c002f02f1000bc2334002f05bf000bc1884002f02a3000bc0a94002f02b7000bc094c002f09b5000bc08fc002f0239000bc05ec002f021f000bc0884002f08b9000bc00d4002f0037000bc0854002f0843000bc005c1131001f82e78007e0c4a001f84848007e0c52001f831e8007e14c6001f82188007e0c5a001f83178007e0caa001f82de8007e14d6001f83078007e0a36001f83338007e0cd2001f80098007e10aa001f80958007e00720ab08004c2424001308e90004c23940013061d0004c014c00130009000fc1a44003f044f000fc059c003f043b000fc060c003f00df000fc03a4003f00e7000fc0384003f00e3000fc18c4003f0213000fc18f4003f062f000fc245c003f001f0032c01c400cb068f0032c223400cb00670032c19a400cb00650042c102c010b04130042c0fec010b06770042c192c010b00850058c173c01630a4b0058c29ac016304830058c16f4016306550058c199c016305f50058c183c016308550058c004c15610085849c8021611ba008584848021611d20085830e8021611ca00858004802160d2200858227802160876008580298021602ce008580c18021601be008580748021601ce008580708021601c6008583188021604260085831e802160c5e0085800f8021607820085847380216122e00858038802160d1e008584468021600ce008580328021607ee00858223802160b46008584a5802160c420085820a802160d1200858205802160cee00858118802160826008583258021607f600858300802160cd2008583f6802160cea008583f48021602fa008583ef802160fc2008583f1802160fca008583f3802160fd6008583f7802160fe2008583f9802160fea008583fb802160ff2008583fd8021612f2008583fe802160ffe00858400802160d1600858419802161336008584188021604ea0085840c80216126a00858471802160d0e0085802080216010a00b180ce802c6016200bb8306802ee039200bb805f802ee0cce00bb8404802ee070e00bb81d2802ee04de00bb823c802ee0d1a00bb84b880c4a016306870058c1a3c016306910058c18740163029f0058c0ad4016302b70058c07d4016301f10058c26d40163060f0058c09f4016305bd0058c172c0d19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x62f0030c19f400c306770030c18f400c300510030c004c00c309930030c084c00c3097d0030c291400c306370030c10dc00c3063b0030c0a2c00c302a90030c160400c305170030c15b400c3068d0030c16fc00c308850030c188400c305a70030c251c00c300850030c0bc400c300610344402160d1a00858466802160c46008581438021605460085830980216046200f2800cc112c00330067000cc19a400330017000cc188c00330909000cc23a4003308e5000cc060c00330437000cc10e4003303c9000cc160400330065000cc1a340033067d000cc0bd4003308cd000c401c6089600718033801c60cd20071800b801c60b9e00718311801c6121200718474801c611ca00718240801c60912) (ReplayFast.packedGroup 2 0x2f044b000bc188c002f0009000bc2424002f0939000bc24dc002f08e9000bc2394002f0625000bc173c002f0017000cc019c00330669000cc01c4003303af000cc0ec4003303ab000cc19540033064b000cc199c00330855000cc006400c306310030c264400c309170030c247c00c3))))
def a18 : List (Nat × Nat) := [(4,0x1820b7054024c0ee028), (11,0x3fc1c20c105b82bc15009303e80f0050020), (15,0x73c182041), (26,0x2f81780aa054024c074028), (27,0x20008203e01e00e005a02000e8068028011), (50,0x73030417c0bb05c02bc126041), (51,0x1fe0e106082f813e093)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d818a800761292001d81e4800760b52001d80b3800760306001d8318800760426001d831e800760c5e001d848b80076088e001d82fd8007607c6001d820e800760d12001d8171800760486001d816280076059e00b6800bc188c002f0009000bc2424002f0939000bc24dc002f0935000bc23a4002f08e7000bc2394002f08d9000bc112c002f0017000ec1a44003b001d0014c014c005301670014c10ec005302950014c060c005300190014c04b4005303c10014c0fdc005303f90014c0fec005306310014c18040053040b0014c104c005304150014c0284005302130014c192c005306890014c18f40053009f0014c0b8c0053062f0014c0b0c005309170014c183c005301e50014c111c005306850014c16a4005309690014c131c005304c90014c1814005304a1049740076002e001d8348800760896001d84848007611d2001d847280076003a00298300800a6081600298209800a6082a00298325800a600520085831880216013e008580428028e029e00a381098028e087200a381fb8028e07f200a380508028e025e00a3833e8028e122e00348050c239c014308e50050c276c0cd1009f833b8027e0d12009f81188027e05c6009f816d8027e013e00a18317802860c7a00a184be802860c7200a181208028603260252804fc0b7c013f02cd004fc19dc013f0623004fc23a4013f08e7004fc245c013f00b1004fc028c013f00a1004fc17ec013f086f004fc111c013f0621015140216002e0085800e802160052008583188021608160085833b80216082a00858344802160462008583488021605c600858209802160c96008583008021608960085831180216001200858484802160fda0085846e802160cea008583f48021602fa008583ef802160fc2008583f1802160fca008583f3802160fd6008583f7802160fe2008583f9802160fea008583fb802160ff2008583fd8021612f2008583fe802160ffe0085840080216127200858345802161066008584cd8021610620085813a8021610320085849980216010a009f83148027e0c7a009f82188027e0c5a009f83178027e052a009f848b8027e0586009f81628027e0c2e009f80c08027e0d0a009f804f802ee0bf600bb8058802ee014600bb8156802ee053e00bb8151802ee119a00bb8450802ee0d1a00bb8401802ee0bb600bb8403802ee14a200bb80a9819a2016308e70058c238c016305e50058c004c016306670058c0eac0715009f831e8027e0c5e009f848b8027e0d22009f83168027e052a009f83148027e0bfe009f83118027e0fda009f846e8027e0cea009f83f48027e02fa009f83ef8027e0fc2009f83f18027e0fca009f83f38027e0fd6009f83f78027e0fe2009f83f98027e0fea009f83fb8027e0ff2009f83fd8027e12f2009f83fe8027e0ffe009f84008027e1272009f83458027e1066009f84cd8027e1062009f813a8027e1032009f849b8027e126a009f84998027e11d2009f84738027e088e009f82008027e0b52009f82f38027e067e009f84a48027e0cd2009f84bd8027e02a6009f82ed8027e100e009f85318027e14d6009f84018027e0caa009f83338027e0396009f801c8027e00a2009f814f8027e0556006e8042c1a44010b02e30042c23a4010b08e70042c2394010b02130042c25f4010b04390042c18e4010b03f70042c0904010b02c50042c1884010b02950042c11040cf900298348800a6082a00298344800a605c600298209800a60c0200298225800a6001200298484800a60fda0029846e800a60cea002983f4800a602fa002983ef800a60fc2002983f1800a60fca002983f3800a60fd6002983f7800a60fe2002983f9800a60fea002983fb800a60ff2002983fd800a612f2002983fe800a60ffe00298400800a6127200298345800a61066002984cd800a610620029813a800a6103200298499800a611d200298472800a6134e002980c1800a608f600298238800a60c7a0029821c800a60276002984c9800a607ee002981fc800a6110200298082800a6006a00298183800a610060029808f800a60cd200298403800a60286002980a9800a605ae00f4800ec005c003b0691000ec112c003b0009000ec2424003b07ed000ec2374003b0675000ec1fa4003b017d000ec1f7c003b07e1000ec1f8c003b07e5000ec1f9c003b07eb000ec1fbc003b07f1000ec1fcc003b07f5000ec1fdc003b07f9000ec1fec003b0979000ec1ff4003b07ff000ec2004003b0939000ec1a2c003b0833000ec266c003b0831000ec09d4003b0819000ec24d4003b0933000ec23a4003b08e5000ec0064003b0629000ec10e4003b0993000ec0f04003b0105000ec25ec003b0803000ec176c003b0807000ec0074005302e70014c01940053067d0014c047c005300850014c1224005303a30014c0ebc005303b10014c0eac005306690014c19540053064b0014c199c005301530014c0144005308550014c2204005300f50014c0b24005302cb0014c0b5c00530a450014c01ac0053002900a140216002e00858348802160cfa0085814a80216023e0085817380216089600858004802161212008584728021611c6008584908021608e60085848f802160cce0085833b8021600c20085807a8021605920085816a8021605ae008580428027e0caa009f827a80dc2010b067d0042c2154010b08810042c050c010b00d10042c192c010b00710042c0144010b010d0042c027c148900718473801c611ca00718334801c6066209da8030c24e400c3068b0030c20cc00c3099b0030c20c400c302750030c206400c308e70030c239400c3060f0030c054c00c309a30334400760c62001d84c8800760902001d84be800761242001d848b80076123e001d81d180076075e001d81d8800760c72001d8333800760cfa001d833b800760cd2001d832a800760c96001d80f280076003a00618028801860026006180978018610aa006185228018600ea006a800cc242400330183000cc18c400330991000cc084c00330917000cc18bc0c79) (ReplayFast.packedGroup 3 0x2c5004fc1a34013f02df004fc23340545008584728021611d20085848480216052a0085800e802160872008580c1802160c6200858109802160c7a0085831780216122e0085821d802160c0200858312802160cf2008583118021600120085849c80216126e0085849a8021611ce0085820e80216083600858344802160c960085817180216048600858162802160596008581678021600520085805a802160166008582fd80216020e0085807280216088e008582d4802161292008584bd802160bb6008585288021600de06688014c179c0053001b0050400760c02001d8312800760cf2001d8311800760012001d8484800761272001d849b8007611d2001d84738007611ba001d846d800760bee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa380c18028e0c6200a381098028e0c7a00a383178028e122e00a3842f8028e0c0200a3804f8028e0c9600a382138028e005200a382158028e016a00a385358028e14a200a3808b8028e0cce00a383348028e00a20110804fc1894013f0623004fc0024013f0909004fc1094013f03b1004fc1a24013f0483004fc0b8c013f0231004fc176c013f) (ReplayFast.packedGroup 1 0x28e0cf200a3833b8028e013600a384728028e11d200a384848028e052a00a3800e8028e0872))))
def a19 : List (Nat × Nat) := [(11,0x1c20c105b82bc15009303e80f0050020), (12,0x1c20c105f02dc160037), (14,0xc105f02dc1620ae054029c12607f03e81e807c028), (20,0x7082f815009301780a002200f), (48,0x36282f81500a004981fc0be028), (56,0x7082f815e0a8049824405001e), (66,0x3841820be05b82c415c0ad054024c0fe07d01f00ec050020), (79,0x1c20c105f02f016e0b1054024c12207f03e81e80dc04001f00f005a028), (80,0x38417c0a8049823805001e), (81,0x70830417c0b705882b81580a804981fc0fa06e01f00f0076028), (88,0xe106082f015009301680a002200d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x449003bc112c00ef044f003bc264c00ef0669003bc19f400ef0679003bc1a4400ef0105003bc0a5400ef0803003bc201c00ef0153003bc013400ef02cf003bc0b5400ef02dd003bc0b7c00ef0079003bc18c400ef097d003bc18e400ef024b003bc009400ef0077003fc01ec00ff064b003fc01fc02750077833e801de052a007782fa801de11ca00778471801de00ee008380288020e0caa008380878020e06e2008384308020e10ca008383058020e09ea008383468020e05c20284803dc19e400f708e7003dc238c00f70667003dc248400f7038b003dc0c6400f70075003dc19dc00f70627003dc026c00f7047f003dc18040169007982fa801e611ce00798471801e608c60079809a801e600f600798041801e60cce00798325801e600ea038a800bc003c002f0001000bc2424002f0017003cc248400f30917003cc199c00f3062f003cc18f400f300790043c060c010f007b0043c0234010f00a30043c01c40c95007982fa801e6121200798474801e611ca00798318801e604260079821b801e6087200798051801e6078200798043801e60902007981fc801e6082600798050801e600f2064a8043c24e4010f09350043c173c010f05db04bd4005e0c46001780078005e0002001782fa8005e002e008784848021e0166008784c88021e0906008782e78021e0856008783488021e0d120087814a8021e010e009f82098027e0836009f833c8027e0146009f833b8027e0252009f81218027a010f05f50043c239c010f08e50043c238c010f064b0043c04ec010f007f0043c021c016f0669005bc199c016f09a3005bc149c070d00b382fa802ce121200b3849c802ce126a00b38474802ce11ca00b380c1802ce086e00b3821c802ce014600b381e0802ce016600b784bd802de0bb600b78244802de082600b781fc802de0c9600b7804180282016705f50059c173c016700670059c1224016706690059c104c0167008303254005e12120017833e8005e00a6001780428005e122e001782e78005e0b0e001782418005e0306001780328028a001f09090007c21dc001f08930007c2234001f09810007c2254001f067d0007c05d4001f06770007c1124001f0a67005140006001200018484800060fda0001846e800060cea000183f48000602fa000183ef800060fc2000183f1800060fca000183f3800060fd6000183f7800060fe2000183f9800060fea000183fb800060ff2000183fd8000612f2000183fe800060ffe0001840080006127200018345800061066000184cd8000610620001813a8000610320001849980006002e0001833c800060002000f83018003e134a000f82268003e0892000f82278003e1326000f83348003e0cfa000f83488003e020a000f814a8003e1006000f84038003e02a6000f8007802ce009a00b38164802ce059600b3816a802ce05be00b38039802ce0bce00b3800d802ce004a00b38325802ce0c7200b38342802ce076200b3804a802ce12fa00b381ab802ce0c6200b382f2802ce08c600b38173802ce00ea00b38028802ce148a00b384318043a00eb0623003ac239c00eb08e3003ac199c00eb0387003ac0c6c00eb0319003ac183400eb0683003ac19dc00eb0235014f401ce0cd20073849c801ce0d1600738419801ce133600738418801ce04ea0073840c801ce126e0073849a801ce11ce00738471801ce003a0073819e801ce00d6007381d8801ce00aa00738028801ce101e00738333801ce102a00738490801ce070e00738406801ce0a1200738404801ce0d060073801d803aa009b02950026c0af4009b00f50026c092c009b06310026c18e412f9001d8334800761272001d8345800761066001d84cd800761062001d813a800761032001d849b80076126a001d819e8007600d6001d802a8007600a2001d8407800760cce001d840a800760756001d8406800760276001d801d82022001f09390007c1a2c001f08330007c266c001f08310007c09d4001f08190007c113c001f06910007c1134001f06690007c1fb4001f08dd0007c19d4001f07e90007c05f4001f07df0007c1f84001f07e30007c1f94001f07e70007c1fac001f07ef0007c1fc4001f07f30007c1fd4001f07f70007c1fe4001f07fb0007c25e4001f07fd0007c1ffc001f08010007c24cc001f09a50007c264c001f01050007c200c001f08070007c054c001f04490007c19f4001f06030007c19e4001f00090007c2424001f09370007c24d4001f06010007c1194001f04690007c18c4001f097d0007c18e4001f024b0007c0094001f09d50007c0b2c001f02cf0007c0cf4001f006b0007c02d4001f00550007c0144001f009b0007c203c001f06670007c19dc001f08150007c0ac4001f080d0007c04ec001f003b040440006002e0001833c80006001200018484800060cea00018345800061082000180518000603060001800c800060c6200018109800060c7a00018316800060c5e000180948000610be0001848b80006003a00018348800060b9e000180338000614c60001853580006090600018334800060caa000183338000606ba0001843e8000600720001842a8000600a200018325800060052000180378000600e60001803a8000601ee0001802580006009a000185228000600be00018078800061086000180008003e001e00b380e5802ce037e00b382fb802ce132e00b38193802ce033e00b38346802ce0352089c8051c23a4014708e50051c10dc014704390051c0f2406290085849c80216126e008584748021611ce0085833e80216122e00858222802160886008584b5802160c4205a8800ec005c003b0679000ec2424003b08e9000ec2394003b0295000ec0074010b04390042c060c010b085f0042c18c4010b02130042c18f4010b062f0042c245c010b00850051c19dc0147009b0051c028c016702430059c1a240167042b0059c109401670a630059c29ac01670a510059c192c016706550059c199c016706690059c02c4016708550059c014401670a450059c044c0221) (ReplayFast.packedGroup 3 0x24b0007c0094001f000f000bc0cf4002f006b000bc0154002f0051000bc203c002f0667000bc2054002f0921000bc2034002f0809000bc229c002f003b000bc07dc002f0655000bc1834002f03a501c34003e111a000f82fa8003e00fa000f80408003e00f6013a8000c0024000309090000c1fb4000308dd0000c19d4000307e90000c05f4000307df0000c1f84000307e30000c1f94000307e70000c1fac000307ef0000c1fc4000307f30000c1fd4000307f70000c1fe4000307fb0000c25e4000307fd0000c1ffc000308010000c24e40003068b0000c20cc0003099b0000c20c4000302750000c2064000309330000c003c00030001000bc17d4002f0017003bc180c00ef09a5003bc113400ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f70007c1fe4001f07fb0007c25e4001f07fd0007c1ffc001f08010007c24cc001f09930007c0414001f08030007c201c001f06690007c1a1c001f01dd0007c0b94001f02950007c19e4001f09390007c1a2c001f08330007c266c001f08310007c09d4001f08190007c24dc001f09350007c239c001f08e30007c18c4001f097d0007c18e4001f) (ReplayFast.packedGroup 1 0x7c1fb4001f08dd0007c19d4001f07e90007c05f4001f07df0007c1f84001f07e30007c1f94001f07e70007c1fac001f07ef0007c1fc4001f07f30007c1fd4001f))))
def a20 : List (Nat × Nat) := [(0,0x3841820b7054024c0fa028), (7,0x36c17c0b004b823c0e006082e015c0a804f024c0fe07d02000f8076028), (14,0x1b1423c0e106082e015009e04982400bc03e01d80a004000e), (38,0x36c17e07f01fc0fa07602f00f807602f), (57,0x1b1423c0e106082e01600a804f024c0bc03e01d80a004000e), (58,0x17c05e02a0140093048823410007d03d00f005001c), (60,0xbe030417e0a804981f40f404101e00a004201f), (66,0x7f03f01820be054024c074028), (81,0x2f81700b705702a0126036), (89,0x1c20c105f02f016e0a80498104050021)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778343801de0d2200778042801de052a00778097801de05ca007780ee801de05860077816c801de05be00778542801de03ee00778150801de027a007780b2801de0c16007780d8801de10f200778344801de0d0200778346801de0a82058e8037c003c00df06670037c248400df00310037c242400df00090037c000400df004f0037c121400df06230037c01b400df039d0037c19a400df03a70037c192c00df03a50037c195400df05f50037c18c400df06870037c1fb400df08dd0037c19d400df07e90037c05f400df07df0037c1f8400df07e30037c1f9400df07e70037c1fac00df07ef0037c1fc400df07f30037c1fd400df07f70037c1fe400df07fb0037c25e400df07fd0037c1ffc00df08010037c24e400df068b0037c20cc00df099b0037c20c400df02750037c206400df041d0037c102c00df06890037c19e400df00a30037c0bdc00df019d0037c006c00df01310037c05d400df02130037c21f400df00390037c260400df006b0037c080c00df00550037c0cf400df01dd0348401ae126e006b849a801ae1266006b8542801ae03e2006b80e9801ae03ae006b80d6801ae101e006b8404801ae1006006b840a801ae101a0806802ac18f400ab062d002ac217c00ab0669002ac188c00ab0203002ac082c00ab02b5002ac01bc00ab00f1002ac042c00ab05f7002ac0a8400ab0327002ac23340d19004f83338013e0c46004f80368013e073a004f83348013e074e004f83258013e074a004f832a8013e0bea004f84908013e0d0e004f83138013e009e005582e5801560b9a00558346801560d12005584668015603620055844280156033a0055814280156052601f08027c189c009f06230027c1a44009f00850027c0a54009f012f0027c0774009f004f002ac0b0c00ab0689002ac0b6400ab019d0542400c6001e00318000800c60d0e00318311800c6001200318484800c612720031849a800c611d200318472800c6030600318449800c605f60031821b800c6087200318051800c6078200318032800c60cfa00318018801560cce0055849080156002e005582fa8015608fa005581d280156074e005581ce801560caa00558325801560cd20055844080156023a0055802a801ae0d22006b84bd801ae052a006b80ee801ae0c3e006b807a801ae05ae006b816c801ae05be006b80a1801ae01a2006b806a801ae0cee006b8344801ae00ba006b80fb801ae0542006b8305801ae035e006b843c801ae0b1e006b82a081a0200bb0667002ec183400bb01c5002ec008c00bb031f034140156110200558333801560d0e0055817d801561126005582c0801560d1a005584668015603620055814280156052200558149801560572005580a18015601a20055806a801560cee00558344801560abe0055801d801560c1a005580e28015600460055818f81a0a00770625001dc188c007701f7001dc0a840077060f001dc18840b7d00318484800c6001e003180c1800c6014600318472800c611d20031821c800c6078200318032800c60cfa003184d3800c60c7a003184c9800c60c6e0031831a800c6086e00318000800c60d0e0031817d800c6112600318004800c60be200318047800c603920031801d800c608fa0031823d800c608e60031801880156023a0055802880156004a00558348801560b020055834680156119a005584418015600aa005d832580176075a005d832a8017610aa005d80d88017600be005d814580a1200ab068d002ac220c00ab08cd002ac17c400ab0893002ac188c00ab0049002ac017400ab0149002ac0a2c00ab02a9002ac050c00ab0287002ac0a7400ab00d5002ac184c00ab0615002ac1a2400ab055f02bd400c6007600318239800c608f600318000800c60d0e003180e4800c6011e003182f8800c6121200318007800c6030600318051800c611ca00318474800c60872003181e0800c600ca0031833e800c6134e0031831e800c613260031831b800c60c6a0031821b800c6112600318004800c611ce00318334800c6073e003181d0800c60caa00318325800c610aa00318018801560b020055834880156023e005580248015600b6005581648015601ea005583078015603b2005581c780156067e06848024c24e4009308dd0024c1794009300130024c0054009306770024c1a0c009304970024c252c009303d70024c153c07e10031832a800c610aa00318440800c60d0e003180e4800c6011e0031817d800c6112600318346800c6119a003180d8800c6050a00318144800c6051600318149800c600920031806d800c6006201f0801dc000400770687001dc023c00770909001dc003c00770183001dc028c007708e5001dc23a400770439001dc0f0400770065001dc19f4007709a7001dc18f400770993001dc18dc00770437001dc0bec00770893001dc002400770937001dc24d4007708e7001dc00ec00ab0669002ac0c1c00ab09a3002ac0fe400ab0331002ac0cfc00ab060f002ac192c00ab013b002ac1a1400ab0525002ac16e400ab0855002ac064400ab0489002ac2acc00ab091f002ac004c0ced003b8343800ee0392003b8047800ee0be2003b817d800ee1126003b8028800ee004a003b8348800ee0b02003b8346800ee05a6003b8466800ee1106003b80a5800ee05d2003b8142800ee0caa003b8145800ee10aa005e8012c0144004b011d0012c0724004b008f0012c17c4004b02fb0012c224c004b06230012c1894004b02950012c0774004b00f50012c0b24004b02df0012c017c004b087101504003e0002000f83438003e0c46000f80048003e1212000f83018003e134a000f82268003e0892000f82258003e089e000f83348003e0cfa000f833c8003e0d22000f84468003e052a000f81728003e03ba000f80268003e0592000f81658003e059e000f816c8003e05be000f80078009608da002582318009600f20025800b800960be2002580e48009600a20025802f8009610e202a0800bc239c002f08e3000bc199c002f006d000bc1834070d) (ReplayFast.packedGroup 3 0x69813a801a6103200698035801a60c12006980cd801a6033a006980c8801a6032e00698340801a60d120069831c801a60d0a00698341801a6082a006984be801a60aba0069833c801a601460069831e801a6003600698098801a6007200698316801a60c5e0069804d801a600d200798307801e60b7a007982df801e60b0e007982d1801e612960079829d801e60aa2057c8034c19e400d306690034c1a1c00d301f70034c01a400f301b1003cc030c00f3068d003cc02e400f305f70193401de00de0077833b801de112a00778007801de0cce00778490801de006200778484801de001200778000801de009e00778242801de0c4600778036801de073a00778334801de074a0077832a801de0bea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6981d2801a60caa006982fa801a60c6200698343801a60fda0069846e801a60cea006983f4801a602fa006983ef801a60fc2006983f1801a60fca006983f3801a60fd6006983f7801a60fe2006983f9801a60fea006983fb801a60ff2006983fd801a612f2006983fe801a60ffe00698400801a6127200698345801a61066006984cd801a61062) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x698007801a60cce00698490801a6006200698484801a6001200698000801a6009e00698242801a60c0200698311801a600da006981ce801a60cd2006981d3801a60c96) (ReplayFast.packedGroup 0 0x69803b801a60c4a00698037801a60cee))))))
def a21 : List (Nat × Nat) := [(7,0x30417e0b7054024c0fa028), (11,0xfc07003041780a8050024c05001c), (18,0x3f81f40ec06102080ec03e01d), (24,0x30416e0a804981f4082028), (29,0x5f02c010007f83b81c00be04001f40e806102e0160078020), (36,0x7303141780b005782a0126045014007402200d), (39,0x4041c00c105f02a012607d03b017005001c), (42,0x36e16107f82a013c09304001f40ec05c01f00f0070037014008002c00e), (46,0xbc05682a012607d030817405001c), (52,0x2c00c105b82a012608003e817005001c), (53,0x3781abc2c00e004982000c205c028008003e019), (55,0xc105b82b415009303e817005001c), (59,0xfe06082dc15009303e817005001c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f9000ac1fec002b0979000ac1ff4002b07ff000ac2004002b0939000ac1a2c002b0833000ac266c002b0831000ac09d4002b0819000ac24cc002b0213000ac21f4002b063d000ac18b4002b062f000ac245c002b004f000ac1a44002b0295000ac0b94002b014f000ac0154002b0015002bc0a8400af086f002bc235400af0803002bc201c00af0057002fc1a2400bf0091002fc016c00bf02c3002fc0b2400bf02d9002fc017c00d301f50034c014400d3019d0034c19a400d303a103254016e126e005b849a8016e03aa005b80e88016e1012005b84078016e102a080c802bc215400af008b002bc225c00af05d9002bc120c00af0485002bc180400af035d002bc107400af0415002bc192c00af0677002bc19e400af0013002bc026c00af00db002bc02a4014d001583488005610aa00158045800560be2001584738005611ca001581548005605be0015802f8005600b6001584db80056058a00158028800560c1e001580b68005603b20015830b800560cd2001581c7800560d0a001581d080056067e00158325800560cf20015800980056002a005781218015e0cee005783418015e0d12005782aa8015e09a60057820e8015e0bb20576802ac188c00ab068d002ac233400ab01b1002ac0a8400ab02b901424013e0062004f83188013e0426004f831e8013e0c5e004f848b8013e10fa004f801c8013e10aa004f80008013e0d0e004f80458013e112e004f82f88013e001e004f83118013e0012004f84848013e009e0055802a8015e090a005782e58015e0b9a005783468015e0d12005784668015e0362005784ee8015e05160057815c8015e00be0057808580a8200ab0031002ac18c400ab0213002ac013c00ab063d002ac18bc00ab0917002ac21f400ab0039002ac215400ab0001002ac1a1c00ab008b002ac17b400ab0897002ac17c400ab000f002ac002400ab0909002ac015400af0689002bc01bc00af0483002bc01b400af035d002bc192c00af03b3002bc067400af00570034c01a400ef03270346401be0062006f8318801be0426006f831e801be009e006f802a801be0d12006f843e801be0072006f842a801be0002006f8343801be0116006f844b801be0be2006f8311801be0012006f8484801be08f2006f82e5801be0d1a006f8466801be0296006f84ee801be00d2006f8145801be0572006f809e801be0216005e8036c00c400db06310036c084c00db063d0036c013c00db00550036c1a2400db06250036c18bc00db09170036c21f400db00390036c000400db06870036c022c00db05ed0036c225c00db000f0036c188c00db00090036c242400db04830036c0d7400db064b0036c067400db00690036c1a3400db03130036c160400db03270036c21e400db03150036c255c00db095b0036c164400db05c30036c182c00db0621005e401a6119a006980d8801a613ba00698149807c200ab0601002ac189400ab062f002ac245c00ab062d002ac00e400ab0855002ac000400ab0687002ac022c00ab0897002ac003c00ab0623002ac242400ab0939002ac24cc00ab08e9002ac239c00ab08e3002ac237400ab08db002ac10ac00ab0415002ac109400ab041d002ac19e400ab064b002ac19dc00ab009b002ac004c00ab00db002ac02a400ab02a9002ac283400ab085d002ac21bc00ab0907002ac0a8400ab0621002ac111c00ab03e3002ac251c00ab055b002ac15fc00ab058102e14013e0c4a004f831e8013e0c5e004f848b8013e0072004f842a8013e0002004f83438013e0116004f82f68013e112e004f82f88013e0062004f80078013e1212004f83138013e05e6004f817b8013e0906004f82428013e0d1a004f83448013e06ba004f82c08013e064e004f820a8013e083a004f83258013e0766004f818a8013e0cee004f84ab8013e12b6004f80098013e0b22004f82de8013e01b6004f83058013e0c1e004f82908013e0402004f80fc8013e03220684801cc00c40073000f001cc000400730687001cc188c00730009001cc2424007308e9001cc239400730667001cc01b400730921001cc0e94007303a7001cc0e7400730655001cc192c00730669001cc013c00730485001cc18040073006f001cc19dc00730077001cc0154007302f3001cc0bdc0073068d001cc1a2400730581001cc105400730053001cc059c0073043b001cc19e400730129001cc217c0073087d001cc00e400d305f70034c006c00d3009b0034c03c400d300fb005c4015600ee00558007801560cce00558490801560062005584848015600120055800080156009e00558242801560c460055803680156073a0055833480156074a0055832a801560c62005580348015605260055803c8015604260055802a801ee0c7a007b8095818b200f3000f003cc000400f30687003cc002400f30909003cc23a400f308e5003cc10dc00f300a3003cc160400f30415003cc1a3400f30689003cc233400f301b1003cc221413b90055849c801560d1600558419801561336005584188015604ea0055840c801560fda0055846e801560cea005583f48015602fa005583ef801560fc2005583f1801560fca005583f3801560fd6005583f7801560fe2005583f9801560fea005583fb801560ff2005583fd8015612f2005583fe801560ffe005584008015600020055834380156006200558318801560c4600558036801560bea0055833380156074a0055832a80156073a005583348015600d2005580ff8015600960055815a8015604060055803b8015600de0055833b80156112a00558007801561242005584848015600120055802780156090a005581d3801560c96005581098015610fa0055801c801560c7a0055802a801e615260079800d801e602160079833c801e6053e0079820a801e6046206888025c24dc009709350025c24cc009701db0025c074c009701d70025c18e40097080f0025c20240097097d0025c2054009706290025c20340097087d0025c00e4009708070025c200c009701ad0025c215c0095) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6870009c022c002708970009c17c4002706230009c0024002709390009c24d4002706250009c0a54002701d90009c25ec002701570009c1a24002705d90009c1054002705610009c1204002704850009c247c002706770009c013c00270a850009c2acc002701a70009c004c00a30051002ac192c00ab03a103344013e0d12004f83048013e0312004f82ba8013e0a820680800ac00e4002b0855000ac0004002b0687000ac022c002b0897000ac17c4002b0031000ac18c4002b000f000ac188c002b0009000ac2424002b07ed000ac2374002b0675000ac1fa4002b017d000ac1f7c002b07e1000ac1f8c002b07e5000ac1f9c002b07eb000ac1fbc002b07f1000ac1fcc002b07f5000ac1fdc002b) (ReplayFast.packedGroup 2 0x4f83438013e0d1a004f84668013e0362004f84428013e050a004f81498013e03ee004f80b9807c2002700310009c18c4002700150009c18a40027097d0009c18ec002706390009c24240027000f0009c028c002708e50009c23a4002704390009c0f04002704370009c00e4002708550009c00040027))))
def a22 : List (Nat × Nat) := [(9,0x30416e0a804982000fe07d02e00ec050019), (10,0xc105b82a012607d02e00dc050019), (28,0x6082dc15009303e817005001c), (37,0x1bc0d5e1c008c026012606102f808003e019), (39,0xf8070033c15009304001f40ec05c02780a0040019), (45,0xde06c504981fc0c205f)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1384748004e11ca0013800a8004e086e001380098014605ca00518179801460d22005182c081a32002700310009c18c4002700150009c18a40027097d0009c18ec002706390009c003c002709090009c2394002708e90009c10dc002700390009c0004002706870009c022c002706230009c00240027004f0009c1604002706910009c004c0109) (ReplayFast.packedGroup 1 0xac183c002b064b000ac19dc002b0681000ac006c002b009b000ac066c002b00b9000ac081c03f1001380078004e0002001383438004e1212))
def a23 : List (Nat × Nat) := [(9,0x6082dc15009303e8170050019), (10,0x3801be0c805702b015009304801840b805801f00ec06002f014009804001f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1373 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1373 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1373 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1373 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1373 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1373 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1373 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1373 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1373 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1373 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1373 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1373 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1373 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 1, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1373 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<833) : outRef i%2≠0 → outRef i/2<1373 ∧ newAt (outRef i/2)=i := by
  by_cases he0_7 : i<448
  · by_cases he0_3 : i<192
    · by_cases he0_1 : i<64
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
    · by_cases he3_5 : i<320
      · by_cases he3_4 : i<256
        · have h := routePg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := routePg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
      · by_cases he5_6 : i<384
        · have h := routePg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := routePg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
  · by_cases he7_10 : i<640
    · by_cases he7_8 : i<512
      · have h := routePg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
      · by_cases he8_9 : i<576
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := routePg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := routePg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
      · by_cases he12_13 : i<832
        · have h := routePg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := routePg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<833 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<833 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<833 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<833 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<833 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<833 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<833 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<833 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<833 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<833 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<833 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<833 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<833 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<833 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<833 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<833 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<833 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<833 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<833 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<833 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<833 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 29, newAt (1344+i.val)<833 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1373) : newAt i<833 → wantedMask (newAt i)=get4 s24 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<5720 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<5720 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<5720 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<5720 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<5720 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 64, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<5720 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg6 : ∀ i : Fin 64, outRef (384+i.val)%2=0 → outRef (384+i.val)/2<5720 ∧ wantedMask (384+i.val)=rootMask (outRef (384+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg7 : ∀ i : Fin 64, outRef (448+i.val)%2=0 → outRef (448+i.val)/2<5720 ∧ wantedMask (448+i.val)=rootMask (outRef (448+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg8 : ∀ i : Fin 64, outRef (512+i.val)%2=0 → outRef (512+i.val)/2<5720 ∧ wantedMask (512+i.val)=rootMask (outRef (512+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg9 : ∀ i : Fin 64, outRef (576+i.val)%2=0 → outRef (576+i.val)/2<5720 ∧ wantedMask (576+i.val)=rootMask (outRef (576+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg10 : ∀ i : Fin 64, outRef (640+i.val)%2=0 → outRef (640+i.val)/2<5720 ∧ wantedMask (640+i.val)=rootMask (outRef (640+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg11 : ∀ i : Fin 64, outRef (704+i.val)%2=0 → outRef (704+i.val)/2<5720 ∧ wantedMask (704+i.val)=rootMask (outRef (704+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg12 : ∀ i : Fin 64, outRef (768+i.val)%2=0 → outRef (768+i.val)/2<5720 ∧ wantedMask (768+i.val)=rootMask (outRef (768+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg13 : ∀ i : Fin 1, outRef (832+i.val)%2=0 → outRef (832+i.val)/2<5720 ∧ wantedMask (832+i.val)=rootMask (outRef (832+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<833) : outRef i%2=0 → outRef i/2<5720 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_7 : i<448
  · by_cases he0_3 : i<192
    · by_cases he0_1 : i<64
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
    · by_cases he3_5 : i<320
      · by_cases he3_4 : i<256
        · have h := oldPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := oldPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
      · by_cases he5_6 : i<384
        · have h := oldPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := oldPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
  · by_cases he7_10 : i<640
    · by_cases he7_8 : i<512
      · have h := oldPg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
      · by_cases he8_9 : i<576
        · have h := oldPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := oldPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := oldPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := oldPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
      · by_cases he12_13 : i<832
        · have h := oldPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := oldPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.H2 := by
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
