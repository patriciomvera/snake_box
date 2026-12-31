import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4ecd38204983bd04c415d150410b14e80980ee4099027009a032804e0fe00790fb83ed01d82f302440920480097025415802dc0b605340b406981a3069006f01b81010400193064806903f0162056400a058402d00b0155054415000a00f803cd2f8030000400140bc007c060017c06d else 0xba48a90bb09604fa93d84e1817f060c18206041ad069c1ab20213e94f5c1341f8013a04dc1384c040e72338115044c8c74fa13d64e108ad02887df02900a5035080e01fc8040b985160b686220b7c50e1bf42e30b88511187c50d4f553b44e0c17605dc3dc05f0179067819d068419b) else (if page < 3 then 0x6f4d3806f0d353400cf705b0c1d4c1d3050104c1f522947d51c545151054214fb93dc4eed38a1c7071d28087251c7c7071c007031c10b311c18aa051f13ed4f6c52a22f852f23545464fb03e01fe840520503fd10053eb287c2f20bac8ac0ba82ee25882ed22a02e8229c2f027bc2ef else 0x4f053901cf073a1ce0736359130c341c70e1c4070b1c4870c1c4c70d34f470f1c454f04c2cccb17705dd18c063218d462f33fc63118d063336954ef36604b312d0525147452135d0523360d4e752ad3ab4d95309359c2830bf82fb0be8cf90bf42fc34d82f933d53f106281890700d3f)) else (if page < 6 then (if page < 5 then 0x2d34b4b2d28b482d24db936ecb382ce8b372ce4b3b52954944fe53e52b18ac52b054f74c48a6e2ab0ab0362ce1954994a451293f84f90d592820a0d282ca0935a4d6b54b09b227ec9ff350c9fa2800d4438c54f4247496c25c4d053820e2f22d48bb22cce05384d4f24c354a04fd13e2 else 0x3f6cf243e1cfbf3ef4f023c00fb23eb8fad3bf4f813df8f7d02bc0b03d48ef23bc4f1c3c60bdb2f70bdf2f74be037e8be439b8bde2f84dfb2f94dfd39bcbe637f8e703a9d54e553554854a54a7525945f4fed3e74f1d3972d90b602d78b5d3724e915531528529949551313fa4f993c6) else (if page < 7 then 0x2280f6c44f87fe3ce0f363cd51331f8c740406109d403d00e43350124045099426100c404d09a4321010425c6ed4338614185461b1860616185cfbb3ee50b314cc5363e410b142784fb142c4fd14144ff0f9c3e93cb507b0f102c90b282cb0b382cd0b30fef062c18d3fb4f293e30fe0 else 0x47a4b652da4b6846411bc464d0e346f518f475919142bcb282c98b232cf4b3f2d050772a64a952a48ab12ad51a5409901d408517b408114b409118c408d14f407114e45e5178452919427849e927889e7278d13d3fc4955257495a255c95844a0fc145a88c123088c33e6cf98458889d))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x4a1d29240c502e40b525940c102f49ad02c495925549c8fd734c0d2a34acd2e34b4d2c3524d48354cd473554d54400526033c8cf13f30fcb4850fca4844fc9484120f4914f9f30a90f62f28bd52f3cbcc2f2cbf52fe4bf143ecbfb2fc90fd2ff4bf32ff8bf44400bf82fe90fc2ff10fe else 0x39991a9469d1ae46a92e34ba0e47390d19949d1276466119f49dd2e438ece3a38dce38461118346252664b60e1b3871160457cdf737c4df437ccdf244191094ab929b4ad8dc13714dc243c10ef49c52954aa12af36d0daf36ccdb043590db435525f4a290d94a9929e364cd8e363d0ae) else (if page < 11 then 0x25c88da22f08191fd475e1c50636154852610283d80c001c105d411f038408e0114ee43b8cee23b84ee03b7d1f847e51fc4af51fa47f52be47fd2c04bb11fb47f92bf48012c14bb52014b092ee4bd91e83b6ceda3b64ed83b591eb47b8ecd3b30ec93a90ea33a80ea23a84e6539a0e67 else 0x5b215640c1d6c05af96bd55540163218c8331fcc7531b4c64316cb852ba0a59269891a21b07b51ac05da12fc3900a441f807dcbd92aa5554554526834c920330291f52f611d22ca91b72a6cee93b78ed13aa0e8439d8e4d3908e2a37fcdcf36f8da035b8d063304c502de0ad228b0a01)) else (if page < 14 then (if page < 13 then 0x14648af2a743c20f5c7f40f40acf0f48a340f447ee28c4a2f1fa47e71dc47630f3c0330f280320f2030804080f903c807b019c065018805e00e403400c002e009801a38b561438417275c8d5ff368d5f636055f035c570f5c295d9323d6f95bd16ef5ba96e55b816db56187615b496cd else 0x3e34f8b3e20f843e08f7f3cecf333cc4f2a3c94f203c78f1b3c5cf0c3c1cf033c04ef93bdcef43bc0f213be8eef35ece8823608d738b8e173850e1130a0c273098e041d80e071024d87101cd8436083d4308cc2235cc30503b00112d4c9672cb862a2590b2c14705182b3051a22c4a9f) else (if page < 15 then 0x2a902f11ca0b592b44b57324d54f5bf928e4b2d1b54bc52f04bbd218443911f4b852d34b2903541812ac4a6528d329cc373bb8c0930190d2433d1e0434517e47550d045f51d4429515647290a345551ba428915446e506241b907144b107044ad1c83c2d123444cf063c150673e58f94 else (if page < 16 then 0x1f851f72564dc018a0abd355ceec418ceed2cbcf7945409ec0b3ceeb00701250f04a0c1cec9e52f484fe2f4cbc72f409e61400127140d0ca3b1400014041351fdc7352b107392d84a0a1c79195280cbff47a800e041c7181c5cb34399071b048cc33402d61d3ba80064600a0455411f6 else 0x17393f586fa05ed0a114b8abe144101a2d68fd51450d4c2f38f422d1cbd630012670b70bc446687221c8d00628d872d1cc43be0f6c62914a15521c2817a40942d50f68ece027461e1884ab830045272aa0b770f7872615447271bec9653de8e6b3a71157)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0xf2038401980390296014402e830700be006c020835500160264002804d01a202ac0608187023602440148113028601fc04f8123069e0cc418280b305ce042c17f847f033e05b406e809301ca02c40758873027a06bc03d8045029e084c0138085016a02ec052806906a2032c0618047017202fc03a803f else 0xe6026c06285c3095608c4175872d002e041c07f80e9019206ec047804b05ea1944010855702ee21d40cb82bd01de007401d80d7045200ac06780b7020a00b407680d301420c0c0c2802500de004400c80e70002001c017804306ae031c001805300ee04040718035009e005406f8023012e019c02b80f3) else (if page < 3 then 0x9d6121c2e3803d07ea13643a588710a12131c28384a5091e020c1238429091a081c07c80bd0eaa11f424584a302d202a405384e9047e03dc2e4813b015e01540b780810446028c056848900fa03d432e81a9001e042432a80f1001200dc024803101f60274009875f022e06cc0308279010e03340a0801f else 0xd))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x98097004403f012c00101fc0c1015c0c1030400801080c1030408500dc03903040c1010409e013003a011c03001c008d0010010014003500000bc019403c023804800f408c014405e01880290034058011006d020006600d805501dc0460224056024c0c000cc08f01480310134053 else 0x1d40c1022c0ad02880960100090019c05d00540740150017012403e011401903040c101900c1017002f01840820018073013807d001402d00080ac0028003018000b0080016027c09900b80a60294009026805b009408a01f8032010c0c1006002a01c40c103040c1020c00c02c809c) else (if page < 3 then 0x3040c103040c101ac0c103040c1027401a03040a703040c103040c103040c103040c103040c103040c1003c0c100ec0c103040c1009c081030401302800c103040c103040c103040c103040c103040c100900c103040c100ac0c1021c0c100a00c103040c1007809201d805f030404a else 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c101c80c103040c102180c100480c1030409403040c103040c1006c0c103040c101a40c103040c103040c103040c100b005903040c1)) else (if page < 6 then (if page < 5 then 0x3040c1030408403040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c102c40c103040c1028c0c103040c103040c1030407a03040c1030406303040c1026c0c103040c103040c103040c100380c103040c103040c102b80c103040c1 else 0x740c103040c1030406f03040c103040c101e40c1007c0c103040c103040c103040c103040c103040c103040c103040c103040c103040c1030406803040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1) else (if page < 7 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1013c0340304007008c0c103040c103040c103040c103040c103040c103040c1030402203040c103040c103040c103040c103040c103040c103040c103040c103040c103040c100e002101680c1 else 0x3040c103040c103040bb03040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x700aa03040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040b003040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else 0x3040c103040c103040c103040c103040c102fc0a403040c103040c103040c103040ba03040c103040c103040c103040c102d80c103040c103040c103040c103040c103040c103040c101ec0c103040b402a00c103040c103040c103040c103040c102cc0af02a409802f80c103040c1) else (if page < 11 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c101b00c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040b702d40c103040c1 else 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040a102f40c101f00c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1)) else (if page < 14 then (if page < 13 then 0x3040c103040c103040c103040c103040c103040c103040c103040c1030409503040c10304091030406e03040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1) else (if page < 15 then 0x3040c103040c103040c103040c103040c103040c103040c103040c102200c103040c103040ab03040c103040c102e40c103040c103040c103040c103040c103040c103040c1030407803040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else (if page < 16 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else 0x6a00500b803040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x23a1198e84463809c01e008003a01a00a00323809c02e00f004001d00d00523809c02e00f004001d00d0032e807402a00db603b00f806fb00f806c017d807c03a01b8c026007002000c80580280088c02600b0038010006402c0148c02600b003800c80580280088c02600b0038010006402c0088c02600b00380100064028008b201900b80262c09602b00d8030017009001ab80dc03e017dc03e017003d700f806402fb807c032017f806402e007e2051018804620090018008002200e006002220090028008002200e00600222009002800c004001100700322009002800c004001100700222009002800c00400110060022880c402200da20110068027100880340138804401e00d8803c01a009be04f00f803ff017807c01f3c05e01f007cf00f803c00f7807c01e0079e01f007802ef00f803c0173c03e011007de01f008803fe011007801fe011007802ee813403a00da204d00880361808c02600b002000d0050012680b403a00d9a01d0068016d00e803400b3405a011006cd00e804401b6807402200de804401a0059a01d006802fa011006802e12103c4052011004c20110048014004001200600242011004801400600120060025201900880269008802400b48044012007c8044012007f805c01e007,0xeae0e980e820e1e0dba0d560d280cfa0ccd0ca00c3c0bd80b740b100aac0a7e0a1a09ec09bf099109640938090a08a6084207de077a071606e806ba068d06600634060605d905ab057d0550052204f504c7049a046e0442041403e603820354032602f902cb029d02700244021601ea01d401a7014300df00b200850058002c0000) else (0xc405e029008c101880bc053880bc05a0118203101780b65e11f9784765e1119702b807c03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00ede02f015803ef015809c01f880bc05600fc405e02b013cb423f2d08ecb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00b40540240064b015806c01e00c005a0240064ac2072a05501a805c02c0158088015ac07602f015f602f015802fb01680ac017d80bc05a02b94847e5211d948447881a40620299402a007003001480980480089402a00d003801800a404c0249402a00d003801480980480089402a00d003801800a4048008d20290138027380dc05e027bc052027003ee02f014809f08104042011c2041010806608084032011c204101080760808403a0118202100e80670810404201fc202100f80460808403e0118202100f80660808403e01d8403e01d00cc7c23b1f08cc7c2231e04f00f804001f00d005801d1e04f017804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d7c03e017007fe01f00b803ef807c03600ff806c02e00f,0xe540e270df90dcc0d9e0d880d720d5c0cf80c940c300bcc0b9e0b710b440b170b010aeb0a870a2309bf095b08f708e1087d084f082207f507c807b2079c0786075806f40690062c05c8059a056c053f051204e404b60488045a042c03fe03d003a203740346031802eb02d502bf02a9024501e1017d011900b50087005a002c0000)) else (if page < 3 then (0xcf028813c01f9e06f028813f7814409e00fcf02f814409ff40da05d026e102e814409b4409a045006ed028813408b4b081d142078a04d0228017140aa04d022d042774109bd0426b41097d0425b41094d0423f4108ed0423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f00700300107f01f80ec03ff80ec05e01ffc07603700fc101f80dc03ffc08203f01dc101f80ec03f0407e03b01bcec26f3b08fcec23b3a05d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c80357607b01d80aeec07602b00dcdc23f3605b00f8070037019009802d3605b01d807c03801b80c804d6e07701b805edc0ee037013db80dc04e017ee03901b805e6a11f810388104063c4082031008f101880a4023c4082031014c101880a4023c406202d008f102080c405b0406202d008f101880b4053880b40520118203101680a7880c405e011e204101880be080c405e011,0xc0c0bdd0bae0b800b510b230af50ac70a990a830a6d0a3e0a0f09f909e309cd09b709a1098b0975095f0949093308cf086b080707a3073f071106e406b70689065b062d05ff05e905d305bd055904f5049104620433041d03b90355032602f702c8029a02840255022701f901cb019d016f0141011300e500b8008a005c002e0000) else (0x2c2119b08446c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b805802800830817c0ba051af840ebc0de03f01800be05a02b013bf817c09e01ffe05f02b807ef815c09e01ffe05f02d807ef816c09e01ffe06102f807f0817c09e01ffe06102f813f0817c0ae01fc205f02d807eba153ae840eb80dc03e01800ba05a02a0132b80dc03001740b40540260072b80dc03e01740b40540260073e817409a01dfa05d02a8077e81840ba01dc205d0268077e81840ba04dc205d02a8077e81740b601dc205d02d8077e81840ba05bac854e040f206102cd601b006002c81580a804800c5601b007802c81580a804800c790308164033640aa04900ce102c8154033e40c205902ae102c815c033e40c205902bd4c2a3530a2d4c22f53086d4c207020710308146a00d0038014409c04c0240043881840a2011e205102680470814409a011e206102881378814409e011c20510278047881840a204fa204f02680470814409e04da7847e9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0de04f007e781bc0be04f,0xd220d0c0cf60c920c2e0bca0b660b380b220abe0a900a620a340a0609d809aa097c094e092008f208dc08c6086207fe079a076c073e071006e206b406860658062a05fc05e605b7055304ef04c1049304650437040903db03c503af03990383036d033e02da02ac027e0250022201f401c60198016a013c012600c2005e002f0000))) else (if page < 6 then (if page < 5 then (0xbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfa07b0368177e81ec0ea05dfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfe07d03d80eef2141bc84eef211fbc8476f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40e806802c00e2ee153bb840eec0f603f01dc0e406602b00dbc81dc0ae037fe07903b80dff81e40ee057fe07903b819ee2161b88506e212db8847ee211db803c010007103701b00d0050b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030e206f0348147881bc0da051b7858edc0ee03801bc0d406602700bbf81bc09e02ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813ff81c40de06bb6854ed80ec03801b40d406402600b3e81b409a02dfa07103680b7e81c40da04dfa0710368197e81c40da06be206902480a7c81c40d2029d206502480a7c81c40d2065f2071034819ec6153b1840ec2141b0847ec211d,0xd300ccc0c680c040ba00b3c0b0e0ae00ab20a840a560a2809fa09e409ce09b809a2093e08da08760860084a07e607b8078a075c072e0718070206ec06d606c0065c05f80594053004cc049e0470045a03f603c8039a036c033e031002e202b4029e023a020c01de01b001820154012600f800ca009c006e00580042002c00160000) else (0x2bc13e091047e7824411e087cf048823c117ba0cd04e82373415a09d046e682b411a085cd04e823410b9a0ad04882373413a091046d6827412208dcd048823410b9a09d046822f3412208d045d6824411a08bc805402401120860420023201500980448218108008a904c824411352091044821664122089042d4826411208799048822410f020710308106040f2061020c081e40e20418103e81840830207d0388106040fa071030c081f40f20418103e81e40e30207f0308106040fe071020c081fc0e20618103f81e40830207f03c8186040fe079038c081fc0fa0418103f81f40c30207f03e81c6040fe07d03cdfc2fb7f0bcdfc2e37f0b0dfc2837f09ddfc25f7f08fdfc23b7f08cdfc2237e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfc0ee06f02fc081fc0f6077be85e6fa161be8506fa13bbe84b6fa11fbe8476fa119,0xb060ad70aa80a790a4a0a1b09ec09bd098e095f0930090108d208a30874081e07c80799076a073b070c06dd06ae067f0650062105f205c3059405650536050704d804a9047a044b041c03ed03be038f03790363034d03370321030b02f502df02c902b3029d023901d50171010d00df00b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x7402e01600a90520220051d20a90538226fc16e0af053f302d81500a7051021804d6e0af053821edc1520a7043d782a414e087b705782a414fc80ac054029414408401270030014209e04c0240041c20c10508247841820a104cf08284132091c10508264123c20c105082778414209d048e0828413a091e10508274133820a104e82668413a099048e0828413e091c1050827c133820a104f82768413e09d048d0827c13a099be050027c134096047007b841ba0a104ede028013a09a04a0230039b80a004e826812808c00e6e02f014009d04d0250039b80bc050027413408c00e6e02f013a09a04a0230039b80bc050027412808c00e5e828413a08dbd04e826c11b7a0a104e826f6813c09c04d824811401ada05d0278136092045006aec13a09b045dd827c13a09be106c8284133700a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6b0278130097049021802dac0b604f025c12408600b5b826412e087b704f826412fa809c04c025412408400a58028012208e0460220021a00a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c01400910470220021a00b005002441180880086f833c13e08fae04f024011e08a043003b3815c09e047822810c00ecf057827c11f9e0af047821f3c15e08f045e782bc12208f,0x102b0fd50fa60f770f210ef20ec30e940e650e0f0db90d8a0d5b0d2c0cfd0cce0c9f0c700c410c120be30bb40b850b560b270af80aa20a730a1d09c70971091b08c5086f0840081107e2078c0736070706d806a9065305fd05a7055104fb04a5044f042003f1039b034502ef0299024301ed01970168011200bc008d005e002f0000) else (0x10107f830417f800bf05d02d815c09e01f7f030017e0ba05b027807dfc0c005f82e815c09e01f7f82fc16e0afff05f82ec16ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc15ffe0c105f82ef0417e0bb057fd02f81780bb05902a8135f40be05e02ec1640aa01d7d02f81780bb0590268075f40bc05d82c815409a01d5d82ac13603bbf05d826c0777a0bb05580efd817c0b805b82c814c096f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dadc14e09701bdc82dc14e0378083c41820b1f106082c4123820b10548247c41620ad048f883041620adc105882b4123820b105682a7c41620af048f883041620afc105882bc123e20b105782a6c415e0a9048e082c415e0a9f105882bc15b820b105782b6c415e0ad054ff83bc17e0afbe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02bc1540a604700bbbc1620af053d882bc14e08fbc05802b41540a404600b3b01780b005682a814802cec05e02c015a0aa04600b3b01780ad055029011802cec05e02c015a0a404600b3b41620ad052d882b414a08dbf05d82bc157d40ae05602ac14408a0157502e81580ab0510228055d40ba05702ac14408a0155d82bc15608baf05682ac117760af05682aee01600a90530290110028,0xf910f610f0b0eb50e5f0e300e010dd20da30d740d450d160ce70c910c3b0be50b8f0b600b310b020aac0a560a0009aa097b094c091c08ed08be088f08600831080207d307a407750746071706e806b9068a065b062c05d60580052a04d4047e044f042003ca0374031e02c802720243021401e5018f013900e300b4008500560000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3e41c20d906afc83841b20d7f10708344123e20d10668247841a20cd048f883841a20cdf1068833c123c20d10678247c41c20d1067e8833c19a091f1068833c19bc20d10678337fc1de0df067f703781a00cf065031811ddc0de068033c1940c60276f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777037819e0ca063023809dde0cf047813f7c19e08f027f7833c19604fd1067823c09fde0d1067813f7c1a20cf027ef834419e08ffd076837419bd80dc068033419408c0267603701a00cd0620230099da0cd06282377419a0c5046f6837419a0c5d1066831411bba0d10668317341960c5046f683341960c5dd066832c18ba20cf066832f3c19a0cb045e6831410a04580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e016004080030417c0bc05c02800810006082f81700b00500102000c105e02e01600a00204041820a1020c041820b1020e082c41420418083041620a1808304172041c105c82840830106082e41430106082f4083820bd0508106020c105f81070417e0a1020c041820bf050e082fc162041c105f82e4083820bf05c82870417e0bd020e082fc17a0a1,0xe160de70db80d890d5a0d2b0cfc0ccd0c9e0c6f0c400c110be20bb30b5d0b070ab10a5b0a0509af0959092a08fb08cc089d086e083f081007e1078b0735070606d706a80679064a061b05ec05bd058e055f053004d90483042c03d5037e032702f702c7029802680238020901d901a9017a014a011b00eb00bc008d005e002f0000) else (0x4001e20ec07403401600708083c41a20b1f107683441630107883b4163e20ed07482c6020f107783b6020ff07883bff81e00ef075039815c06ef007783a81cc0ce05701bbfc1de0cf057ff83bc1ce0cfff07783ac19fe20ef06782bffc1e20ef057ff83c41de0cf8083f41e20edfc07803b41d40e406601b3f01e00ed075039015806cf007683a81c80cc05601b3f01da0ea072033015806cfd076833415be20ed06682b7f41e20ed056fe83c41da0cd8083e41e20e9f007483981c80c805401a3e01d20e60720320150068f907883a4153f20e907382a6000e106f03701b00d00307083781b80d806802800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060e106e8364143c20df06e8286020e106f8377841be0dd06cc041fe0e106ff0037c1b40d606702780bdfc0e006f83681ac09e02f7f037c1b40d606702780bdfe0df067827f841be0cf04fff83841be0cfff070837c1affe0e106f836e020fd0708377f01c00dd06d035019805ce006e83681a80cc04e0173f01c00dd06d035013805cfc06e83681a80cc04e0173f41ba0cd04efe83841ba09de106e833413bfa0e106e8337f41c20dd06af083741b609dfd07083741b70107c83841b3f00e006c83581a80c802c7003641ac0d406402600b1f00d906b035019009802c7c83841b2099,0xf770f200ef00ec10e910e620e320e020dac0d560d270cf80cc90c9a0c6b0c3c0c0c0bb60b600b0a0ab40a850a560a2709f809c80972091c08ed08be0867081107ba0763070c06dd06ae067e064f061f05c90573051d04ee04bf049004610432040203ac0356030002aa027b024c021d01ee01bf01900161013100db0085002f0000)) else (if page < 11 then (0x5680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083f81f80f807803801010107f03f01f00f00600202020fe07e03e01c00c00404041fc0fc07803801800808083f81f00f007003001010107e03e01e00e00600202020f10708306020f90708306020f90788306020f90788386020fd0708306020fd0788306020fd0788386020fd07c8306020fd07c8386020fd07c83c6020ff0708306020ff0788306020ff0788386020ff07c8306020ff07c8386020ff07c83c6020ff07e8306020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81dc0de05f4001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f7f83e81ec0ee06f02f80fdfe0ef06f82fe020ff06f82fe000fd07d03d01d80bc03e4001fa0fa07a037017807cfd07d03d01d80dc05e01f2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f107703b01d00d005801c2000f107703b01a00b00384001e20ee0740340160070,0xd7b0d660d510d3c0d270d120cfd0ce80cd30cbe0ca90c940c7f0c6a0c550c400c2b0c160c010bec0b950b3e0ae70a900a3909e209b209820952092208f208c2089208620832080207d207a207720742071206e206b206820652062205cb0574051d04c6046f041903ea03ba0363030c02b6025f020801b2015b010400ae00570000) else (0x1640afb5f0ace213848124012acc553aa453fa7c52ba54205810108004fe07983200fc048fc07983200f8048f807983200f0048f307803200e0048f307003200c0048f3067032009c048f30660320098048f30640300090040f306402e809003af306402d8090036f306402b809002ef306402b009002cf306402a0090028f30640120047e60c804f012003de60c804e0120039e60c804c0120031e60c8024004fcc19009002400433013809002600700219009c0480120038010cf062830409e045020e7831416e04f02280df881c1dd06df9e0cee7813b8a0c4e28113820c0e08103760badd80eb6e0b6db80da02081ff03ffe81f7e40f3e6073f1038f781bfb40dbd2069e1030ef817f740bbb2059d1028e681372c0978e047bf01fdc80e6c40635e02f,0x925090d08e808c408ac0894087c08640840080407c8078c0750071406d8069c0660062405e805ac05700534050504c9048d0451042203e6039d0354030b02c202ac02960280026a0254023e0228021201fc01e601d001ba01a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))) else (if page < 14 then (if page < 13 then (0x7203700cf2037014c101c80de6807401e00e006402400a7500af5012ca015ea039e402bd4067980573012f2033ec06e033ca029012da029012d60239c0475403a015e805400b54032015c805400bd00c8056a013ac01e00bac01a00bf006802e700b801e3802400f3802400f7004801fc0120078a025002c500a80162803400b2803400b14012005d00480166a07501ab971c644cf3303980cdc60e0bc10de3bc0db625b9681b405adb46c512bcac0d602b6c435789565406a0153571a6f4d1a1f4319c4493240320091968c8f918c678c8c3f878c17828bef7d8bc7788b9f738b72223888144022b705a5b48591,0x76f074f072f070e06b706a3068f067c066806550641062e061b060805e805c705a705940581056005410520050104e204d004b00490047204520431041103f203d403b30392037103510330031202ee02c902a5028d02750250022c020701e301be019a0182016a01450121010900f100d900c100a9009100790054003000180000) else (0x19608f045d5823c1173608f045e582341175608d045cd82341178e0a7043e3825c10f4e097043e3823c10f2e08f043e3822410f4e089043cb822410f1e089043e2829410b8a095042e2823410b4a08d042e2822410b4a089042ca822410b1a089042c5821e2c10b0e085f207502afd03c81d7781ac057b40d602bde06d035f7037819fb81a40cfbc0d2067ea065022ed03281174819408bb40d2065b101c80d4066032008b58197b815c02fdc0be057b205700bf702c815ef81640af5408a015ba055022d902a8116e81640ab5203901680ac05400952819406a02d013009600aa201900a804c0240114009f408203d8203d016fd01e80efd01d8077d01d80b6080f4077e4072019e4052019f204101cc101c8066080e4053e4072037,0x8e108bf089d087b08590837081507f307d107af078d076b07490727070506e306c1069f067d065b0639061705f505d305be05a90594057305520531051004ef04ce04ad048c046b044a0429040803be03aa0389036803470326030502e402c302a20281023701e00189016801470126010600e600c500a400840063004200210000)) else (if page < 15 then (0x5f81fc08003f81f40dc05e01d80de8008003f818408203c01b80c0023f00e004001e40e806803081780b005001c0082fc0fe04001fc0ec071030813c07dce03c80e79c07d01ef1409a049e7070036d9c0cb7f20f506afc83d41cbe60b3fb079fb83cfd41e7d20e5062f903a81cc0e405179828fcc1d7e60e7f3072f903681ac0d404979824fcc1b7e60d7f306af503381980cb045012b981ac0c8063821808dc80d4066032018a084e406a03301900c50227203501900c50420113f417a09dbd0568277f41820bdc105e82770417a0adfd05e82eef417609dbd05d82b70417a0bbf905c8267e41720a9f906082e704172099c105c82a7e41720b7b905b8266e416e0a9c105c82dfd01780b805902901294a095bd04ade8296e412b720a5bd05cd6829410b5a0a9052d5828e7412a0859904a821674132095cb04d822eac13608b,0xa0309920921088a081907f607d307b0078d077507530731071c070706f206dd06bb067f066a06550640062b05ef05da05c505b0059b0552050904c00477042e040c03ea03c803a6038403620340031e02fc02da02b80296027402520230020e01ec01ca0181016c01570142012d0118010300e100bf00aa00880066004400220000) else (if page < 16 then (0x12c03881b007803b01780b4049b707f83e81f20de060f6030415a0a904600b36e17e07f02000fe07d037017b76140040018408203801b8077801b605b80df6e0cf027d782881240910478213d01820bb05b82901299e0af051024811e084bf03f80fe07d03b017808203e01df502e81580ab051022b6e0e106082bc1537004001c40d006102780c005fa00cd05802a41440a0049024411c010bb051027c1360860426080b802200f0048016f00f807602000f807402c0140064d00fa07901e00dc06402400a5c010007103701a00a0030b002000c205e02e0140041b707882bc1540a904700ba000c105f02ec1700af05481038417009904b0250110018e106082f81780b805782b4081b7080038418209902070830417c0bc05c02b4152040db82bc15a0a904700bae013e09d04c82581100188e00f004001d00d0050019820b804e826412c08800c6dc1f40aa04f8276000fd07d03d01d80bb03e4001fa0fa07a037017607cb7050027413209604400625803c01800b40540240064b80dc03e01800bc054026b001840bc05c02c01400417803c81d80e807102c00e2c008003081780b00500105f810007f03d01d80bc03eb802000e206c0340140061bb0a0010407c03c01c00c0041b705f82bee008003881b80d804f02680c3760c1020edc1820bfa082e813c07f03901780a803e01e00ec06e022010007c0340120025d027807c03c01d80c805e02000f80580177408003d010407c03c01d80dc06002a0105000e206102080f807803801480830417604101dc001fa0f1077033c19a0b00387f02000fe07a037017808203e01e00e0060020fe067830012008003f81e80a004f02080f80700300100044019b70628116a414009904b0250123cbc4d744092045021810902011004801400600273817a0adb803c019e08003881b00be04f01871036dc20de06e03601a00c1,0x1569150514bb1472140e13aa137a1357130e12c5127c120b11c21185112110a4105b10120fa30f3f0ee80e910e3a0dd60d800d1d0cd30c700c260bd00b790b230ae60a8f0a3809e2098b093408dd0886082f07d80781071d06fa069606730650057704ed046303f203c3035f02c801fd01da01910179013d00f300d0005f00490000) else (0x10007e83e81f20dc05d81f3b81820bb05782b415408ea002000e204101e00e006e02d010007e000c205e02c014007c02000f806801de20e106082f81780b004cce80f403e01e00ec05401ae706d816e037dd82700fa079030817003a019ee06782f815e0a90530246fc0fe04001fc0f407602780fbb817c0b0057829811d0007903b01840bc05802800dc03e019e7033c18204f80030417c0bc05b8280081a00b00500244118088db02ec077b708003041780b0020700182041fe07803bc1d40e60676002a008203e01e00e00600290130090032011db84001e20c105d82440810007883b01d00d0057f0030010006102f01700a004101f00c004140060020008203e01800837017809d04982476e033be05802000f907b02e010007d03d01840bc05c01e00836e14004001040411c04e01f40b603c01d808003a0148f013c07c02000f806802d7c04001f40e805b01e00ec03b1e02c815c07c02000f806b9e1b7b002000fa061027813408201f9e04e017007c03c01b808003e01d00d006401d00070830417c0bc05c02bc1231c030813404001d00d00500236104001e40ec058010006402dfa0fa07c837018207c8c02600b002000c8058011fc08003f81f40ec06102e00ec04001f00eff03e81d80c204101d807c03bc20c105f02dc160037e783040836107e027010007d03d017007802000e806b0416e04101bedc0fe03f8f01780b603e01d808003e016db85000fe06102080e0041bb03d806e800bf058820008203801058010006102e013c09a02000fdf01f808003e81d00c204d01e00b7a81b40cc065822a000fd07883b81d00cf06681c2000f907903c41d00d806802e01600a203c7381720a9,0x1359130212ac122e11b1115b110410d41070101a0fb60f6d0ef00ec00e690e200dfd0db30d900d470cb00c590c0f0b850b2e0af20adc0a2a09ed097c092508c1086a085407f0075906f50691062d05e4058d050304a10458043503aa037b035802f4029d027a022301bf014e011200ae00230000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1081 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5945 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank) i else 0x12600000010000000080000000000000010000000000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5946 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5946 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5946 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5946 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5946 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5946 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5946 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5946 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5946 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5946 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5946 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5946 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5946 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5946 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5946 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5946 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 57, refAt (1024+i.val)<5946 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1081) : refAt i<5946 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5946, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1081) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5946, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1081
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d98281813660ba604d982e78136609b2076d804e81db600b2076d81c181db61076076d81d281db602b6076d82b2802220ed705bf03b5c16bc0ed705ed03b5c17bc0ed7026903b5c0ae40ed7068d03b5c16540ed704e703b5c167c0ed7075103b5c1d3c0ed7076b03b6c174c0edb04af03b6c11bc0edb048103b6c140c0edb05cf03b6c166c0edb009d03b6c09ec0edb028b041d41dae0b7e076b82d781dae0bda076b813481dae0572076b82c881dae0d1a076b82d881dae0f52076b82d681dae0b02076b83a781dae0e9a076b82b981dae0952076b818681dae090a076b81d281dae063a076b81ef81dae0706076b81a681dae0bb2076b82ba81dae043a076b841d81dae0516027a83b0c16ac0ec305bf03b0c16bc0ec305e103b0c04f40ec3068d03b0c16c40ec307a903b0c16b40ec305e303b0c16540ec304e703b0c16040ec3076503b0c1d8c0ec3075103b0c1d3c0ec3074d03b0c16a40ec3035103b0c17b40ec3074503b0c168c0ec3054703b0c133c0ec3052f03b0c179c0ec3050b03b0c17bc0ec304af03b0c071c0ec3059103b0c12140ec3026903b0c15cc0ec3030d03b0c0c740ec303a503b0c0f7c0ec3038303b0c0d340ec305d903b0c15d40ec3021d03b0c20ec0ec3028b013d40d460b52035182f080d460bc6035182ca80d4609ce035182c080d460ece035183b180d460ea2035183a780d460e9a035182d280d460a820351827080d460a520351828880d460bce0351825780d460b26035182b980d46061a0351824e80d46074a0351842e80d460662035181c180d4606e2035181e880d460bb2035182eb80d46069a0351808380d460aea035181a881d86108a076180cb8172a0e8b05eb03a2c16a40e8b05bf03a2c16bc0e8b05e103a2c1a340e8b05b103a2c1ea40e8b05ab03a2c16540e8b04e703a2c16040e8b05ed03a2c1b240e8b042903a2c174c0e8b04ab03a2c14d40e8b05e703a2c071c0e8b00a303a2c20ec0e8b020503a2c0a2c0e8b07d703a2c20240e8b019703a2c17640e8b05cb03a2c0e0c0e8b030101d2412ae0bda04ab8364812ae027a04ab8346812ae0bde04ab8128812ae04d204ab83f5812ae056204ab813e812ae02ee027e8214c16a4085304a90214c12ac0aa9035382d880d4e0b2a035383a880d4e0e9e0353842780d4e077a0353838f80d4e103a0353839880d4e0852035382f380d4e0856035382a480d4e0a6e035382a180d4e0bd60353825780d4e0bda035381aa80d4e06a6074580e381d160b9e0745843181742089704e70225c1da4089707630225c1d640897074d0225c1d5c0897075d0225c1d14089707470225c1e44089706cd0225c1b3c089706df0225c1b84089707710225c16d4089705b30225c0ef40897075f0225c1d540897044b03b0c1d840ed7071d03b5c101c0ed7072703b5c1c7c0ed7085d03b5c15e406f1076182c081d860eb6076183ae81d860e720761820181d860e62076183f480e920ebf076903afc1d8c0ebf041903afc104c0e39075582cf81d560ed2075583b181d560eb2075583ab81d560a060755828081d560b32075583a581d560e3a0755839581d560e4e04ca83a5c166c0e97075b03a5c1d5c0e97073903a5c1cf409b1041183b4810460ec6041182b5810460e5a0411802c810460b9e04118394810460e3a0411820880cb20e5b07690396c1d940e5b05dd0396c0fb40e5b071f01ea41c2e0ed2070b83b281c2e0ec6070b82c281c2e0cf6070b834181c2e0e3a070b82ee81c2e0bae070b820181c2e06e203d680a1c1d8c0287013f00a1c050c0e1705df0385c1fbc0bb9011383b48044e0ec6011380868044e0226070b82ec81c2e0bae070b839c81c2e1002071c8331c17940cc704e70331c206c0cc705830331c16e40cc707690331c1d8c0cc7074d0331c1d5c0cc7065f0331c1d1c0cc7065d0331c1b7c0cc706e10331c0c040cc705cb0331c04340cc701130331c17640cc705d70331c1ce40cc70801038e4197e09ce065f82dc8197e0b6e065f82cf8197e0e9e065f83a98197e0eb2065f83ae8197e085e065f82358197e0fda065f822e8197e08b6065f821b8197e0b12065f83a48197e0a06065f83798197e081e085c832ec1d6c0cbb0751032ec1d3c0cbb0759032ec1d340cbb0757032ec1d1c0cbb05c7032ec1b3c0cbb0807022c414760ece051d82f7814760a6e051d81f98147609ca051c8243c1d3c090f074d0243c1644090d065583b3819560ec60655828a817b20aaf075702abc1d740aaf06e101b7402960ca600a58052801920a13072b0284c1c940a1305b50284c16b40ee104898401812260eca05088123c165c048f04c10123c130c048f05a90123c12240aad023f82c581d2a042706610109c042c04270213011fc035c047f0247011f4194606c206518420819460ae2065182b38194605da0651819f8194606860651838d819460e12065181ce819460e16065181ef819460fe2065182d8819460626065182df8194608e2065182de81dc2036707a30212401a60ada0069832b801a6036600688107c1944041f065503c4402ee0af600bb8331802ee041e00ba82e1c170c0cbb07f3032ec16e40f0500eb82c0803ae0cba00eb832f803aa091b05970246c1234098905c982bd80e020b8f058902e3c1d1c0b8f06cd03a44141e0b46050783b58141e0ec205068275c165c09d704bf0275c131409d705930275c0d2c093104e9838a813a60e2204e982b880d0201330665004cc1a440133006f004cc0164013300990274c04c409d30139041b4131e0b4604c783b58131e0ec2050e81fac16b407eb05bf01fac0fd40b6104a582758129609d2075e8251c14c4094705a30251c1294094704a30263c11f4098f07550263c1db40a19048f83968123a08ff05c9023fc1dcc0b8d047d823e811fe08fe07548247c168c091f050d0247c1424091f076b0247c131c0ebd048b82478122e09160754843ac071c10eb0219043ac1f5c10eb024b0120421ce0ae6087380ad821ce040a08738044821ce0d5607b08438c169410e1) (ReplayFast.packedGroup 3 0x9b82e98026e0ba2009b804d81dae00de076b801181dae1076076b80ac801da069f04b50243405de09ce017783d4805de09b2017782df805de0b62017782d6805de0b2a017783b3805de0eca017783b1805de0ea2017783a7805de0e9a017782d1805de0a1a017782c8805de02ee034f843880d3e0b26034f825a80d3e093a034f824280d3e095e034f818e80d3e069e076b82b981dae061a076b819880d3209b30767026cc1d9409b305a70290405de0bda017782d5805de0b7e017782d7805de027a017782d8805de0f52017782f1805de0b2a01778273805de0b02017782cf805de0eb6017783ab805de0bde0177815c805de0ed6017780e3805de02ee04d982f38136608de04d98254813660902))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ab00a5c16940297051500a5c144c0297059b00a5c134c0297059300a5c17640297009b00a5c12bc0297049d00a5c15cc0297030d00a5c0cc4029707c100a5c21740297057d00a5c0dc4029703d100a5c175c0297034d00a5c19840297010700a5c15d4029700db00a5c057c0295009b82c98026e0b7e009b82d78026e0d1a009b82548026e092a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7a900a5c16b4029705e300a5c1654029704e700a5c1d9c0297076300a5c1d440297074f00a5c1d340297076100a5c1364029705ef00a5c05dc029705eb00a5c0afc0297) (ReplayFast.packedGroup 0 0xa5c16fc029705af00a5c17840297068d00a5c16ac0297067b00a5c16c40297))))))
def a0 : List (Nat × Nat) := [(52,0x4600aa04901c006402c008), (76,0xba03d013c07c03b01b807c03a019), (77,0x1b707e83cc1c20df06e833c190080026812008202d), (82,0x8c02600b004101c0074032008), (93,0x4a00ca04901c00a404c008), (117,0x25c06e01f00bc04600e), (137,0x39c0f306403041480940240104062011), (161,0xf30640304148094024010407e01f), (165,0x1b707983c41be0cf06603201800bc05c02c015e048), (187,0x36e10007c83cc1e20df06783301900b805802bc090041), (217,0x6dc2000c105c02c0140040), (263,0x20402200c8054014006), (265,0x7802b00e206e036014009203c01680a805200c), (287,0xea067033019608a), (291,0xfe07e03c01c20de06e03401800a0), (423,0x1f00f306f83741b20c8), (424,0x2020fd07983c41be0cf06603201800be05e02ec16e0b0057812007c037), (425,0x1c00dd83cc1e20df064030417c0b70578134090037), (506,0x6dc1fe0bf), (520,0x3cc1900c10578290128088024010403e017), (532,0x4041f80f806f833c18009f), (549,0x1ce07983c41be0cf066032018a0af), (574,0x1f20f207083681b2092), (575,0x7141980c804e0240038010), (579,0xf807983801b20c8), (580,0x2000f907883a01b00d005c02c0144078), (581,0x1fa0f207083741ac092), (582,0x4001c20de06d83601a009d), (583,0x8003e41ec0f207503601520a2), (593,0x7f83e41ec0f2070837c170092), (594,0x1fe0f2077839019e0a2), (597,0x7f03f01e60c804001e40bc04d0240104076037), (611,0x2000f907b039418a0b8), (620,0x10007f83cc1dc0be), (628,0xdc05c827413408c), (629,0x10007e03841bc0da06c03501a00cc), (643,0x2000f9072836018a0b8), (644,0x7381f20b9), (654,0x7983c41bc0c806082bc0fc048), (683,0x1e60c505602a014a024), (737,0xcf05b813c08a037), (739,0x7303901ac0d4066032018e0c5), (740,0x1700b00548298148088), (808,0x7001c20dc05e02c015e0ad04e824407602c), (810,0x4001e60ec06402f00f8048), (814,0xf3077037819e0cc064031411c04e), (815,0xe283cc1e20de06783341900c105802bc09c041), (817,0x7141e60f106f03201820af0270120082031), (901,0xf3064030415e0a404a0120082039), (918,0x3cc1900c10578258090036), (930,0x36e10107e03e01e60f106f833c1900c005802bc09a048), (933,0xf307683301820bd), (938,0x4001e60f107703401980c806082c0148094), (943,0x2020f30608290128041), (1080,0x2000fd07d03e41b80bb), (1081,0x28208003081780ae05001f008003e00e), (1082,0x3c010007d03881b80d006102f014009a020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d83b1802760b42009d817a802760146009d80ac80276040a009d815480276013a00a982f6802a60a8200a98268802a60a7600a98294802a60bce00a98288802a60bd600a982f7802a60b2600a9824b802a604a200a982e8802a6053200a9805480676101e019d81388067603f2019d80fd8067600ee019d80d580676035e019d800c806760d3a019d80d480672014705ab0051c16fc014705af0051c04f40147068d0051c16b4014708170051c19ec014707530051c1d740147014f0051c20ec014705830051c0434014701070051c15d4014705cb0051c175c0147030103f1402760bca009d804d8027605ea009d82d5802760b7e009d82d780276027a009d833d802760f52009d82d6802760b52009d82ca8027609ce009d82dd802760ed2009d83b2802760ec6009d83a8802760e9e009d83a68027602ba009d8102802760552009d804e8028e0146030d82f580c360a8e030d826780c360a5e030d82f380c360a16030d82f780c360fd6030d825780c360b22030d824280c360246030d82b680c36063a030d81ec80c3606e2030d82eb80c360cc2030d808380c36017e030d82af80c360f8e030d82e880c360152030d80e5807ea0147015b0051c1694014702f50051c16ac014705ad0051c205c0147046b0051c1654014705a30051c10a40147030d0051c175c01470107005140c360ba6030d82d580c360b7e030d82d780c36027a030d83d480c360b5a030d827380c360ed2030d83b280c360772030d81b880c3607b2030d843080c3610ba030d82b580c360b96030d82b280c36013e00888051c174c014705bf0051c16bc0147068d0051c1ea40147083f0051c16ac014705a90051c052c014502f582df80bd60b6202f583d480bd609ce02f582c080bd60ea602f583ae80bd60bb202f581c180bd609aa02f581d980bd6073202f581d280bd605ea07ec8051c15ec014705d30051c1b24014705a30051c058c0147015b0051c16ac014705bf0051c16bc0147013d0051c1a34014705b10051c20fc014705a90051c1634014705950051c1da4014707630051c1d5c0147075d0051c15fc014706610051c1f6c014705690051c1c740147036f0051c1b6c014705570051c1b5c014701770051c166c014704450051c12dc0147034f0051c179c014700a30186c0234061b056b0186c0164061b032902e7405de0afe01778145805de02be017782d2805de04fe017780978036a029706c900a5c0a2c0297016300a5c057c029705a500a5c16c4029705af00a5c1da40297076700a5c15bc0297080f00a5c01bc0297012d00a5c0f9c0297027d00a5c17440297038300a5c164c029705d900a5c1984029707b900a5c1f6c0297056300a5c15a40681009d81458027602be009d80ad802760b4a009d82d5802760b7e009d82d780276027a009d8346802760b62009d82d680276102e009d83d4802760b52009d82ca802760ed2009d83b3802760e2a009d8400802760e4a009d81e7802760e46009d82eb802760bd6009d8214802760b9e009d8364802760ba6009d804e8052e00b2014b80468052e0112014b82b78052e101e014b80378052e025a014b82b28052e07ce014b813e8052e0ba2014b842e8052e0706014b82c98052e0b06014b82ec8052e0682014b83308052e0ac607b8804dc1654013705e5004dc139c013705bb004dc178c0137044b004dc16e4013705c1004dc1e0c013705ab004dc16b4013705bf004dc1ea4013705af004dc16c401370353004dc17840137067b004dc1a340137013d004dc052c01370711004dc200401370725004dc1c8c013705d7004dc17ac013705cf004dc026c02ef05a900bbc05dc061b05a50186c1b24061b04ab0186c1d14061b05350186c160c061b03b30186c179c061b014f0186c1764061b028b0404405de0b52017782f0805de0cf6017782ca805de0ece017783b1805de0bda017782a0805de09c2017781a8805de0bce01778288805de0b0601778056805de036a017782c9805de029e01778102807ea013705ab004dc16fc013705af004dc17840137013d004dc1a340137067b004dc165401370767004dc1d8c013704d9004dc17bc013702bf004dc12ac013705a5004dc145401370513004dc134c01370593004dc176401370107004dc026c02ef014f00bbc179c02ef020500bbc02b402ef01b500fd4052e0b56014b82df8052e0b5e014b82f08052e027a014b83468052e0cf6014b82d88052e0f52014b82f18052e0b2a014b82738052e029601778399805de0e6a0177839b805de0bb2017782e8805de0bda017780e7805de043a01778186805de09b2017782f7805de057201778134805de09560177813d805de0bd601778145805de02ee033182c18053a061b05b10186c1cdc061b05ed0186c1cd4061b05d10186c1ccc061b05d90186c16bc061b068d0186c19ec061b05a90186c0c340663052f0198c14d4066305eb0198c179c066306c90198c1fdc0663028b040440c360b52030d82d880c360e66030d82ec80c360e6e030d82f680c36043a030d839a80c360ba2030d80e780c360b5e030d834680c360cf6030d82f780c360956030d813480c360bd6030d813d80c360a8e030d814580c360fee05e680a5c16ac029705bf00a5c16bc029705e100a5c04f40297068d00a5c19ec029705b100a5c1ea4029705e300a5c1654029704e700a5c1da40297076700a5c1d8c0297075100a5c1d3c0297074d00a5c052c061b05830186c0ee4061b03b30186c0efc061b05d70186c1764061b05cb0186c1984061b001d0186c0c34066305a90198c13e40663014f0198c057c066300dd0198c03540663057d0198c0874066303e70198c17b4066305110198c1504066305290198c164c066304af0198c0cc40939030d82ec80c360b06030d82f080c3609b2030d82f780c36061a04a9832a812a6057204a9810e812a6029e04a980af80352061b05d90186c160c061b05e10186c1d94061b07630186c166c061b04f70186c0354061b015f0186c053c061b02bf0186c143c0bd5) (ReplayFast.packedGroup 3 0x1590053c056c014f015d0053c057c014f00a90053c172c014f00a700d4c1744035305d900d4c1ea4035300a900d4c172c0353001900d4c0434035305ab00d4c16fc035305af00d4c04f40353068d00d4c16c4035305ad00d4c205c0353067b00d4c139c0353058100d4c0674035307d500d4c0e8c035305d700d4c15e4035303d100d4c19840353084b00d4c02fc035300dd00d4c173c0353055f00d4c04b4035307d100d4c01dc035301cb02f3406760aca019d8183806760ba6019d80378022a015304e70054c1604015303bf0054c0c040749009d82d5802760b7e009d82d780276027a009d8346802760b52009d82f2802760136009d8235802760b1a009d82ca802760b3e009d82e6802760ece))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa783ab8029e02ce00a781458029e026600a7813f8029e0cca00a782cd8029e0bba00a782828029e06e200a782cc8132a013b05a9004ec1794013b009b004ec11ac013b0595004ec16fc013b07a9004ec16bc013b05b1004ec0274014f07110053c1c64014f07330053c1cd4014f03db0053c1cdc014f05d90053c1744014f05ed0053c028c014f) (ReplayFast.packedGroup 0 0x29e0bda00a782f58029e0d9200a782cf8029e0eb2))))
def a1 : List (Nat × Nat) := [(77,0x7983c41be0cc06402bc09c048), (78,0x36e10107983c41be0c80578138090041), (81,0xdb85001e60d006783341900af040012008202d), (83,0x5041f80f807983c41dc0d006402e81600af05382000f404801f00f007602a), (84,0x1e20cf05f02bc154091), (165,0x376141079832017c0bc05782000fa07902400f006e03201800a403e01b), (187,0x50417608003e81d00d803c01d80c005a024), (206,0x8f03cc19e0c8057823c0bc04801f00ec04001d), (378,0x36e0f3078833c19a0c805e02bc09002c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a3009dc14240277050d009dc0484027703d9009dc0c8c02770089009dc1204027701e302f34048e0bb20123834a8048e0bae012383418048e0b6a012383b88048e0b56012382df8048e0b5e0123809e8048e0ba60123804f8048e02a2012381458048e02be012380ad8048e0bde012382d68048e0cc2012382cd8048e09a20123806d8048e01aa012382f68048e025a012382b18048e003201238091804ee04f6013b8048804ee0ba2013b80f1804ee0b26013b802c804ee0e6a013b8384804ee067e013b82f3804ee06ba05ce804ec16ec013b00a7004ec026c013b05e5004ec139c013b0581004ec167c013b0767004ec1d94013b009d009dc16ac027705bf009dc1ea40277067b009dc16bc02770525009dc1a34027705ef009dc04ec029f046b00a7c1e5c029f050300a7c1404029f05ed00a7c166c029f04d500a7c1664029f02b900a7c09a4029f05d900a7c028c029f015d00a7c057c029f028b00a7c09fc029f067500a7c1b24029f05eb00a7c1324029f05d700a7c041c029f00db00a7c02f4029f057d00a7c15e40751013b82f2804ee09ce013b804d804ee0eca013b83b3804ee013a013b83d4804ee0a4a013b82dd804ee014e013b83a7804ee0eb2013b82f1804ee0276014f80a18053e08b6014f842e8053e0b12014f837981d220287075b00a1c1d440287074f00a1c1d640287030500a1c0c0c0287080700a1c118c0287058903a4404ee0bde013b82d5804ee0b7e013b82d7804ee027a013b833d804ee0f52013b82d6804ee09ce013b82c0804ee08de013b8239804ee0bce013b82e5804ee058a013b8057804ee1022013b80ad804ee02be013b8154804ee015a013b81d2804ee0aca013b8183804ee0ba6013b80f1804ee0112013b8045804ee024a013b840780a62015b068d0056c15f4015b03db0056c0e0c015b05d90056c0434015b001d0056c0364015b059b0056c08740ca9009d82dd80276014e009d804d802760bca009d8273802760ed2009d83b3802760e9a009d83ab802760f06009d83b88027610a6009d82dc802760b6a009d83318027607d2009d8398802760cbe009d81f18027607ca009d82f1802760cba009d83a3802760ade009d81c1802760aca009d818080276060e009d836f802760dc2009d836c802760bb2009d82e5802760ba6009d83aa802760822009d800e80276013e009d80a1802760b1e009d8048802760126004e804dc1794013704e7004dc16ec0137059f004dc1da401370767004dc1d4c0137075d004dc026c013b046b004ec0274015b00ad009dc16bc027705df009dc16fc02770783009dc1dc4027705b7009dc16e4027705b5009dc10bc027703bd009dc0fa402770731009dc1fb402770503009dc0f8c027703e5009dc217402770437009dc1c040277045f009dc1bcc0f1500ad804e802b60bca00ad804d802b608d600ad8273802b60b7600ad82c0802b60b3e00ad83ad802b60e9e00ad83a9802b60eb200ad83ae802b6015a013b83d4804ee0f06013b83b8804ee10a6013b82db804ee0b72013b82da804ee085e013b81de804ee0fda013b8281804ee09aa013b821b804ee08be013b82c4804ee0e92013b8368804ee0de6013b83f480e9a015b009d0056c1794015b009b0056c11ac015b04e70056c16ec015b05810056c167c015b075b0056c1d3c015b07530056c1d64015b075d0056c1364015b00ad009dc16c4027705bf009dc1e0c02770771009dc16dc027705b9009dc16d40277042f009dc0ef4027707ed009dc140c027703a5009dc135402770437009dc1fa40277045f009dc1b440277058903a4402b60b7600ad804e802b6014e00ad804d802b60b2a00ad82f2802b60ece00ad83b1802b610a600ad83cc802b60b5600ad82d6802b6015a013b82c1804ee0772013b81d9804ee0bae013b82ec804ee0cc2013b8091804ee0bda013b8268804ee0e6e05148091c175c0247067b0091c17bc024701410091c1a34024707650091c1d8c024702b90091c053c0247015d0091c0aa4024707eb0091c048c02770251009dc02f4027705eb009dc1664027705090287402b60b5600ad833d802b60b5a00ad82f7802b6028200ad8346802b608d600ad8273802b60b3e00ad8281802b60a0200ad83cb802b60b3600ad826a802b60b3200ad82f6802b60bb200ad815c802b604d200ad8051802b602ba00ad8145802b6055200ad813f802b60fd600ad833a802b60d9200ad8091802b60bd600ad8264802b60bae00ad8083802f2014f05b30053c1784014f07710053c0ef4014f05bf0053c2144014f073102d8402760b2a009d82dd802760ea2009d83a7802760b52009d804e8029e0b6600a782f08029e0ee200a781de8029e0f4600a782a68029e0a9200a7829b8029e0a8600a782d58029e0b5a00a782df8029e0bce00a782f58029e0bde00a782578029e0bda00a781288029e0e3e00a782d78029e0b6200a783bb8029e0d9200a7840a8029e04d200a783988029e053200a782158029e055e00a781aa8029e04ba00a780da8173a013b05a9004ec1794013b009b004ec11ac013b0595004ec139c013b05bb004ec1604013b059f004ec1da4013b0767004ec1d44013b074f004ec1d4c013b0759004ec1d5c013b075d004ec0274014f07830053c1dc4014f05b70053c16e4014f05b50053c10bc014f03bd0053c104c014f054d0053c1524014f05370053c150c014f040f0053c1fb4014f085d0053c179c014f05ef0053c12bc014f03a50053c029c015b05df0056c0f8c015b07e10056c1bcc015b03730056c117c015b04370056c1414015b059902654029e0afa00a782f68029e0d2e00a782dd8029e0bd600a783bb8029e0af200a783b88029e0b6a00a781de8029e0bca00a782738029e10a600a780a08029e04d200a78053802b6015a013b8432804ee04a2013b8332804ee024e013b809d804ca015b07530056c1d74015b05dd0056c1cb4015b03770056c0dc4015b031d0056c1e2c015b05d70056c173c015b03850056c02b4035305d900d4c041c02a5) (ReplayFast.packedGroup 3 0xdb009dc16640277059b04234048e0bca012382358048e09ce0123804d8048e0eca012383b38048e0b760123804e8048e077a012382da8048e0ee2012383d48048e0a4a012382f78048e0b56012380538048e0b7e012382d78048e027a012382d68048e0766012382ec8048e0d2a012381dc8048e0bae012383308048e0d06012381df8048e0b96012382c18048e0b3e012383a98048e0eba012382b28048e060e012381828048e0fda012382e98048e013e012380a88048e02b6012380ae8048e0276012384238048e100a012382f68048e04d20123815c8048a027705d3009dc175c02770769009dc1d9402770763009dc1d3c02770753009dc1d6402770757009dc1664027704cb009dc02f40277))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b30091c1764024706950091c0ee4024705d70091c1984024706830091c0efc024705cb0091c160c024705810091c1da40247074f0091c1d6402470123009dc116c027703a3009dc16240277057d009dc1d24027706f1009dc0f6402770725009dc1c8c027705eb009dc173c027702bf009dc0024027700a3009dc05740277015f009dc02e40277) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5e50091c11ac024704e70091c026c024707650091c1d9c024705bb0091c0274024703bd0091c16d4024707710091c1ea4024705250091c17bc024705ad0091c029c0247) (ReplayFast.packedGroup 0 0x247))))))
def a2 : List (Nat × Nat) := [(77,0x3cc1e20df06402bc09c048), (78,0x10007983c41900bb05802bc09c048), (83,0xe704001e60f106402bc090040), (86,0x9604001e60c805d82bc15604d0240104076011), (145,0x2000f307883341900bb057829809c048), (161,0x1e60ee06f034019e0cc06402bc11e04e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad8051802b60bda00ad8349802b604d200ad80e3802b6093e00ad80fc802b6068200ad8146802b60e7600ad813e802b60bc200ad833880532014707690051c1d8c014707410051c1c74014705850051c0284014703bd0051c150c0ea900a182f0802860d1a014c804fc15cc013f0597004fc056c013f0205004fc022c013f019d004fc07e4013f056f004fc1744013f0593004fc071c013f0341004fc1d040bd9009d83a6802760eae009d82dd802760bca009d8273802760136009d804e8027e0b62009f82ef8027e0b7e009f83c18027e0ee2009f82dc8027e0b6a009f82d98027e077a009f828e8027e0cc6009f83468027e0cbe009f80a08027e0cba009f80a18027e0e8e009f82b28027e0602009f81838027e08de009f836f8027e0dc2009f836c8027e0b96009f82e98027e0bce009f83858027e0822009f804f80286058a00a180f18028602a600a180ad80222013b009b004ec1794013b04e7004ec16ec013b0581004ec167c013b05d5004ec1d4c013b05a1004ec1d74013b009d0050c16a4014300a30050c02ac014303010050c0c1c014307ed0050c172c014305d30050c02b4014300af0050c16ac014305bf0050c16bc014301450050c06a4014305a70050c048c014301430050c0284046305e70118c151c0463054d0118c1504046305eb0118c1784046305ed0118c1ddc046302510118c027c0463083b0118c1a34046302690118c1b24046302670118c0a2c046302a90118c0a6c0463025f0118c09fc046306c30118c1af4046306b50118c1acc046302330118402860b5600a18183802860ba600a182df802860b5e00a180a280286060200a182e5802860ea600a183ae802860fda00a182b2802860b5200a1805080a1e03c60287814380c0e05520303815180c0e10760303804480c0e0116030380ce80c0e0bc20303802c80c0e0ade030382e880c0e0e62030382e780c0e05e60303838480c0e06b603488143c169c050f05ab0143c174c050f05bf0143c16bc050f01450143c16b4050f05a90143c06bc050f015b0143c20ec050f05e10143c1524050f05430143c17ac050f05ed0143c0944050f0269014c406be0b4e01af82d7806be028a01af8044806be011601af8092806be101e02988091c1794024704e70091c026c024705bb0091c02b4024701a90091c169c0247009d0091c1d4c0247075d0091c028c024700ab0091c1fb4024700af0091c16ac024703070091c174c024705bf0091c16bc024701450091c16b4024703010091c172c024705650091c16a40247046f0091c179c024700a10091c048c035f05e100d7c20ec035f015b00d7c0aa4035f01e300d7c0224035f008b00d7c0494035f080f014c406a60ece01a983b2806a60a3605ee809ec16bc027b0145009ec169c027b0251009ec078c027b008b009ec203c0531012382f28048e08d6012382f18048e08de012382f38048e0b760123804e8048e0ea6012383ae8048e0136012380518048e0156012383f68048e015e012382d58048e060e012382e98048e0b7e012382d78048e028a012382d48048e0a920123829b8048e0a860123828e8048e0bd6012382f68048e04a2012380f18048e0eea012381348048e0d92012380e38048e053201238158809f2015f07830057c1dc4015f05b90057c16d4015f05b30057c1b7c015f06e103af402b60f5200ad81f4802b60b6a07708055c139c015705810055c1d6c015707510055c116c015704590055c11ac015704fd0055c201c0157065d0055c0e1c015705b90055c0e94015707a903c14028e013a00a382d48028e013600a382f28028e09ce00a382dd8028e0b0200a383b48028e0eca00a383ad8028e0ea200a383a78028e0eb200a3809d8028e0da200a383788028e060a00a383798028e014e00a382c18028e077200a381e68028e076600a381df8028e09fa00a382eb8028e0b6a00a382f08028e0bb200a382e58028e08ba00a383418028e0cc200a383b88028e0d2a00a384038028e0b5600a382d68028e0b7e00a383d48028e014600ab82d7802ae07b200ab81d1802ae02ae00ab80af802ae027a00ab8388802ae0e2a00ab8392802ae0e4600ab82be802ae07be00ab82f5802ae0b9e00ab806e802ae109600ab8055802b6001200ad82b1802b6003200ad8090802b6104600ad82e8802b6036a00ad81a4802b609d200ad81a58179a014f05810053c2174014f038f01d3402760136009d82f28027609ce009d82dd802760b02009d83b4802760ece009d83b2802760eb6009d83a8802760e9e009d83ac80276014e009d804e802b60b0600ad81dc802b6076600ad81de802b6077e00ad82eb802b60bb200ad82da802b60b9600ad8341802b60d2a00ad83b8802b60b5a00ad82df802b60f5200ad82d7802b60a4a00ad82f7802b6024600ad82f1802b6003a00ad80a7802b6015e00ad809d802b60da200ad8378802b60de600ad8403802b607b200ad81d1802b608ba00ad8388802b60e4a00ad8056806a609f601a9832a806a60bd601a98143806a60b4a01a9815c806a604d201a9810e806a60d92027e80a7c16ec029f05b500a7c1dc4029f05ab00a7c16fc029f05af00a7c04f4029f05cb00a7c1794029f056500a7c0c1c029f014300a7c174c029f058f00a7c027c029f015100a7c0554009d00af804e802be076600af82ec802be077e00af82e5802be024600af82f1802be003a00af82f2802be09ce00af804d802be0eca00af83b3802be0b7600af81de802be0b6a00af83b8802be0f5200af8292802be0bde00af8053802be0d2a00af81dc802be0bae00af8330802be0d0600af82c1802be0ed200af83ad802be0ea200af822d802be08b200af8237802be100e00af82f3802be0e0600af81c3802be015e014f84088053e07ce014f80af8053e0e6e014f806a8053e043a05ec8091c16ec0247009d0091c0ef4024705b50091c1dc4024705ad0091c026c024705e50091c139c0247074f0091c1d640247046b0091c048c029f039f00a7c0ddc029f045b009dc16240e91) (ReplayFast.packedGroup 3 0x8b0091c15bc024703e30091c0e3c07c100ad839b802b60ece00ad83b1802b60f7a00ad827081442013f009d004fc1fcc013f0783004fc16e4013f05b7004fc1d4c013f075d004fc1fb4013f042f004fc178c013f06dd004fc1b84013f06df004fc1144013f0031004fc0644013f04e7004fc077c013f0597004fc027c015b00ad0091c080c024701f90091c071c024701c90091c17b4024700a302e8402b6013a00ad80ef802b6032200ad8018802b60fe600ad83c1802b60b7200ad83a9802b60eba00ad83f6802b60dbe00ad836e802b60b6e00ad8217802b60bc600ad804f802b60dc200ad8228802b609ce00ad82b9802b60b2e00ad83a8802b60e9a00ad8045802b6033a00ad82b7802b60ba2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5df00a1c048c028701c700a1c07e40287020300a1c022c0287056f00a1c05040287073300a1c1cc4028705d900a1c17840287010d0422405060ed2014183b38050607c6014181c780f82024705df0091c0274024700310091c0644024705730091c165c024707690091c1d9c024705ed0091c1cdc024700ad0091c164c024701f90091c080c0247) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d004fc00c4013f0191004fc1fcc013f0783004fc16e4013f05b7004fc15cc013f01df004fc165c013f0753004fc1d74013f07ed004fc10bc013f05e3004fc027c0287) (ReplayFast.packedGroup 0 0x13f))))))
def a3 : List (Nat × Nat) := [(78,0x1e60f106402bc09c048), (79,0x1e60f1067832015e08f04001fc0c204801f008003e011), (80,0x2800f3064030010004801f00ec070020), (81,0x14007e83cc1e20ee06803301900af052027412808002400f8076020), (83,0x1dc0bb05802bc14c08e), (85,0x4041e60f106f033c1900c605d82bc11c04e), (86,0x1fa0f3078837017607c), (87,0x1ce0db04041e6085), (145,0x1e60f106402bc10007c030817809003e01d008003e011), (157,0xe606b032018e086), (158,0xdd85f823c09e04001fc0f206101b808003e00e), (160,0x1e60bc05d82bc13403a), (167,0x7983b81bc0cc064030015e090047813809004101e00e006000c), (212,0x3cc1dc0de06402f80fc048), (215,0xdd85f823c0b704f02000fe05e01b808003e00e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34d8276812c2066305970198c15c4066305a90198c14b4066305ed0198c072c066300790198c080403f1031d82f780c7607e6031d82cb80c760ae2031d83b380c760eca031d82f280c76013a031d827680c760bd2031d829080c760336031d82d480c760a5a031d82f680c760396031d803c80c76040201f88186c1794061b05970186c1d9c061b07650186c172c061b03010186c0c14061b05d10186c1a44061b006f0186c0b9c061b05cf0186c194c061b030d018ec17bc063b03f3018ec13b4063b051b018ec1484063b0595018ec14b4063b0533018ec17b4063b05eb018ec072c063b01b5018ec01e4063b0201018ec16a403f5030d82e780c3600de030d834880c360bca030d82e580c360602030d82b980c360292030d80f180c36060e030d802c80c36011a030d804a80c3205cf07530173c1d7405cf03650173c0c4405cf03130173c1b4c05cf02d70173c0b9c0f15030d82e580c360b9e030d833f80c360ca6030d83ee80c3600da030d82b180c360abe03148183c15cc060f009d0183c17a4060f05bb0183c1da4060f07650183c16ac060f05dd0183c1cb4060f07710183c0fb4060f071f0183c15ac060f05b30183c0f5c060f008d0183c0dc4060f015b0183c175c0607068303cd4077e0b1e01df80ef80c0e031e030380c880c0e0316030382f480c0e0b96030382f180c0e077a0303808480c0e0b4a0303834980c0e04d20303817f80c0e060a030382e880c0e0606030780e580c1e00de0307839680c1e0ad60307841b80c1e012e0307814280c1e00f20307833b809f2060b07690182c1d8c060b07530182c1d74060b073b0182c0bbc060b035f0182c2154060b03130182c1fc4060b06d90182c1c24060b06d70182c16e4060b071d0182c1e0c060b071f02d640c0e04d20303834980c0e0b4a030382d380c0e0b2e030383b280c0e0ec6030382e880c0e03960303803780c0e10420303840c80c0e04a2030380fd80c0e0bd6030382c880c0e0e56030382a48143205ff05cb017fc160405ff075b017fc1d4c05ff075d017fc174c05ff03f1017fc0bfc060703570181c0c4c060703110181c0bc4060702eb0181c0b9c0607078b0181c1b9c060706e50181c0eac0607034d0181c0f7c0fd1028782b980a1e01120287804580a1e0ad6028782b780a1e00de0287839680a1e033a0287809280a1e0b72028782d681e0a021307670084c1d8c021305ed0084c1cf4021305430084c13440a2900a3804f8028e0b9600a381df8028e08e600a3804e8028e03be00a382cb8028e0ece00a383b18028e021200a382f68028e01460287839e80a1e0a860287810280a1e0a26028782c9807e2021305cb0084c0c04021307f30084c1e0c021301df0084c169c021305970084c09a40213022b0084c060c021302970084c0aac021301f90084c071c021301cb0084c178c021305d10084c0bbc0213035f01894028e013a00a383f98028e0f0600a382dc8028e09ce00a382cf8028e0ece00a383b18028e0ea200a383a68028e0eae00a382f68028e0e7a00a382a18028e0a2600a383cb8028e0b2600a383a38028e093a00a3836f8028e0dc200a2804fc0274013f07f3004fc1e0c013f05b9004fc139c013f05a7004fc1d44013f074f004fc077c013f0597004fc15cc013f04af004fc167c013f0767004fc1d8c013f074d004fc0644013f0031004fc027c021301090143c177c050f022b0143c17b4050f03030143c0a1c060b03bd0182c1cf4060b05430182c144c060b07970182c164c060b01f90182c1274060b02030182c15c4060b00890182c022c060b056f00ce40a1e0bc20287814380c160cf600a08181c17b4060705730181c165c060707670181c1d8c0607015b0181c08140607008b0181c07e40607006f0181c164c060705d10181c1d04060705130181c13840a21028782f080a1e0ae6028783b280a1e0ec6028782ee80a1e04660287811880a1e0ad60287804480a1e02b60287810180a1e0142028783d880a1e0d0e028782c880a1e0bd60287829d81432046705850119c1c94046707230119c0284046705eb0119c173c046702050119c06d40f61022b82dc808ae0b6e022b82b9808ae03be022b82ea808ae0b9a022b82d0808ae0d26022b8134808ae029a022b8044808ae0116022b82b5808ae0ade022b8037808ae00e6022b80ce808ae0456023382ee808ce0462023382c2808ce0e4a02338391808ce0142023382f5808ce0b9e02338102808ce036a07b08118c1da4046307650118c0f4c0463037b01ea408ae0bc2022b80ef808ae0b4e022b82e6808ae0b42022b833d808ae00b2022b802f808ae0142022b8102808ae0552022b83d8808ae10be022b82c8808ae0d42022b8128808ae0d3a022b80de806da033b05d100cec15ac033b074d00cec1d5c033b072d00cec0164033b073b00cec173c033b072900cec1f0c033b035b00cec1c14033b06d900cec0d24033b034500cec0be40e8d014d82d28053603be014d82d3805360b2e014d810180536050a014d8151805360f62014d80fc8053610be014d814b805360d42014d80df805360d82014d8354805360456014d834e805360412014d8359805360d76014d835c809fa0213009d0084c00c4021301910084c1fcc021307830084c16e4021305b70084c139c021305730084c165c021305810084c167c021307530084c1d74021308530084c048c021301430084c05040213056f0084c022c0213015b0084c031c021302030084c07e4021301c70084c072c021305e30084c17440213046b0084c10bc021303330084c1e2c0213014d0084c0ef4021303e90084c029c021303a50084c15e4021303770084c1bcc021303730084c0e0c021305dd0084c1194021305d70084c1764021304370084c19f4021306610084c0424033b050500cec16640179014d82f0805360d2e014d842180536029a019d82c1806760cf6019d80538067606ee05dc80a1c165c0287073300a1c1cc40287073500a1c1764028705e100a1c17440287010d00a1c072c1089) (ReplayFast.packedGroup 3 0x34f801880d3e0116034f804b80d3e0126034f810180d3e0662034f832980d3e0b9e034f839480d3e057a034f80e580d3e069a034f839e817b2057b0597015ec1d94057b0763015ec07e4057b07b5015ec16a4057b02bd01a7c1644069f050d02f540d360bda034d82b380d360ece034d83b180d360b26034d80e480d3600ea034d828880d360bc6034d802780d3609a2034d826b80d360bd2034d808881762066305710198c1d9c066307630198c01e4066307c50198c20a4066305930198c072c066300190198c178c066305ed0198c17640663073d0198c135c0a21031d82cb80c760ece031d83b280c760ea2031d83a780c760bde031d81f980c76063a033180c880cc60662034d829080d360a3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f01a9c1a4406a7057301a9c022c06a7009701a9c024c06a7020301a9c0a1406a7033101a9c19dc06a7065301a9c173c06a7072901a9c0d4c06ab019b01aac065c06ab05e901aac178c06ab010901aac072c06ab05a501aac09a406ab02b7013e40d4e0ace0353802880d4e00ea02bc81a8c159c06a3019b01a8c045c0099034f82b980d3e0322) (ReplayFast.packedGroup 0 0x1a9c052406a7))))
def a4 : List (Nat × Nat) := [(79,0xf3078833c1900af04001fc0c204801f008003e011), (81,0x3cc1e20cf064030415e08003f81840a004801f00ec04001f), (132,0x3cc1e20cd06403040f8048), (161,0xf306402f417608003e81840bc05002400f8040011), (166,0x47c10007f03e81e80e4061028013c08a03e01e0088040012), (206,0x1e60c8062830415e09a024007c038017), (239,0xf3064030415e08003f81840a204f02400f8076020), (277,0xe283cc1900af04001fc0fa061028013c09003e01d808003e00e), (280,0x1e60b805b82bc12c036), (281,0xf306403001720b704001840bc05002400f8076020), (323,0x11e07983201820af03b817809003e01d808003e00e), (350,0x5801e60c805c01fc0c205e02e0140090020), (371,0xf306803341820b004c824411c010), (383,0x3cc1a00cd06403041600af02400ec03c010), (385,0xa001c40c204101f00f0052020), (386,0xf306803341820b00578274122010), (387,0x1e60c806082bc0c205e027012007c03c01b008003e01a), (390,0x1e60d006683201820b0057818409c04801d808003e010), (398,0x3cc1900c105782780fc06102f012007802000e8068028011), (408,0x8e03cc1900c1030812007802000e8068028011), (422,0x2200f306402f00f806102e814009002000e805402200e), (423,0x3cc1900c103f81840bc04f02400f807802000f8074034011), (424,0x8801c40c2029010004401c008), (425,0x1e60c806081fc0c205e02400ec04001f00e804401c008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f008bc15f4022f0867008bc09a4022f05ed008bc1514022f04d7028a4023e0bb2008f82c18023e0732008f81ce8023e09aa008f83868023e0bd2008f808b8175a0083006f0020c1a44008305710020c15cc008305d50020c1734008307670020c1d94008305a10020c165c008300410047c17bc011f008f00d5c00c40357002f00d5c00b40357002b00d5c1794035705db00d5c13b40357031d00d5c0fcc0357009d00d5c14840357066f00d5c19dc0357065b00d5c1964035705e900d5c16a40357052d00d5c14cc0357078900d5c066c035705ed00d5c17ac0357020700d5c0684035701cb00d5c07e40357028d00d5c20640357027700d5c20d40357026b00d5c085c0357069d00d5c1acc035701ab00ddc082c0ef5008f80378023e0d22008f82b98023e011e01bb80dd80d360bb6034d80a380d360116034d804b80d360126034d810180d360662034d832980d360b9e034d839480d36032e034d80e580d360bda034d839e80d320377008f00ddc01040377006f00ddc1a440377057300ddc0c740377004b00ddc194c0377009300ddc080c037705cf00ddc1ca40377019700ddc072c037705ed00ddc1cf40699019782cb8065e0eca019783b18065e03f2019783da8065e0b52019782c88065e037601978286817aa011f00410047c17bc011f006f0047c1a44011f05730047c1d9c011f07650047c066c011f01910047c065c011f05e90047c16ec011f05e50047c178c011f009d0047c14dc011f04e30047c0424011f05db0047c1484011f01470047c1e8c011f03ef0047c022c011f07710047c1774011f015b0047c16cc011f067b0047c0404011f02cf00a94012e0ae6004b80458012e011e004b80a28012e0ad6072c8020c01bc008306910020c1754008305cd0020c05240083034f0020c012c0083055f0020c010406a7057b01a9c0d4c06e7002f01b9c00b406e7002b01b9c1f7c06e705db01b9c1e2406e7030701b9c004406e7037b000540d4e0d220353803780d4e0292035381a780d4e0b760353802080d4e10020353802580d4e0ae2035382b980d4e01160353804b80d4e0406035381a980dce0bd2037381ab80dce00ee0373802380af206af01cb01abc072406af010902f140d4e02920353803780d4e0d22035380cd80d4e0582035381aa80d4e0bda0353839e80d4a0083004b0020c05240083006f0020c1a44008305710020c15cc008305d70020c00240083000f0020c173c008307290020c010406af002f01abc022c06af009701abc024c06af020301abc0cc406af035701b9c066c06e7019701b9c011c06e705e901b9c178c06e7007701b9c072c0211035782b380d5e009e0357803a80af20083004b0020c175c008300090020c173c008307290020c001c008300050020c003c0083055f0020c1a440083006f0020c05240083034f0020c165c008305710020c15cc008305d50020c1734008307690020c1d9c008307630020c1d44008307530020c1684008307570020c1d74008305db0020c0274008303070020c0dcc008305e90020c214c008307990020c0fa4008307310020c066c008302c10020c0d54008305ed0020c0d4c008305650020c00ac0083004101abc1e2406af01a101abc0d5c071f056901c7c19cc071f065b01c7c1c74071f038f01cfc1764073f036f01cfc1b3c073f033701cfc0f9c073f057d01cfc0374073f00df01cfc0384073f007701cfc0234073f01c101cfc017c0d39038f82d680e3e0e62038f81f480e3e0e52038f81d880e3e0706038f842880e3e0756038f829f80e3e07a2038f824380ca206af059701abc01bc06af069101abc173406af05a101abc0cc406af07dd01abc080406af005f01abc07e406af01c501abc07040d39035382cb80d4e0ae60353804580d4e012e0353804980d4e04060353819880d4e069a01f88025c1a440097006f0025c05240097034f0025c16ec009705670025c0d4c009705650025c00bc009705db0025c0274009705e90025c066c009703570025c1964009700170025c0cc40097007d0025c012c071f011701c7c0444071f011901c7c175c071f05d901c7c16cc071f07c903b840d5e0d220357803780d5e0292035781a780d5e06a60357801780d5e0bb60357818380d5e06f6035782e780d5e0e520357804e80d5e0bd2035780cd80d5e0582035781aa80d5e0bda035782b280d5e0b76035782b980d5e0baa035782e680d5e0b42035781ab80e3e071e039f82d880e7e0b7e039f83c180e7e0ee2039f82db80e7e0b66039f808c80e7e0efa039f80ac80e7e0f42039f835280cc2071f05db01c7c0ed4071f05a701c7c159c071f085301c7c1e64071f03e901c7c1f4c071f05ad01c7c1f24071f053f01c7c0dc4071f05d901c7c17ac071f00a701c7c0064071f011101c7c0944071f059d01c7c012c071f029d014a40d5e0d220357803780d5e0292035781a780d5e06a60357801780d5e0bb60357818380d5e06f6035782e780d5e013a035782f480d5e03360357816080d5e06aa035782f680d5e0aca035782cb80d5e0bae0357808b80d5e06ae037281bdc15cc06f7065301bdc016406f7033101bdc025c01190373834880dce00de037380a480dce069e0373804e80dce0bd20373818380dce0b76037382b980dce0baa037382e680dce0b42037382d880dce0b7e037383c180dce0ee2037382db80dce0b660373818180dce02b2037383d080dce0d4a033081abc175c06af067d01abc159c06af006f01abc15c406af057301abc214c06af079901abc16b406af035701b9c006406e7066101b9c012c06e7009301b9c030c06e7008d01b9c0484017d035782d680d5e0bb6035781f480d5e0e52035782b680d5e0e7a035783b480d5e0ece035783a880d5e0ea6035782ec80d5e0762035781c180d5e10a2035781d580d5e07ce0357829f80d5e07a2035781bb80d5e066e0357824380d5e0d9e0357837a80d5e05c6035781ce80d5e0e36032881aac165c06ab069101aac15c406ab05a501aac09a406ab01cb01aac206403f1) (ReplayFast.packedGroup 3 0x1ab839e806ae0a2601ab82c9806ae092201ab803b806ae003605e28003c176c000f06910003c1da4000f07650003c09a4000f08670003c001c035705d700d5c1f9c0357072700d5c214c0357013100d5c1994035705dd00d5c0fb40357037101eb4001e0afa000782d38001e0bb6000782b38001e0baa000782e68001e001e000780028001e000e01ab8027806ae0ac601ab800d806ae002601ab800c806ae0bc601ab83c4806ae0bb201ab8069806ae0e7201ab81d8806ae01a201ab81cc806ae0d8e01ab826a806ae052e01ab815a817a2022f0139008bc024c022f0567008bc1a44022f0767008bc1d8c022f004d008bc0144022f0563008bc006c022f0019008bc178c022f05d9008bc1ce4022f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f83b28023e009a008f80288023e0ac6008f800d8023e0032008f82f18023e0bb2008f839c8023e011e011781c18045e0b62011782df8045e022e01bb82f7806ee0a7201bb81f9806ee0a4201bb8272806ee09da01bb82f4806ee0b7a01bb808c806ee0b660770808bc01bc022f0149008b406ae0ae201ab83b3806ae0ec601ab82f6806ae0a8a) (ReplayFast.packedGroup 0 0x23e0126008f82b38023e0ece))))
def a5 : List (Nat × Nat) := [(3,0x17e09d04401e60e106403040fe07d02f014009003e01d80b804001d00d004401c009), (32,0x3cc1900c1030817809003b010007c03a011), (37,0x8f03cc1900c1057817809003b010007c03400e), (71,0x47c1e60e1064030415e05002400ec04001f00e804401c008), (203,0x2c00f306402e00c205e02e0140090020), (213,0x8e03cc1c20c806081f009003c0100074034011), (426,0x10007f03e81840bc05001d808003a01a), (427,0x7983c41900c1030817409001d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7570024c0124018f05d90063c0444018f00b90063c17b4018f05450063c1cf4018f05150063c144c018f059b0063c124409b500b98348802e60b4a00b98134802e6056a00b98023802e6043600b9806f802e6050600b9806a802e60cea027e8024c1994009306910024c1754009305cd0024c1684009307390024c0ec400930049005cc17b4017301ab005cc151401730159005cc108c017302c3005cc04640173067b00a9401260b4e004983488012604d20049815a80126008e0049809b801260542004984338012602620049814b801260afa004982ce821ba008f05710023c01dc008f007b0023c070c008f01cd0023c1964008f069d0023c06840f11002782d38009e0bb6002783488009e0baa002782e68009e012e0027809c8009e050a002781518009e0356002781348009e056a002784338009e052e002782be8009e0b3a002781118009e001e002783e28009e002e0027800c8009e0f120027806980342001f08670007c15f4001f05a50007c19ac001f06770007c04c4001f027f0007c21bc001f021b02ec4001e0082000782f38001e00de000783488001e0ae6000783b38001e0eca000780038003e001e002782ed8009e028e002780458009e012e002780ad8009e01c20027807b8009e0272002781518009e0356002780238009e0bde0027829c8009e0172002782b18009e004e0049800c80126009200c782f18031e02de00c780c98031e0b7600c782f28031e094e00c7828f8031e0f4600c781f78031e0ee200c782ee8031e0b6600c7833d8031e059a0152805cc179c01730539005cc1a44017301ab005cc163c01730571005cc01dc0173007b005cc164c017301cf005cc19cc01730653005cc178c017305cf005cc1ca401730369005cc1304017304a7005cc179401730193005cc17a401730053005cc0154017305d9005cc032401b90055829c801560e72005581e28015609aa00558103801560a3205028029c160c00a700fb0029c040400a705d90029c1ce40845004783488011e0356004782b88011e04d2004784338011e01fe004782be8011e0192004782f48011e0a9a004780228011e00f6004783358011e0ca6004780988011e0b9e004784298011e0f3207cc8022c1764008b05630022c009c008b008f02f14003e000e000f80208003e0bce000f83b38003e0eca000f8007801160bde0045829c8011607e6004582908011609ca00458276801160bd2004580c981792001f06910007c01bc001f00410007c179c001f004b0007c025c001f01ab0007c0a8c001f02850007c04e4001f00c70007c024c001f00070007c15c4001f05730007c1da4001f07670007c1d8c001f07510007c1d4c001f07570007c1d74001f01490007c09a4001f08670007c15f4001f000f0022c011c008b007b0022c15a4008b066b0022c19cc008b06530022c04c4008b05cf0022c214c008b07990022c0fa4008b07310022c0f9c008b07290022c1f9c008b07cf0022c0cdc008b071d0022c1b3c06dd000f83488003e0356000f81348003e10ce000f82be8003e0b4e000f82d28003e001e004582b180116004e0045800c801160092004582f1801160bb20045839c80116076200458047801160732004581ce801160bd2004582cd801160aee0045838680116056a004582eb80116052e0045813f80116046e00458338802e2001f05670007c1a44001f05710007c014c001f007b0007c160c001f00550007c19ac001f06530007c17a4001f01310007c173c001f03e90007c1cc410d1000780208001e0bce000780378001e0d22000782b98001e000e000f82c08003e028e000f80458003e012e000f80ad8003e0126000f807b8003e0272000f81518003e0356000f80288003e0abe000f80b68003e0bde000f829c8003e001e004582b18011600360045800c80116008a00f182f1803c60bb200f1839c803c602de00f180c3803c60bae00f18393803c6078200f18386803c6070200f181ce803c60af200f182be803c2030f053900c3c1604030f000900c3c173c030f072900c3c0da4030f018500c3c16cc030f07cd00c3c109c030f077100c3c0fbc030f05bb00c3c1774030f022900c3c02c401d901858166806160d06015280b7c176402df058100b7c17a402df03c500b7c135402df047500b7c023c02df050300b7c15f402df059d00774003e00a2000f82b38003e0ae2000f80278003e00f6000f82c18003e001e016f807d805be0202016f8329805be0bae016f82ec805be0b9e016f8393805be0e72016f81b48108a02db069100b6c06ac02db026900b6c219c02db057d00b6c032402db05d900b6c1ce402db00ff00b6c17a402db03c500b6c153402db016d00b7c158c02df001b00b7c023c0bc5016d82b3805b60d22016d82b8805b6009e016d803d805b60202016d8335805b610a2016d8429804c201ff05a7007fc089c01ff02b5014b4023e0e72008f81e28023e09aa03988028c159c00a3004d0028c0144011f00ff0047c03ec011f01050047c158c011f001b0047c175c011f05d90047c17a4011f05e30047c13540ff5000780208001e0bce000782b38001e00de000783488001e0ae2000782ea8001e0b9a000783b38001e0eca000782ed8001e00960007804b8001e0126000780c48001e0356000780478001e000e016d82f7805b60a72016d81f9805b60a42016d82ce805b609ca016d8276805b60bd2016d82f2805b6030a016d80c3805b60c8e016d82c5805b60376016d8027805b6002e016d800d805b60026016d800c805b60f12016d82ec805b602da016f80b78082e0e72020b81d88082e040e020b82e78082e0ca6020b80048082e1072020b803c8082e0bae020b834d8082e039a020b83f38082e0d62020b83c18082e0d3205b68103c1ca4040f03690216406ee001e01bb8088806ee023201bb82eb806ee0bb201bb83938045e0e7207ca8003c0104000f05e70003c176c000f006f0003c012c000f008f0003c1a44000f00970003c06ac000f02a30003c04e4000f00930003c0524000d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2780208009e0bce002780378009e0d22002782b98009e0ece002783b18009e0292002780138010e011a004382b58010e0e5a0043802c8010e00be004382e78010e0e52004381b48010e00920043800d8010e0032004380218031e0bc600c782ec8031e0e7200c78063803760bda00dd82a28037609ae05148063c0ec4018f07390063c1ca4018f06650063c169c018f02690063c0ad4018f00c7006ec152c01bb05eb006ec1ddc01bb0251006ec0a6401bb02a9006ec0a9c01bb0153006ec04c401bb03e903e74031e06d200c783948031e0cca00c781038031e084600c781f48031e0cf600c780988031e02ce01528024c17a4009305d50024c1734009307670024c1d8c0093075b0024c16840093) (ReplayFast.packedGroup 2 0xf07670003c1d94000f00410003c179c000f00070013c00c4004f002f0013c1794004f05db0013c009c008705ef0021c14e4008703f30021c13b40a41002780038009e0062002780178009e0bb60027804e8009e0bd2002782dd8009e0056002780168009e0aca))))
def a6 : List (Nat × Nat) := [(3,0x1e60c8060817809003b010007c03a011), (7,0x2f813a07983b81900c1057823810007d03d01c409003e01e00ec034015), (34,0x1e60f1064030415405102400b002200d), (35,0x11c03e81c80ac03c011008003a01a0090030014006), (40,0x8803cc1900c1028012005e02000e804401c008), (41,0x2000f306403041700a002400c405e011), (42,0x1fe0f1070837c1a00cd06082b4132070), (71,0x3c419a0c105682a811802c), (92,0xac03f81f40e407102b00ec06002d011008003a01a0090030014006), (127,0xbf01fc0fa07a038817807c02f), (139,0x3841820be05c02b4152040), (194,0x14003e81c408203e01e00c0052020), (259,0x4001c20c105f02f0160099)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x309806d80c2601f20424813cc214c04f307990424409be0bd2026f81e5809be0bb2026f80dd809be09aa026f837e809be0a06026f827180c22046f036b011bc165c046f05a5011bc15c4046f0751011bc1d34046f05e3011bc073c046f0023011bc1264046f0079011bc1764046f04bd011bc19bc046f0653011bc1ce4046f05cf011bc1ca4046f02df011bc1204046f0423011bc175c046f05eb011bc0b24046f00fd00a9401560bd20055829c801560b2e00558348801560ae20055803b8015600f6005582c980156039e00558339801560ca600558260801560bc6005582e78015600aa023782ec808de01920237806b808de04ea08668111c1d9c044707650111c0fcc044704e502904067e0b4a019f82e58067e0d22019f82b88067e0ea2019f83a98067e0e9a019f83ae8067e0bce019f80138067e0396019f82b18067e0936019f803c8067e0ad2019f83358067e0cee019f83298067e0b9e019f83948067e06ca019f80cb8067e0b1e019f81118067e0bd2019f80cf808de032a023780c7808de04ee023780fd808de0bc6023782f2808de0b36023782c8808de088e02378222808de064a02378218808de0db20237816b81e2a0447058f0111c172c044703650111c179c044705ef0111c1d9c044707650111c1d440447074f0111c1d4c0447075d0111c14dc044703cb0111c0c4c0447030f0111c0b5c044702db0111c1e2c044707f10111c0bec044706ff0111c176c044705e50111c12c40447018b0111c147c044705e30111c111c044703eb0111c1354044701350111c03240bb1018780038061e0b96018780378061e0d22018782b88061e0ae6018783b38061e0ec6018780a48061e01160187804b8061e02b60187809c8061e0406018781428061e0546018780c38088e0bb6022380c48088e06d6022381058088e0bda022382a28088e0e7a0223832a8088e01e2022382898088e0bc6022382c98088e00f20223803b8088e0cde022383298088e0046022382e78088e0bb2022383948088e0786022382698088e0846022382f48088e0586022380818054a041706910105c15c4041705a50105c09a4041700ff0105c219c041705e90105c15f4041700c90105c0f2c041705d90105c1ce4041701bb0105c178c041701cf0105c01e4041700770105c19dc041705630105c09e40417059b01cc406ee05e2008e80c4c169c0313069100c4c15c40313075d00c4c17540313060500c4c1d4c031305cd00c4c17ec0313061700c4c1d6c0313075100c4c1d3c0313075900c4c1d34031305e700c4c009c0313004100c4c17b40313004300c4c1cf4031305e900c4c0b040313022700c4c031c0313029700c4c0a54031305e300c4c09c40313026f00c4c03c40313062700c4c18cc0313053f00c4c1e34031305eb00c4c09440313024f00c4c0934031305ab00c4c188c0313062f00c4c1e0c0313063100c4c16dc031305b900c4c18b40313063b00c4c10bc0313062b00c4c17c40313062900c4c17cc0313062500c4c17d4031305f700c4c17e4031305fd00c4c17fc0313060100c4c180c0313060700c4c18240313060b00c4c18340313060f00c4c18440313061300c4c18540313076f00c4c18640313061b00c4c18740313062100c4c187c031306a500c4c071400f1018780378061e0ae6018780a48061e0116018781518061e050a0187809c8061e02b60187804b8061e000e018782e58061e0d22018782b88061e0ed2018783b38061e0ec6018781dd8061e030e018981b580626001e018982f6806260a8a0189839e806260caa01898078806260a26018982f1806260b260189803c8062600ee01898337806260ad201898329806260046018982e7806260bb2018983948062609a601898211806260e3a018982f4806260586018980a9806260e1a0189808a8175a001f05cb0007c0dac001f03bb0007c169c001f06910007c09a4001f01890007c17a4001f02b50007c0a5c001f059d0007c0894001f05e50007c0c04001f04710007c003c0377031300ddc158c0f89018982e58062606d6018982cb80626077601898348806260ae2018983a8806260e9e018982a68062608f6018980c4806ee0f8a01bb803c806ee0ac601bb82c9806ee062601bb8260806ee060204ac80c4c1a440313066b00c4c194c0313013100c4c173c031303e900c4c1cc410d1018780038061e0b96018781dd8061e00de018782b98061e0292018780458061e050a018781228061e04060187809c8061e012e018783488061e0ece018783b18061e0bce018780138061e0ac6018780208061e0bda0187839e8061e0086018782f48061e0582018780638061e0bc60187806e8061e01e20187829f8061e0bd6018782438061e02de018784358061e03f2018780da8061e0b26018780b68061e0a22018782eb8061e0b36018780858061e0422023880b7c172c02df03bb00b7c052402df058f00b7c077c0619016d8393805b60b96016d81dd805b60ea6016d83ae805b60b9e016d81b2805b605be016d818c805b6064a016d838381fc201e305ed0078c1d9c01e307630078c195401e304490289403760bda00dd8348803760ae200dd83b3803760ec600dd82ec8037609ae00dd828880376073200dd82c9803760afa00dd81c18037600f200dd8335804d2018f01c90063c065403f1004982f6801260ece004983b1801260ea2004983a6801260caa004982898012609ae004982c981272008705ed0021c1cf4008705e70021c15c4008707670021c1d8c008707510021c1d34008703570021c0424008705430021c12740a2500418348801060ae2004182d280106056e004180e58010604d20041803c801060cee027c8013c179c004f05710013c1da4004f07670013c1d8c004f07570013c1d74004f00770013c01ec004f05930013c072c004f01c90013c15a4004f06730013c194c004f05ed0013c178c004f05cf0013c1cf4004f08250013c1444004f07290013c0d94004f071d0013c121c004f04d70013c0c94004f02df0013c0b6c06dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2dd813180b76012e02dd82b880b760ece02dd83b280b760eb602dd83a780b760ea602dd83ac80b760eba02dd803b80b7600f602dd82c980b76039e02dd833780b760ad202dd833b80b760ca602dd82f180b760b9e02dd823b80b76098202dd825e80b76094e02dd82c880b76090202dd82f280b760bd602dd811480b76058e02dd812d80b7609de02dd810880b760a4202dd82eb80b7607de02dd81e480b760fc602dd83c780b760ad602dd837580c8204df05390137c172c04df036b0137c025404df00970137c1d4c04df075d0137c0eec04df03f30137c08dc04df05630137c09bc05bb05e3016ec11dc05bb0313016ec0c3c05bb07f1016ec157c05bb06d9016ec0b6c05bb02dd0175c16e405d705cf0175c175c05d707830175c194c05d706890175c01b405d7005902d5409be0ae2026f80e7809be0046026f803c809be0bb2026f8329809be0e72026f81038173a046f05cb011bc0eec046f036b011bc15c4046f0753011bc1d74046f0077011bc01ec046f01cf011bc194c046f05e3011bc173c046f0477011bc0b9c046f07f1011bc0b6c046f02eb0187401560bde0055829c801560b96005581b5801560d22005582b8801560bd2005581e58015608f600558111801560bb60055802a808de0ac602378189808de061e02378371808de046e026f813780c260afe0309806480c2610ce0309813c80c26026a0309833580c260cd20309833280c2600f2030982ee80c2604ea030981f780c260e3e) (ReplayFast.packedGroup 0 0xb760bb602dd82cf80b760bde02dd829c80b760b9602dd81b580b760b2e))))
def a7 : List (Nat × Nat) := [(7,0xbf05f027411c07983841900c105782780fe07d02f012007c03b0100074034010), (19,0x8e03cc1c00c8060824409003c010007403400c), (32,0x17c08e01fc0fa06101d808003a01a), (33,0x7983c41c00c806081f009001d), (36,0x10007983801900bc05682700f8048), (42,0xa004e825811c07983841900c104f01f80fa07002400f807602000e806802000e), (99,0x16007002000e206102f013404001d), (110,0x13a08e03cc19a0c805e02c015e08c03e012007c03b016008003a01a), (120,0x4001e60cd06402f00f8048), (182,0x1e60d8064030415e0a90460120030010), (183,0x1e60cd064030415e08003f81840a204801d808003e010), (195,0x3cc1900c103f817809003b010007c03a00e), (196,0x2fc17c0b004701e60e0064030412207f02f012007c03b017808003a01a), (207,0x5f02c013a08e03cc1c00c806082780fc07d02f012007c03b0100074034010), (221,0x3c419a0c105682a812202c), (261,0x2fc17c09d04701e60c806082440fe07d02f012007c03b017808003a01a), (273,0x4001fe0f3078830415e07e), (283,0x2380f307083201820af03e812007802000e806802000c), (311,0x47c1fe0f307083201820af03e812007802000f8074034010), (316,0x2000f106082ec12203b), (366,0x11f07983841900c105702780fc07d038812007802000e806802000c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2378238808de094e02378291808de097e02378260808de0a3e02378271808de0902023782c9808de0f46023782f4808de0bd60237824c808de0ee202378163808de0eee02378173808de101a05b2811ac1ca4046b05ef011ac14e4046b036b011ac0eec046b03f3011ac088c046b0207011ac1094046b05e9011ac1ce4046b02cd011ac19ec046b086d02ec403160bde00c582b2803160ae600c5807480316007600c582ed8031604de00c580628023201d305ef0074c14e401d305cb0074c0dac01d307670074c1d9401d305bb0074c179401d304710074c129c01d3019f0074c147c01d307a30074c102401d305b303b84003e000e000f82e58003e0136000f81b58003e0096000f80378003e0d22000f82b98003e0b4e000f81348003e001e00e9804b803a6026e00e98150803a6011a00e98433803a6041600e982ed803a6007600e9807f803a601d202358064808d60b76023582f4808d6052e023582ec808d60a9a023581e5808d605720235839c808d60b660235842881dc20417056b0105c01bc041706910105c0eec0417072d0105c1994041700590105c04c4041705cf0105c1e64041707310105c0fa40417072902154003e04d2000f80038003e0b96000f804d8003e06d6000f80258003e0aca000f80378003e0d22000f82b98003e001e020b80468082e018a020b82ed8082e0076020b82f28082e08e2020b80cf8082e0796020b81e18082e0bd2020b82ec8082e01fe020b80648082e054e086680cfc172c033f057100cfc0c4c033f056300cfc01dc033f007b00cfc073c033f065300cfc178c033f02e702e7403160ad600c582e58031606d600c582d2803160eb600c583a9803160eae00c583ae80316077600c5839680316046e00c5802c803160ac600c582e780316062600c5818c8031608f600c5823b8031605ae00c5816d803160bd200c582f1803160f1600c5801180316043200c582ec8031609be00c5839c80316070a03988007c172c001f01390007c0a14001f02a30007c082c001f000f02ed4026e0096009b82b28026e000e009b82e58026e00de009b83488026e0ae6009b82f38026e0396009b811a8026e0bde009b80cf8026e011a009b82b58026e056e009b80628026e026e009b80ac8026e0402009b804d80c260bb60309801d80c260b76030982f280c2605ba030982f480c260596030980fc80c2603f60309806380c260b1e030982c880c260bc60309817580c2600b2030982e780c260e52030981b280c2605ce0309819380c260b06030981e180c260792030982af80c260bb2030982eb80c260cc20309833e80c26016200be8175c1da405d707650175c177405d703ef0175c1c7c07a902dd82f780b760ece02dd83b280b760a6e02dd813c80b7609c602dd82d880b760a4202dd82df80b7607de02dd83b880b760bba02dd82d980b760cca02dd816780b760cf602dd80a980b7601ca0134804dc15ac013705cb004dc1d3c01370753004dc1d640137075d004dc0eec0137072d004dc0164013705cf004dc1ca401370365004dc065c0137058f004dc0c4c01370311004dc0b9c013706d3004dc0b5c013705e3004dc1e2c0137013b004dc06540137018b004dc1be4013705e9004dc17940137009b023040ade0bde02b782b280ade0b9602b782b880ade0eca02b783b180ade0eb202b783ab80ade004e02b7803c80ade0ac602b782b480ade0ca602b780c380ade0b9e02b7824380ade0e5202b781b280ade0f1e02b782d180ade0a6602b7828780ade0b3202b7826680ade079602b7811180ade062602b782ed80ade08e602b7801d81792033f009700cfc04e4033f020300cfc0a14033d023582f3808d60396023582d2808d6000e023582e5808d600de02358348808d60ae2023582b9808d60eca023583b1808d60b4e02358134808d6056e0235840c808d606aa023580fd808d60b220235802a808d6011a023582b5808d6030e0235803c808d6050602358150808d604f60235813e808d6052e02358364808d6046a02dd82f580b760bd202dd839580b760a92050c80c3c15a4030f065300c3c173c030f072900c3c0d9406550055804b80156050a00408025c01bc009707670025c1d94009701870025c17bc009700550025c161c0097013f0025c0514009701470025c16cc009705ab0025c1774009705db0025c1dc40097071f0025c012c05bb05bb016ec16f405bb0203016ec13b405bb0521016ec14dc05bb052d016ec14e405bb05e9016ec17b405bb05e7016ec072c05bb018f00cb40156030e005582f780156000e005582e58015600de00558348801560ae2005582b9801560ed2005583b3801560ec6005583a8801560e9a005583ab8015601160055804b8015600aa02dd82f680b760a5a02dd839e80b7601e202dd828980b760bc602dd82c980b7600f202dd803b80b76093a02dd82b480b760ca602dd801180b7606d602dd82e780b760bb202dd839480b76078602dd821680b760e3a02dd83d180b760e1e02dd83c180b760e8e05b8802ac01bc00ab0573002ac022c00ab0285002ac080c00ab0139002ac038400ab015b002ac025c00ab0187002ac17bc00ab0007002ac172c00ab0691002ac15c400ab0767002ac1d9400ab019f002ac165c00ab036b002ac14e400ab0055016ec09bc05bb05db016ec0b7405d705630175c0bac061305e30184c11dc061302290184c129c061304c10184c147c061305930184c0fac061307a30184c01e4061307830184c19ac061305b90184c04d40613043f0184c15f4061300c90184c1764061307390184c0f0c0731022982ed808a60b3e022982f7808a60ece022983b2808a60eb6022983ac808a60b7a022982f2808a604520309827780c260a42030983d180c2607de030983b880c260bba030982d980c26059a0309808180c260cf601528175c169405d702850175c025c05d705710175c073c05d702190175c008c05d700790175c176405d706770175c194c05d707390175c0f0c05d702770175c173c05d702cd0175c1ca40845) (ReplayFast.packedGroup 3 0x27004dc158c0137000f004dc010c013705e9004dc179c013702c1004dc17b40137073d004dc1d9c01370763004dc04e401370203004dc0914013700c7004dc178c013700f1004dc05bc013700dd004dc14fc013707b1004dc07e4013705eb004dc121c01370593004dc06d40137016d004dc1444013705d7004dc166c01370211004dc042c0471000f80258003e0aca000f80038003e0b96000f80378003e0d22000f82b88003e0ae6000f83b38003e0eca000f83a88003e0e9a000f82d28003e0136000f82cb8003e06d6000f8007803160bde00c5829c80316018a0235804b808d602b202358046808d60ad602358175808d600b2023582e7808d6046a023782ed808de0076023782dd808de0bca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a1004dc026c018b008d0062c15ac018b00010062c1cb4018b01870062c017c018b00790062c164c018b01c50062c0704018b01c90062c1444018b069d0062c178c018b04d70062c0684018b05d90062c007c0f11004983ad801260eae0049832a8012601e200498024803160b3604da804dc001c013705cb004dc0eec01370691004dc01bc0137) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27004dc192c0137000f004dc17b401370571004dc1cf401370043004dc01240137053f004dc121c013705e7004dc15cc013705d5004dc173401370767004dc1d8c0137) (ReplayFast.packedGroup 0 0x4dc012c01370691004dc01bc01370007004dc172c0137))))))
def a8 : List (Nat × Nat) := [(7,0x3cc1900c103e817809003e01d808003e01d), (36,0x10007983c01c00c805e02700f8048), (37,0x1e60c8060817809003b010007c03a00e), (42,0x8f81fc0fa06101d808003a01a), (77,0x2380f307003201820af03f817809003e01d808003e01d), (116,0x4701e60e1064030411c07e03e813809003c0100074034010), (195,0xf306c0320182096048812003a015), (207,0x4701e60d006403041600a004701f409003c0100074034010), (261,0x2740f3064030415e0a004881e809003e01d807c03a017), (276,0x28010007983381900c105701f80fa07102400f8078020), (366,0xe705002740f3078833c1900c104881f80fa06102400f807803b017808003400f), (373,0x3fc1e60c80608258090036)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18982188118202df076700b7c1d9402df053700b7c138c0a45016b82f3805ae0396016b801e805ae0506016b80ac805ae026e016b804b805ae00fe016b82e5805ae0b4a016b8003805ae0b2a016b80f1805ae03c2016b82f2805ae001e016b82ed805ae0b76016b82f7805ae00de016b8348805ae0ae6016b83b3805ae0eca016b8048805ae0aca016b816e805ae0bd2016b8165805ae010a016b82f1805ae08da016b806e805ae0a3e016b8299805ae0bd6016b8364805ae0eee016b813b805ae0436016b82ec805ae0786016b8178805ae05ce016b818a805ae0b9e016b82af805ae0ca6006c806ec1e8c01bb03ef006ec1dc401bb05dd006ec16cc01bb067b006ec040c02a5008582f380216059600858141802160402008582d2802160eca008583b180216032a0085810c8021603ea0085813b802160b2200858364802160bd600858395802160a66050c801ec172c007b0007001ec1654007b05e7001ec078c007b01e1001ec1794007b000f001ec176c007b05ef001ec0774007b01db001ec01bc007b0691001ec15c4007b0573001ec1754007b05cd001ec1684007b0027001ec01e4007b0569001ec19ac007b0673001ec196c007b0659001ec194c007b069d001ec173c007b01a1001ec068c007b0085001ec00f401bb009b006ec024401bb079f006ec00dc0f11009b82e78026e06ca009b83948026e0baa009b82e68026e0ea6009b83ae8026e0ad6009b81758026e065a009b802e8026e05b6009b816b8026e0f12009b82b081e2a007b0571001ec1a44007b0079001ec1964007b066b001ec158c007b05cb001ec056c007b0139001ec00f40137058d004dc04d40137064d004dc03240049008581b2802160e52008583b4802160ece008583b1802160eae008583ae8021610a6008583cc802160e62008581f5802160ffa0085838e80216085600858243802160786008581e480216064a0085816d80dba009705630025c01bc009706910025c15cc009701350025c1e7c009700c90012400f60ae2003d803c800f60ca6003d82e7800f606ca003d8394800f60ad2003d83b4800f60ec6003d82f1800f60046003d82ec800f60e72003d81e1800f60e3a003d8062800f60e1a003d829b800f607fe003d82eb800f60bd2003d8181810aa001f05ef0007c0fcc001f04ed00d44001e0ae6000783b48001e0ece000783b28001e0eb6000783a78001e0ea6000783ae8001e000e000f82e58003e0096000f82b28003e001e003d82c3800f6027e003d80a2800f60292003d801e80216010a009b82d98026e0b56009b82ee8026e0bde009b82ed8026e10a6009b83b88026e0e3e009b81eb8026e05d6009b81dd8026e0b76009b82de8026e0dde009b81918026e09da009b81b28026e0a36009b81d28026e0856009b82268026e0afa009b839c8026e0626009b837b80e2a001f004b0007c001c001f05cb0007c01bc001f06910007c15cc001f07670007c1d94001f07630007c003c013705ed004dc1cf40137009b006ec165c01bb036b006ec151401bb0655006ec03c401bb0513006ec164c01bb00c5006ec025c01bb0137006ec056401bb008d006ec15ac01bb00dd00b5c17bc02d702eb00b5c199402d7005900b5c173c02d7072900b5c05a402d705db00b5c00ec02d705bb00b5c179402d7047100b5c129c02d7052300b5c12fc02d7051f00b5c138c02d7048100b5c0fac02d707a300b5c17a402d705eb00b5c04d402d7077100b5c1a0402d700e500b5c16cc02d702d100a9405a607e6082a806ec178c01bb05cb006ec0dac01bb0565006ec1d3401bb0757006ec037402d305db00b4c00ec02d305e500b4c11c402d3010b00b4c0f2c02d3027900b4c0c4c02d3031100b4c16c402d306d300b4c16fc02d3074700b4c16e40f05010b82f28042e0bb6010b82d38042e0b36010b82e58042e0eb6010b83a88042e0ea6010b83ac8042e0eae010b83ae8042e0bd2010b826d8042e044e010b81e18042e09e2010b81898042e0622010b83698042e05ca010b84038042e0f16010b83748117a01bb0001006ec15ac01bb036b006ec01bc01bb0691006ec175401bb05cd006ec168401bb03bb006ec1cb401bb020b006ec199401bb0059006ec017c01bb0271006ec173c01bb0207006ec1e8c01bb03e9006ec1e0c01bb0135006ec16dc01bb05b9006ec193c01bb0169006ec05ac01bb069d006ec06840f1100c582f1803160ae200c583b4803160ec600c583a6803160eae00c5803c8031600ee00c582b4803160ca600c58011803160b9e00c582ec803160e5200c581e180316085a00c5838e803160f4600c58387803160f0600c583a3816e20137000f004dc17b40137073d004dc15c401370043004dc01240137009b0062c14b40bdd009b80078026e0bda009b82b88026e0e7a009b80218026e0092009b829f8026e0bd6009b82f48026e0bce009b80258026e0aca009b80038026e0b96009b80378026e0ae6009b83b48026e0eca009b83ad8026e0ea2009b83a78026e0eb2009b82d38026e0582009b82578026e013600c5804b80316040200c5815080316011a00c58063803160ad600c582f180316018a00dd82ed80376007600dd8113803760bca00dd827880376052a00dd82368037604a200dd822d803760bba00dd809d803760e3e00dd837980f4a018b056b0062c0b04018b05a70062c172c018b03bb0062c1cb4018b00590062c0944018b05cf0062c1de4018b02e70062c11b40bc9009b83a88026e0e9e009b82b98026e0b4e009b82578026e001e009b82f68026e0ae2009b839e8026e0086009b80248026e0a7e009b82438026e0bd2009b82f38026e0096009b82b28026e000e009b82e58026e00de009b83488026e0eb6009b83ac8026e004e009b82b18026e013600c582ed80316007600c58113803160bca00c5827880316018a00dd8046803760ad600dd80c38037600f200dd80e4803760bc600dd82368037608b600dd809d803760dd200dd818b80376083603148062c080c018b02850062c0a8c0311) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb82f28002e02de000b82f48002e001e000b82ed8002e0b76000b80ee8002e03b6000b80378002e0d22000b82b98002e0baa000b82e68002e0ece000b83b28002e0396000b81658002e007a000b80178002e0336000b80828002e0ace000b80428002e00fa000b804b8002e02b2000b81008002e0486000b80288002e009e000b80488002e01ba000b80fa8002e0abe000b831a8002e00c6000b80098002e0c86000b828f8002e0352000b83c48002e0a66000b82ce8002e0022000b82f58002e0fb2000b81088002a010b01050042c15c4010b05d50042c1734010b07690042c1d8c010b05a10042c01e4010b00770042c19bc010b05690042c19cc010b065b0042c1964010b06530042c004c010b00190042c1a74010b05cf0042c1764010b01a10042c1ca4010b07390042c1e24010b071d0042c1c34010b05d70042c02cc010b00050042c0d44010b00c3005f400f60bce003d8003800f60b2a003d80f1800f60bde003d80f0800f60bca003d80b7800f60bd2003d8165800f60396003d8007800f60bb6003d82dd800f600de003d8348800f60ae2003d82b9800f60ece003d83b2800f60e9e003d83a9800f60eb2003d83ae800f60b96003d801e8021602b2008580b5802160ad6008580438021605d600858416802160b9e008583948021606ca008580428062601ba018982f1806260a3e01898236806260a660189824380626065601898193806260daa0189816b806260f160189809d8062605f6) (ReplayFast.packedGroup 0 0xb80038002e0b2a000b82f38002e03c6000b82f78002e03c2))))
def a9 : List (Nat × Nat) := [(3,0xf306403040bc04801d808003e01d), (5,0x3cc1c00c806081f409003e01d808003e01d), (7,0x79837819e0c806082bc0fc048), (37,0x4e82180ba02600f8076032017808003e01d00b004001a004), (77,0x8103fc1e60c8060825012204800f806002e004), (98,0x4702000f306603201820bc05002440b804801e008003a01a), (110,0x39c14007f83cc1900c105f82000e204801f00f005e020), (133,0x1e60f007683401980c806082b814008e03f8138090010), (180,0x8003fc1c20c105e02e015e091), (183,0x3fc1e60f106f033c18207e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11900a9400ae0b4a002b8141800ae026e002b813e800ae04f6002b8336800ae0436002b8098800ae0bb2002b8429800ae0f32002b8398800ae076208508012c000c004b01370012c1a44004b006f0012c09a4004b08670012c15f4004b05a50012c001c004b01ed0012c1794004b000b0012c165c004b05950012c15c4004b07510012c1d4c004b074d0012c1d74004b05cb0012c0dac004b04710012c12fc004b04c10012c1644004b05930012c1264004b00250015c176c005700c90015c1764005707390015c0f0c005702f10015c0e74005703130015c1c3c005702fd0015c0bec0f15002580038009603da002582f2800960016002582e58009608e2002581b58009600060025809b8009600fe002581dd8009606020025810580096062200258173800960abe002584118173a0007000b0001c01bc000706910001c1d9c000707630001c000c004b05ed0012c06ac004b073d0012c1514004b05cb0012c03c4004b05130012c0dac004b059300624000e000e000380f68000e0bca000382dd8000e03ce000380f58000e0b4e000380058000e0b2e000382ca8000e00de000383488000e0ae6000382ea8000e0b9a000383ad8000e0e9e000382d08000e0eb2000383a68000e04d2000380128000e0ace000380158000e0bb6000380178000e0006003d82d4800f60a96003d82a6800f60bd6003d82f4800f60d92003d83bb800f600a2003d8113800f60b26003d80e7800f6039a003d8278800f60bc6003d834e800f608d2003d8104800f6034a003d83c0800f60b22003d8241800f6010a003d82b6800f60122003d82b5800f6007a006182ae8018600c200bf8128802fe0f6600bf815780a6a007b074f001ec1d64007b013b001ec116c007b0463001ec1bfc0615000380378000e000e000382ca8000e0016000380f58000e03ce000380f68000e0bca000380128000e0056000382ed8000e005e000382cb8000e0d22000382b98000e0baa000382e68000e0b420003801e8000e0b26000380e78000e039a000382f18000e0d3a000382348000e0342000382628000e0982000382c88000e06d2000382e78000e0ca6000383e28000e002e000380098000e0f1200038001802fe00ae00bf8411802fe012a0090801ec1654007b0025001ec165c007b0691001ec15c4007b05cd001ec1684007b0079001ec01dc007b066f001ec194c007b001b001ec173c007b05e3001ec0da4007b0469001ec12fc007b0481001ec17ac007b02b30028400ae00de002b8003800ae0b2a002b8005800ae03d6002b80f3800ae03da002b82f2800ae004a002b82dd800ae0b2e002b8348800ae0baa002b82e6800ae0e9e002b82d0800ae0e9a002b804e800ae0bd2002b815a800ae007a002b82a5800ae0bd6002b83bb800ae00a2002b82c9800ae039e002b80e6800ae0bc6002b834e800ae08d2002b8104800ae0342002b83c0800ae0b22002b8241800ae0e52002b805f800ae005a002b80158030e0f1200c3800b8011a017f0007005fc07b4017f05bb005fc17ac017f0777005fc1b24017f009d005fc17a4017f02b5005fc01bc017f0573005fc02fc018701390061c0994018700910061c09740187056b0061c09440e5900bf8003802fe03da00bf82dd802fe0bd600bf83bb802fe0d9200bf804e802fe0bd200bf815a802fe04d200bf82d2802fe001600bf8037802fe0d2200bf82b9802fe0baa00bf82d0802fe10ce00bf805f8030e012200c382b58030e0e5a00c383328030e04a200c380988030e0f6600c383cc8030e0e6200c381f48030e051e00c383e78030e04fe00c3810d81762017f06c9005fc0ad4017f05a5005fc098c017f0285005fc0974017f025b005fc09fc017f024d005fc0834017f06c50359401460d9200518134801460b4a00518348801460ae20051803c8014600a200bf813e802fe0cb600bf8329802fe052600bf8147802fe0d3a00bf812e802fe037a00bf82c8806e2007b0007001ec07b4007b009d001ec17a4007b02b5001ec01bc007b0595001ec002c007b01eb001ec079c007b05e5001ec0094007b0269001ec165c007b0691001ec15cc007b05d5001ec1734007b05a1001ec00f4017f0593005fc073c017f01cd005fc178c017f069d005fc11a4017f01a1005fc1314017f04c1005fc1644017f0369005fc173c017f0653005fc1f14017f0017005fc004c017f0789005fc000c017f002d005fc015c017f0823005fc02540121003d82d2800f60d22003d82b8800f600f2003d803b800f60cd6003d833b800f60ca6003d800c800f604fa003d82e7800f60bb2003d8144800f60e52003d81b4800f60e72003d81d8800f60262003d83cc8108a004b02690012c1694004b06910012c1d3c004b074d0012c172c004b036b0012c11c4004b003d0012c176c004b0025005fc16a4017f054b005fc1534017f05eb005fc17a4017f06c9005fc089c017f0051005fc164c017f01cf005fc1e04017f05e3005fc1644017f0483005fc02cc017f05d9005fc0324017f021b005fc219c017f0289013f402ce0ea600b383ae802ce078600b38178802ce062600b38187802ce05fa00b3817d802ce05b6078a8042c04e4010b02630042c219c010b025d0042c096c010b00cf0042c0934010b020d0359401460d9200518134801460b4a005182d3801460d22005182b88014600f20051813e801460cd6005181588014605120051814d80146026200518128801460b5608528012c09a4004b05a50012c165c004b06910012c15c4004b05cd0012c1d44004b05a10012c1d34004b04c10012c12fc004b05930012c1264004b00790012c01dc004b058d0012c19dc004b065b0012c1964004b06530012c158c004b069d0012c173c004b01a30012c1204004b05eb0012c0acc004b027d0012c0a24004b08670012c1934004b00c90012400f60b96003d81dd800f60602019e8005c001c001705950005c15c4001705e70005c078c001701e10005c17bc001705e50005c05bc0017000b001ec17b4007b073d001ec14b40091) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b001ec00f400a3058f0028c11bc00a3004f0028c04140bd1003d82cb800f60ae2003d82b9800f60ed2003d83b2800f60e9e003d83a6800f6098a003d8260800f60b22003d81b4800f60b9e003d8241800f6105a003d8395800f60b56003d82ee800f60ee2003d81ea800f6081a05b28015c09a4005701590015c04dc005705e50015c16ec005705970015c1a44005707650015c1d8c0057074f0015c1d640057074d0015c1d5c0057009d0015c17a4005702b50015c00ac007b0593001ec073c007b05e3001ec11a4007b04c5001ec1304007b0591001ec0da4007b0483001ec168c007b072b001ec143c007b0599001ec1334007b07e7001ec214c007b0771001ec04c4007b05b3001ec199c007b) (ReplayFast.packedGroup 2 0xc305a50030c0acc00c306c9013e401460ae2005182b9801460ed2005183b28014606d2005182e780146105a005182d5801460bba005183b8801460e3e005181ea80146081a05b2801ec00bc007b0567001ec15c4007b0751001ec1d34007b05e3001ec1264007b))))
def a10 : List (Nat × Nat) := [(1,0x4701e60c806081fc09003e01d808003e01d), (5,0x1e60e0064030409003e01d808003e01d), (18,0x100079832018207f03e812007c03b010007c03a010), (21,0x23a10007983841bc0c806082bc0fe07d027012007c03b0100074034011), (30,0x39c11008003f01e60e106f033c1980c806082580b804801f00f005e02000f8074034011), (40,0xe703cc1c20c8060828412c05c02400f807802000f807403400e), (48,0x5f00fe07d03d01e40b803c), (89,0x1e60d006783341820ad0500264122010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7630009c1d4c0027074d0009c0da4002704050009c1034002704010009c173c002705b30009c194c0027082d0009c01640027067f0009c1dc40027031b0009c0244002705bb0009c1c740027011d0009c0264002705770009c09cc0cf1000582ca800160eca000583b3800160bde0005829c800160a3e000583d1800160f06000582dc800160b6e000581f7800160bba000581f9800160bb6000580178001600a200058217800160a46000582ce800160b2e000582b880016000a001382dd8004e0bca001383b88004e02de001382348004e0b66001382f48004e09820013808c8004e0812001382018004e059a0013833d8004e0b26001382208004e087e001380a98004e00ee001380b08004e0032001380778004e0bb2001382be80e62000b05db0002c00bc000b05670002c1774000b05970002c1654000b05710002c15cc000b05d50002c1734000b074f0002c1d4c000b05a10002c07a4000b01e50002c01f4000b04c10002c164c000b04410002c10fc000b082d0002c01e4000b00770002c173c000b05690002c196c000b06590002c004c000b00190002c1ca4000b069d0002c1764000b07fb0002c0684000b05d70002c1e24000b0005004dc15740137005d004dc0b8c013703210196401f60b3a007d83ad801f60eb2007d8227801f608ea04ee8028c15c400a305730028c1d3400a307570028c178c00a307470028c073c00a3001b0028c1b7c00a306d90028c20b400a300770028c173c00a300970028c1ca400a303690028c0cb400a3056b0048400960006002582f780096000e002582ca800960eca002583b38009600160025829c800960a3e002581f7800960bba00258332800960f46002583c1800960b72002581f9800960bb6002581f5800960b2e00258037800960d22002583a6800960eae002582e58009606d60025801280146026e0051809a801460afa00518064801460bb20051839c80146078600518025801460e8e0051823b8014605e20051826080146087e03988025c1b84009706dd01ce400960016002582e58009606d600258003800960b2a002583b2800960ece00258001800960bde0025829c800960a3e002583d1800960f06002582dc800960b6e002582cb8009600de00258348800960ae2002583a9800960eba002580128012e0b1a004b82178012e08ee004b82608012e0b26004b803c8012e00ee004b82b48012e0cb6004b832c8012e0ca6004b8025801460bca005180748014605fa0051817d81e2a009705cb0025c000c009705ef0025c001c009705950025c1d94009707670025c002c009705390025c147c009703ef0025c1774009706650025c0fcc009705db0025c0fac0097006f0025c15cc009705cd0025c16840097003b0025c07a4009701e50025c1a74009701a10025c068c0097009b0025c0244009701390025400960ae2002582f180096039e0025803b80096018a00258011800960e7205d88001c002c000700070001c16540007006f0001c1a44000707670001c1d8c000701ed0001c000c004b007d0012c037c004b01370012c0564004b02430012c009400a305ed0028c1cf400a305450028c195400a300f10028c144c00a3059b0028c178c00a3002b0028c176c00a30051005fc006c017f002f005fc0214017f05e9005fc134c017f05d9005fc03ec017f00c9006c402160ace00858082802160332004e8028c176c00a305e30028c166c00a305450028c179400a306910028c172c00a3036b0028c11c400a300510042c09e4010b04d30042c1764010b00c90042c008c010b01350042c19a401ad005182e5801460bb6005182f2801460b4e005183ad801460ea2005183a7801460eb2005182f4801460216005181138014605fa0051817d8014609e20051809d80146100e04628015c178c0057059b0015c16ec0057075b0015c1d5c0057009d0015c17a4005704db0015c0ec40057002b0028c066400a300510042c00f4010b05eb0042c0aec010b07770042c01fc010b05b30042c21440ee1007f808c8054a00a307650028c1d8c00a3074f0028c1d3400a305910028c12ec00a30051003fc120c00ff05a3003fc1cac00ff050f003fc108c00ff0599003fc046400ff02c303d6401460e5200518240801460846005182f5801460232005183438014605860152801ec1d94007b0763001ec168c007b072b0286400ae0762002b82f2800ae0eb6002b83a8800ae0ea6002b83ae800ae0b96002b81b5800ae08e2002b8180800ae0626002b8188800ae0da6002b8172800ae100e002b83c5800ae0dd204608012c000c004b02830012c0984004b00070012c07b4004b05e50012c16ec004b01e70012c07ac004b000b0012c1654004b06910012c1754004b05cd0012c1684004b05a50012c09a4004b00250015c16a40057054b0015c1534005705eb0015c17a4005706c90015c1ddc005700610015c09fc005705930015c073c005701cd0015c085c005702150015c178c0057069d0015c11a4005702090015c1e04005706b30015c16440057024d03d94009600060025804b80096000e002580f6800960bca002582dd800960016002582cb800960b2a00258037800960ae6002583b4800960eca002583a7800960e9a00258012800ae0056003d82ed800f6005e003d8048800f60ad6003d801e801460b26005180e7801460bc60051823480146098a00518260801460b22005181b4801460b9e005182418014600b200518395801460b56005182ee801460ee2005181ea80146081a05b2801ec01bc007b0573001ec000c007b0097001ec0094007b0007001ec1654007b000b001ec07b4007b002b001ec176c007b002f001ec0244007b056b001ec09a4007b05a5001ec0a0c007b0159001ec04dc007b007d001ec1794007b05bb001ec165c007b0691001ec15c4007b003d0028c11a400a30051003fc12fc00ff0061003fc17ac00ff072b003fc120400ff0053003fc173c00ff082d003fc16ac00ff0853003fc1dc400ff0131003fc16cc00ff0667003fc0ae402a5) (ReplayFast.packedGroup 3 0x583c1800160b72000581f9800160bb600058291800160b3a000581f58001600de00058348800160ae60005801280016005e000580288001600260005800280066012e0019807a80066026e0019804880066026a0019802c800660afa00198064800660b9e001982ec800660e520019839c8006600a600198076800660162001982eb800660782001983868006607360019822180e72002700070009c1654002707650009c1d9c002700030009c17bc0027000b0009c14e40027051f0009c1e8c002707830009c16e4002705b70009c1a440027006f0009c0fbc002705dd0009c0094002703f30009c176c0027002f0009c01440027042f0009c1994002703eb0009c15c4002705730009c1da40027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5dd0002c16e4000b00050009c17b40027073d0009c144c002700f10009c164c002707470009c1b84002706df0009c1c74002707290009c101c002705cf0009c16cc0027082d0009c1dc40027003f02dd400160006000582f780016000e000582ca800160eca000583b38001600160005829c800160a3e000581f7800160bba00058332800160f46) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5710001c15cc000707690001c1d9c000707650001c1d8c0007074d0001c1d5c0007000b0001c000c000b05ef0002c14e4000b051f0002c1e8c000b03ef0002c1e0c000b) (ReplayFast.packedGroup 0 0x700070001c16540007006f0001c1a440007))))))
def a11 : List (Nat × Nat) := [(1,0xf3064030409003e01d808003e01d), (21,0x5c028010007983b41c20de06e83301900c105e02bc0fe04e02400f8078020), (30,0x10007c83cc1b00c1), (37,0x3141780b005682a810a02c), (62,0x3cc1de0e1068833415c04f), (63,0x14004001c408203e01e00e0040011), (66,0x8801c409a02f010004401c00c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x558271801560bb6005581fe801560bd2005583fa801560206005580778015601da0055811e801560afa0055806480156019a005582bc801560c92005582cd801560bb2005581e980156008e00558388801560e26005582b180e5a005b006f0016c000c005b05e10016c04fc005b00070016c005c005b05ef0016c007c005b00a10016c056c005b08370016c15ac005b02490016c0564005b06910016c1754005b05cd0016c1da4005b07670016c1d94005b05a10016c1594005b003b0016c00d4005b00390016c00c4005b05db0016c172c005b002d002ac16ac00ab05ad002ac0fd400ab005f002ac016400ab0047002ac173c00ab0563002ac1c8c00ab0367002ac0f6400ab0371002ac175c00ab0055003ac146c00eb04b30290401560b96005582ce8015609ca005581d0801560bd20055818980156022a005582c78015608ee0055811e80156043205e28016c00c4005b05cb0016c00ec005b05db0016c00e4005b00350016c1594005b006f0016c000c005b05e10016c04fc005b00070016c005c005b05ef0016c007c005b00a10016c056c005b08370016c0924005b01670016c0564005b05b50016c1a44005b05d50016c1734005b07670016c1d94005b05a10016c1e0c005b08530016c1dc4005b05b70016c16f4005b04a70016c05fc005b01830016c13b4005b04710016c148c005b051b0016c14d4005b03f70016c17a4005b05dd0016c1994005b005f0016c0164005b01310016c04d4005b00470016c173c005b026b0016c15f4005b05630016c18ec005b03670016c1e24005b03130016c034c005b05830016c0344005b021b011e4007e0eca001f83b18007e0b0a001f83438007e0d0a001f82f58007e0b9e001f82988007e0902050c800bc001c002f05a5000bc000c002f05e1000bc04fc002f05b5000bc01bc002f0691000bc15c4002f0573000bc1754002f05cd000bc1684002f05a7000bc0ae4002f0269000bc0064002f05bb000bc1794002f0771000bc16ac002f083b000bc19ec002f0159000bc055c002f015b000bc059c002f02a9000bc002c002f0867000bc164c002f01c3000bc073c002f01cd000bc178c002f0469000bc0144002f0595000bc07ac002f069d000bc0684002f0053000bc007c002f0055000bc0244002f009b000bc01d4002f00b5000bc005c005b006d02e74005e0bca001782f18005e08d20017800b800b60156002d80168172a016b0635005ac19040f1100ab82f2802ae0bc600ab8234802ae002e00ab81b3802ae006e00ab8123802ae013a05da804dc1594013705b5004dc16ec01370771004dc16fc013705b1004dc1794013705a5004dc15c4013705d5004dc17340137074f004dc168401370759004dc01ec01370047004dc194c0137055d004dc00b401370037004dc173c0137013b004dc172c013705db004dc02ac013703670123401560b4a005582ea801560b9a005582d08015600ba0055802c80156008e0055800b8173a003f057d000fc16fc003f05b1000fc1da4003f0767000fc1d44003f0753000fc1584003f00cb000fc0334003f0337000fc1764003f05db000fc1e1c003f07a901f34005e0bc6001782ea8005e0b9a001783a68005e0eae001782b18005e0c9a001783c48005e0ab60017800b8007e003e0055831d801560e86005582e5801560bb2005582228015606ce0055826a8091a00a705970029c131400a704c10029c164400a7032f0029c173c00a706530029c016400d5005182d3801460ae60051804680146000a0298800cc169c00330003000cc17840033013f000cc16d40033006f000cc07b4003300190028c16f400a307710028c20ec00a3015b0028c0aa400a308370028c00140531001980f6800660b4e00198001800660bc20019809f8006600de00198348800660ae6001983f98006610a60019800c801460116005180c180146052e0051815480146054e00518050801460cce0130800cc056c00330139000cc02840033066700984002e04d2000b82f08002e0572000b82d28002e0d22000b82b88002e00f2000b83378002e0cee000b80508002e0516027c8003c1694000f00030003c1784000f013f0003c16d4000f006f0003c1a44000f05710003c1754000f05cd0003c1684000f05e70003c0b3c000f01cb0003c001c001705ef0005c002c003300190028c16ec00a305e50028c004c00a307710028c16ac00a305bf0028c0fd400a3083b0028c16c400a301590028c056c00a301610028c0a2c00a300790028c01dc00a306770028c196c00a306590028c09f400a308350028c09dc00a3026b0028c04bc00a300250028c165400a301dd0028c06a400a3069d0028c167400a304f30028c13b400a302090028c17a400a305db0028c085c00a301030028c1acc00a300b503db400960ae6002580fd80096011600258046800961066002583258009600020025834e8009603420788800cc01bc00330003000cc17840033013f000cc179c003302cf000cc072c0033000b000cc16d400330691000cc15c400330573000cc0784003307d7000cc07ec003300190012c01e4004b00970012c0564004b008b0012c20ec004b017f0012c16f40ee100198001800660bc20019809f8006600de00198348800660ae6001982ea800660b9a001982d0800660cde0019833b800660cb60019832c800660142001980ad800660516001980458006610660019841a80066006a0019801c800660d3a001980d081e22002705ef0009c1d9c002707650009c16ec002705e50009c1dc4002703f50009c148400270467028f4002e0d22000b82b88002e0402000b81028002e00f2000b833780282000f02cf0003c04fc000f006f0003c15cc000f01e30003c207c000f00550003c0d54000f008b0003c0234000f00050003c1dc4000f05bb0003c05fc0b79000582d580016024a05ac8001c001c000705950001c000c000b05870002c04fc000b01450002c0524000b01470002c06a4000b05b30002c16ac000b05ef0002c176c000b07710002c13b40b79) (ReplayFast.packedGroup 4 0xb60006002d82f0800b6000e002d800b800b60bde002d800f800b6027e002d8037800b60ae6002d83b4800b60ece002d83b2800b60eb6002d83ac800b60142002d80ad800b604ce002d841b800b60ad6002d8016801560116005582ca8015603d2005580f28015600aa005f82d58017e0b5a005f81fa8017e0fe6005f80028017e00b2005f828f8017e0352005f82e78017e0a6a005f82988017e0b3a005f83918017e0bd2005f82778017e0bd6005f81ec8017e0d92005f81b88017e04be005f81088175a00ab0595002ac178400ab05ef002ac007c00ab00a1002ac0a2c00ab0249002ac059c00ab0161002ac056400ab05b5002ac1a4400ab05cd002ac168400ab0783002ac214c00ab0771002ac16dc00ab05bd002ac05e400ab0181002ac015400bf0535002fc14c400bf05e9002fc17ac00bf06c9002fc017c00f7063b003dc01d400f701cf003dc073400f7069d003dc069c00f70699003dc1ae400f706b70120401d60b4a007582b8801d600f20075813b801d60cb60075810c801d6042e0075834e801d6034e0698802fc1a4400bf0571002fc01dc00bf007b002fc073c00bf01cd002fc19ac00bf0659002fc1a7400bf0131002fc069c00bf0275002fc1a6400bf06b70120401560b6a005583b8801560b7a00558429801560ad6005582f7801560bc200558348801560baa005582e6801560ed2005583b3801560eca005582d0801560a3e0055829180156075a))
def a12 : List (Nat × Nat) := [(1,0x79832018204801d808003e01d), (2,0x6dc0ee017), (3,0xf307003200fa04801d808003e01d), (5,0x11c079832018007f03e817009003e01d808003a01a), (9,0x7002000f306401f809c048), (11,0xf306401fc0fa04801d808003e01d), (12,0x3cc19008003f81e809e04801d808003e01d), (15,0x3fc1e60e10640120082039), (18,0x2c011e07002000e406102f01700b405401f008804001f00d004801a004), (22,0x1e60c804001f409e04801d808003e01d), (40,0x6dc2fc11e04001fc0f405e01f008003e01a), (41,0x23010007983841bc0dc068032009003801b808003e01d), (58,0x2f811c04001f40e807203881700b4056024011407802000e8068024004), (90,0x4080440120078034014009)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2581d6800960bb6002581fe80096007600258081800960fea002580458009601da002583c2800960af2002582cd8009607a6002583888145200330573000cc1754003305cd000cc1684003305e7000cc07840033008b000cc00d400330039000cc05fc00330789000cc1f5c003301f7000cc0684003301c5000cc070400330833034e400560006001582f080056027e00158003800560bda00158016800560552001581338005602c2001580ae8005602b6001580ac800560b6a00158037800560d22001582e6800560b420015800c800560b76001582f2800560ee2001582d5800560b5a001582df800560cf6001582d880056002a002582b2800960036002580128032e0b2e00cb82a08032e094200cb829e8032e0bd200cb82f58032e04a200cb802e8032e03d600cb80f38032e005200cb832980242005305710014c01e4005307c50014c00a4019700c50065c0754019701d9034e403160d3e00c5836580972012306770048c196c012307b30048c1a74012305910048c06f40371005d82d5801760bd6005d8128801760cf6005d82d6801760b4e005d82b980176011a005d814a801760ad6005d802c801760242005d8113801760b9e005d8010801760bb6005d8391802f2004b06910012c01bc004b00030012c1784004b013f0012c001c004b05ed0012c00b4004b01590012c056c004b015d0012c0584004b02670012c16d4004b00190012c16ec004b07710012c0054004b05650012c16fc004b05b10012c16b4004b05ab0012c169c004b02a90012c0814004b05710012c15cc004b05d50012c1734004b07510012c1d3c004b05a10012c179c004b01e30012c0234004b00510012c12bc004b056b0012c0014004b00590012c09c4004b02950012c173c004b07230012c0174004b05e90012c02b4004b05930012c01e4004b00770012c196c004b06590012401760b3a005d82f3801760b5a005d82f2801760ed2005d83b2801760e9e005d83ac80176018e005d8113801760bc6005d82ed801760f52005d81ec8017606ee005d809d8017608b6005d821981162003705ed000dc1cdc00370571000dc1da400370767000dc1d8c00370751000dc1d34003707bd000dc1efc003700f1000dc164c003705e3000dc127400370079000dc01dc0037001b002ec008c00bb0569002ec194c00bb0563002ec172c00bb05d9002ec173c00bb0471002ec0d9c00bb0723002ec0c4c00bb0393038e400560b7e001582d8800560b560015833d800560b5a001582f6800560ae600158045800560122001580f18005603d6001580f3800560ad6001580028005600ba0015802c800560242001582f3800560b9e0015839180056002a00c582a0803160a7a00c582f480316004200c5800b80316017a00c582ed80316044e007a805ec16b4017b0769005ec1d94017b07a9005ec0dc407b1002182f5800860bae0021810880086022a0021812f800860cea00bc800ac17b4002b0737000ac15c4002b05d5000ac1734002b0767000ac1d8c002b05a1000ac1ef4002b00f1000ac164c002b05e3000ac01e4002b0077000ac0054004300210062c196c018b07890062c06840d39001982d3800660006001982f080066027e00198003800660bda00198016800660552001981028006602b6001980ac800660b6a00198037800660d22001982b8800660ae6001982ea800660b9a001983b4800660eca001983a9800660b42001983ae8006603da0019800c8031604e200c5841b80316011600c582b5803160aca00c5801d80316006a00c5801c80316006200c582ed803160b9600c5806180316000a00c582d5803160b5a00c582df803160f5200c5814a8031600b200c582d8803160b3a00c580bd80316044a00c582e7803160bd200c5839180316015a00c581df8031607b200c582c980316074a00c581bb8031600f200c583eb80316070e00c582b4803160bce00c583c58031605b607d08061c169c018705710061c1e0c018707710061c16dc018705bd0061c060c018702950061c1abc018700bf0061c1e24018701a10061c1a74018706a50061c1a8c00f100bf832c802fe0c7607c48055c1d94015707630055c0164015702510055c173c015705eb0055c1cbc015704810286400b60bc2002d83b2800b60ec6002d8421800b60142002d82c2800b60cf6002d8343800b60d06002d8342800b60bba002d82f5800b60bae002d82e7800b6002e002d82f4800b60a76002d82648143a002f0583000bc043c002f0103000bc0464002f05d9000bc176c002f05cb000bc1c34002f0371000bc0b7c0b91000780018001e0bc20007809f8001e0b6a000780378001e0d22000782ea8001e0b9a000782d08001e000e001782cb8005e002e002d82f7800b6003e002d8016802ae0b7600ab82f2802ae002600ab83b8802ae094e00ab82d4802ae0a6a00ab8298802ae0b5600ab82d6802ae107e00ab81fa802ae107600ab82f4802ae0bd600ab80d4802ae02b200ab80ad802ae02c200ab80b1802ae04ce00ab8145802ae0d9200ab82ce802ae09da00ab841a802ae0bb600ab8081802ae00be00ab803d802ae006e00ab8019802ae013600ab80f7802ae008e00ab80f8802ae0f1200ab832c802ae0c720678804dc1a9c013706ad012e401ee0ae6007b8048801ee024200ec802fc17ac00bf05ad002fc16ac00bf0573002fc023400bf008b002fc15ac00bf0005002fc016400bf002f002fc1ecc00bf025f002fc173c00bf05cb002fc164400bf0211002fc1c8c00bf0367002fc0c9c00bf02df02eb400b60006002d82f0800b6000e002d800b800b60bde002d800f800b6027e002d82da800b60d22002d83b3800b60eca002d83b1800b6005a005f82d48017e059a005f81648017e0bd2005f82f58017e00aa005f82de8017e0ee2005f82848017e0b56005f81fa8017e0a1e005f82908017e0992005f82ce8017e09ca005f82eb8017e0bb6005f807e8017e0162005f801d8017e02a2005f80b0803b200ab0767002ac1d9400ab04a7002ac138c0a45) (ReplayFast.packedGroup 4 0x7305e5001cc121c007305e7001cc16ac0073067b001cc0fd4007305ad001cc15cc00730769001cc1d940073074f001cc1d4c00730759001cc1d740073008d001cc022c007300c7001cc15ac00730005001cc016400730121001cc1594007305e3001cc173c00730021001cc1c8c007300bd001cc0f64007305db001cc0dd40073002f001cc04ec007305cb001cc0b7c0073046d001cc0ca400730707001cc1e2c00730431001cc118400730467022f400d6000e003582f6800d6002a003582f7800d60006003582da800d6003200358012800d60a52003582f4800d60a4e003582f3800d60bc2003582d5800d60cf6003582d6800d6027e00358016800d604ce003580ae800d602b600358037800d60ae60035841b800d603c2003580c7800d60ad600358002800d6024200358045800d6046600358010800d600760035805e8176a004b05e70012c17bc004b03f50012c15cc004b07670012c1d94004b07510012c1d3c004b00130012c147c004b07f30012c078409610019800a800660bde00198001800660bc20019809f80066000e001982f680066005a0019812480066040a001980b08006602b6001980ac800660b6a00198037800660d22001982b9800660ed2001983b3800660eca001983b1800660f0600198429800660ee2001982db800660b76001982de80066017e0019841b800660ad60019800c800960a56002582538009600aa0025828f800960a46002582f4800960b3a))
def a13 : List (Nat × Nat) := [(3,0x7983200fa04801d808003e01d), (10,0xf306402000fe04801d808003e01d), (11,0x1e60c805c02dc1520990388120082031), (12,0x1b6079832010004801d808003e01d), (13,0x238100079833c1900bb05b82380f804801e008003a01a), (16,0x17809403e01e60c805402000ec0710240104070026), (18,0x1c00db84001e60e006401f809001f), (20,0x5e02380f806e02000f807903b01c80c005a02b00f007002000e8068028012), (22,0x2800fd079832018008002400f8076020), (26,0x1e60e0064020009e04801d808003e01d), (28,0x1b70bc058025011e07f83e01e60e006402000e205e027012008203e010007c03a01a), (42,0x4001fe0f3078838419e07e), (46,0x36e17e0bc04a023c0f8079832010007f038817809004101f008003e01a), (47,0x36e17808f03e01e60e106402000e807102f012007c038017808003e01a), (61,0x12e08f02dc15c06e01f00dc06002f010007c03400e), (72,0x2f007903b01c80e206002d015809003800e806002a012), (77,0xbc03e010007903a017c0ae038), (85,0x2000f307083200fe07702400dc03e017), (94,0x36e0f305c02bc152096), (95,0x47008a03c0100074034005), (97,0x1c00db05f823808003f81c80bc05a02780f80780220100074034017009003c014006), (98,0xbc03e010007903b01740aa038)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5db0019c17ac006703bd0019c1cac0845001182f0800460e3e0011842b800460846001181f6800460b06001181e2800460bb6001182ec80046045e0011801d80046019200ee8006c000c001b05d10006c1cec001b00070006c01c4001b056f0006c16f4001b05bb0006c080c001b05d50006c1734001b07670006c1d94001b05a10006c179c001b01e10006c0064001b00150006c17bc001b016f0006c138c001b04550006c1134001b05210006c0fbc001b05dd0006c1994001b00230006c00f4001b05eb0006c1b24001b00330006c164c001b00350006c173c001b00590006c06d4001b01f70006c0644001b06810006c098c001b012b0006c0254001b00670006c01ac001b01290006c096c001b055f0006c1914001b06370006c02dc001b020f0006c004400190035839d800d606b60035838280d12006705e70019c0784006701fb0019c1f5c0067080b0019c06d4006701910019c178c006705cf0019c172c006703cb01734008e0e76002383a78008e0e9a002382c88008e090a002380fd8008e06b6002383828008e0b260344800cc1d9c00330763000cc17b4003300f1000cc144c003305e3000cc164c1015001582d3800560b7a001582dd8005605460015813480056029a001580be80a5a000f06930003c1a3c000f05ed0003c1954000f04d302ec4000e0ece000383b28000e0ec6000383a88000e0e9a000382b88000e0d22000380378000e0006000782f08001e027e00078003800560bda0015800a800660b520019800c8008e0b56002382df8008e10620023833d8008e0b620023839b8008e0f7a002383df8008e01e2002382c98008e0bc60023824e8008e006600238011800d60bd200358168800d60586003582f5800d60bde00358284800d60a1a003581fa800d6096a051e8011c16ac0047067b0011c16fc004705ad0011c15c4004704d30011c176400470023001ac01dc006b0159001ac1eac006b0107001ac03e4006b05d7001ac176c006b0721001ac0274006b00bd001ac15ac106d003382b8800ce012e003380ad800ce00ee003383d5800ce00460033808d800ce0bb200338269817a200330015000cc16a400330007000cc17b400330003000cc17840033013f000cc16d40033006f000cc1a4400330573000cc1da400330767000cc1d9400330783000cc214c00330771000cc16e4003305bb000cc16f4003300190019c179c00670033001ac20dc006b056b001ac00d4006f05ef001bc0154006f001f001bc129c006f05e9001bc147c006f0523001bc0b44006f011b001bc1674006f03ad001bc17ac006f0151001bc176c006f03fd001bc0584006f003b001bc1fd4006f0725001bc03b4006f057901e9400d60b52003582b9800d60e9a003583ab800d60586003580f6800d60bd200358045800d608de003582b2800d6007600358018800d60bb6003582e5800d609ce003581df800d60f2e003583a3800d60dba0035836c80c52006705b50019c1dc4006705bd0019c16a4006705e10019c1a440067015b0019c00cc006b05ef001ac0154006b001f001ac17a4006b011b00a8400ce027200338095800ce02b6003382da800ce0ee2003382de800ce10a6003382d4800ce0bc200338348800ce0b4e00338161800ce057e003382f4800ce006600358332800d60fea0035833d800d602620035809a800d607f6003580a8800d60522003582be800d60b0600358093800d60af200358071800d60bb60035827380ea2006705eb0019c02540067015b0019c1784006707650019c1d8c006705dd0019c1c940067050f0019c1434006704c90019c1644006704810019c175c006705cf0019c1a0c006706530019c05440067006b0019c03f40067056b0019c08c40bb500198001800660b6a001983b8800660b7a001982dd800660f06001982dc80066002a001982d480066000e001982f6800660bc20019809f8006600de00198348800660ae6001983b3800660eca001983a6800660eae001981698006605aa001981628006603c2001982f4800660bde00198271800660a42001982918006608aa001982268006600320033841b800ce01160033801d800ce0062003382ed800ce0b96003381fb800ce077e003382ee800ce0f2e0033802c800ce0e8e003382e7800ce0dba0033816d80c52003305b5000cc1dc4003305bd000cc17a4003304e3000cc17ac00330783000cc16e400330853000cc178400330759000cc1d3400330757000cc1d740033015b000cc04e4003300190019c1774006703fd0019c19940067067b0019c1604006701350019c05440067057d0019c160c006703a70019c1404006707970019c15e4006704c90019c1d1c006706cd01bc400660bd6001982f0800660eca001983b18006607ee00198392800660bb600198287800660992001982eb800660d060019807e80542002b0007000ac17b4002b0003000ac1784002b013f000ac16d4002b006f000ac1a44002b0571000ac1d9c002b0765000ac1d8c002b002d000ac0564002b015b000ac0054003305ef000cc0064006705ab0019c16b4006705bf0019c0fd4006705b10019c00cc006b052b001ac004c006b051f001ac1ef4006b0837001ac12d4006b0593001ac12e4006b056b001ac0164006b0079001ac173c006b0569001ac1c8c065500338003800ce0bda0033800c800ce0b7e003382d8800ce0e6e0033800a800ce0bde003381fa800ce0b5a003382d5800ce0006003382f0800ce027e00338016800ce04ce00338124800ce040a003380b0800ce02ba003380ad800ce02b2003382da800ce00de00338348800ce0ae2003382ea800ce0b9a003383b3800ce0eca003383b1800ce0b42003382f3800ce004a00338294800ce0a4e003382f4800ce006a003382f2800ce0072003382ca800ce03b6003380ee800ce0a36003382ce800ce09da003382ed800ce02060033803d800ce006e0033801980336019600cd803c803360b2600cd80f9803360a2200cd82cd808f20197065b0065c19640197069d0065c06840f11) (ReplayFast.packedGroup 3 0x74d0006c1d5c001b000d003bc17a400ef0039003bc165c00ef0363003bc00dc00ef006f003bc17bc00ef04a7003bc148c00ef044f003bc130400ef0493003bc1d1c00ef0709003bc1b740691006f82d3801be03da006f8112801be04d20296801cc1744007305e7001cc07840073018f001cc008c007307d7001cc07dc0073003d001cc164c007305eb001cc00d4007301b502e7400360b7a000d82dd800360006000d82e8800360bc2000d839d80036001a003981b1800e6006e00398019800e600aa05ee8019c0a8c006700f70019c07b4006700110019c00cc0bb9003783b3800de0ec6003782f6800de092a05128019c169c006705e10019c09a40067077f0019c217c0067022f0019c09440067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7782ea801de0b9a007782d0801de0bce007780f0801de031e007783eb801de03ee007782c9801de006a007782e7801de036a007782f5801de0a7e00778299801de0bda007782f7801de0d2600148006c15bc001b05bd0006c16ec001b00030006c1744001b05e10006c1cec001b02a30006c080c001b05b90006c16dc001b07670006c1d94001b) (ReplayFast.packedGroup 0 0x7782dd801de040600778001801de0ba2))))
def a14 : List (Nat × Nat) := [(1,0x3cc19004801d808003e01d), (3,0x8003cc1e20c805e012007a03b), (6,0x39e1c508f84001e60c8040012008003e01d808003e01b), (8,0x4b82000f307883201780b705001fc09e04802000f807601f), (10,0x73c23e08003f81f40e406102f011407c03c01d8088040012), (12,0xb004001e60c805e02000f8061027812004001f), (17,0x16007983801b20c80608274134080030817804001c), (25,0x8f84001e60f106402f014008003f81f409e04802000f807601f), (26,0x1b80c104e826813201c), (27,0x8003cc1c20c805e02740f8048), (28,0x2c010007983801900c104d02000e204f024008003e01c), (55,0x17e04001fc0fa07102780f807601f), (59,0xe7847c2020f3070032018209a04001c409004501f00ec04001f), (101,0x7202d015804401d00a8048014006)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7510068c1d3c01a305c50068c078401a300190068c12c401a3082f0068c178c01a300790068c17bc01a3051d0068c147c01a305db0068c0fbc01a305dd0068c19ec01a301530068c03e401a300fd0068c176401a305d70068c0bdc01a304d503fd401e60546007982ea801e60b9a007982d0801e60b4e00798134801e6029a0079814b801e603be007981178176a00ef000d003bc206c00ef068d003bc0a8c00ef0139003bc056c00ef0783003bc16e400ef0853003bc000c00ef05d1003bc1d3400ef0757003bc01dc00f305e5003cc01e401a300af0068c107c01a3040f0068c1d1c01a300cf0068c034c01a306870068c1a0c01a305eb0068c175c01a3054b0068c14cc01a305e70068c03440bdd00d380a98034e00fe00d380818034e0b9600d382ed8034e08da03048068c078c019900cf840d8033e0e7600cf83b38033e0ec600cf82f68033e092e00cf829f8033e0a2200cf82f58033e09ae00cf83bb8033e0bb200cf80878054a019b05a70066c1d4c019b075d0066c09a4019b02970066c03fc019b059d0066c176c019b07ed0066c2174019b03a50066c0dc4019b057d0066c1774019b06650099401e600ee007982f2801e6001a0079840d801e60006007982e8801e60e7600798346801e6050a0079809c801e602b6007983c1801e60b7200798429801e60ae6007983a8801e60ea6007983a6801e60eae00798049801e600f200cd801b803360b4a00cd813480336016e00cd82b780336066a00cd8098803360d9e00cd837a803360e0600cd8336803360e8e00cd813f803360b1a00cd823480336092600cd82cd8111a016f05d1005bc0d8c016f073b005bc1d34016f0757005bc025c016f0747005bc124c016f0343005bc00d4016f02ef005bc173c016f05cb005bc1a1400fd009783848025e0dba03488049c1d9c012707650049c17bc01270093004bc119c012f0521004bc0fcc012f00dd02ed4024e0bde009383b38024e0eca009380078024e0a3e0093806e8176a00f305e7003cc01dc00f305e5003cc000c00f305d1003cc1cec00f3000d003cc1a3400f302a3003cc080c00f30095003cc056c00f30783003cc16e400f30853003cc15cc00f30751003cc1d3c00f30753003cc1d6400f3074d003cc1d5c00f305a7003cc078c00f304af003cc019c00f3056f003cc0cd400f306cf003cc1b4400f306fb003cc1c0c00f30747003cc04ec00f30459003cc03c400f3059d003cc09a4052d006782f38019e0606006782eb8019e1036006782e88019e00460067801e8019e0bd6006783bb8019e02a60067803f8019e0b06006780878019e0206006782e58019e0bb2006782ed8019e05da006781af8019e0602006780ce8019e02da0067818c8019e0ada006780da8019e0abe0066803bc003400ef081b003bc0a8c00ef0203003bc056c00ef0783003bc16e400ef05b7003bc214c00ef074d003bc1d5c00ef05c5003bc01dc00f300af003cc1d1c00f300790049c1514012705390049c17b40127006f02f7401e60b1a00798049801e60006007982e8801e60bce0079804b801e6031e007982b1801e605de007982e5801e60232007980188013a00ef0003003bc174400ef073b003bc1a3400ef0033003bc0d8c00ef0037003bc01bc00ef0229003bc17bc00ef03f3003bc007c00ef0153003bc160c00ef0115003bc10b400ef072702eb400ce0072003382b7801e2001b07830006c16dc001b05d50006c1734001b05a10006c16cc001b05e10006c1dc4001b05bb0006c00cc001b000d003bc17a400ef0537003bc153400ef0543003bc17bc00ef05e7003bc17b400ef01ed003bc1a4c0029000d8019800360f06000d82d9800360ee2000d8006801de0b76007782f0801de0546007782dc801de0b6e00778429801de0ae6007783a8801de0ea6007783a6801de0eae0077803b802de066a00b78367802de0dea00b783a3802de0b1a00b7804b802de0a8a00b7829c802de0bda00b78037817ba012f0003004bc1744012f073b004bc0a8c012f0203004bc1734012f05a1004bc179c012f01e1004bc063c012f07d7004bc07dc012f0593004bc1a8c012f0097005bc17bc016f0533005bc17ac016f01b5005bc173c016f035b005bc1c14067d009782c98025e03c2009782d38025e044a009780378025e0ef20097814b8025e0d52009781388025e0d3a009780ec80742006707830019c16cc006707710019c0034006705bd0019c16ec006700030019c1744006705e10019c1cec006701390019c16dc006700970019c17a4006700070019c02dc006700cd0019c179c006703630019c00cc006d00cd82dd8033603da00cd8101803360baa00cd82e6803360b4200cd800a80062016f05e9005bc001c016f0783005bc16e4016f0853005bc1d9c016f0765005bc1d34016f0757005bc17bc016f0223005bc05bc016f04e3005bc176c016f044d005bc1484016f03ef005bc1774016f0665005bc04d4016f057d005bc0324016f05d9005bc0f14016f004b005bc140c016f04d503a34025e0f06009782d98025e0ee2009780068025e0b7a009782dd8025e0006009782e88025e0bc20097839d8025e0546009781018025e0b72009784298025e0ae6009783b38025e0eca009783a88025e0ea6009783a68025e0eae0097803c8025e0b2e009781b18025e006e009780378025e0bde009782538025e0a46009782278025e0982009782498025e0e8e009783678025e0e120097836e8025e066a0348803cc174400f3073b003cc15cc00f30751003cc1d4c00f305e7003cc00e400f301e1003cc063c00f30335003cc1f5c00f301f7003cc1bd400f30593003cc164400f3003d003cc17ac00f301b5003cc173c00f3035b003cc1c14067d000d82dd800360bc2000d82db800360baa000d82e6800360b42000d82b780036001a0079803b801e60bd20079829b801e60a9a007982a1801e60bde007982f3801e60bda007980f6801e60d260014803bc16ec00ef02a3003bc01dc00f30545003cc14e400f305ed003cc01bc0bdd) (ReplayFast.packedGroup 3 0x7d70071c03e401c700c90071c05cc01b100df82d38037e0bce00df82f48037e103600df82e88037e0e7600df83468037e0f0600df82db8037e10a600df83b28037e0ea200df83a78037e0ea600df83a68037e04d200df814b8037e0b3a00df806b8037e0bc600df82358037e01ba00df82f58037e0e5600df801e8037e107a00df82c88037e004600df82c98037e090a00df82b78037e06b600df83828037e066a00df817480cfa01bb05a5006ec1ddc01bb06c9006ec054c01bb027f006ec160c01bb059b02814035e0b4a00d780e38035e0fae00d780b8809ea01a305e70068c000c01a305d10068c1cec01a3068d0068c080c01a3015b0068c16e401a305b70068c15cc01a307670068c1d9401a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5e9006fc1e0c01bf000d006fc034401bf009d006fc176c01bf05e5006fc179c01bf0003006fc174401bf073b006fc1a3401bf02a3006fc0a1401bf0203006fc038401bf015b006fc16dc01bf0573006fc1d9c01bf0763006fc078c01bf00df0071c17b401c700f10071c195401c705130071c178c01c7059b0071c134c01c705930071c176401c7) (ReplayFast.packedGroup 0 0x6fc01dc01bf))))
def a15 : List (Nat × Nat) := [(6,0x6d823e0f3064020009004001f00ec04001f), (25,0x2c010007983801900c105d02000e204f024008003e01c), (51,0x1600a004602000f3070033c1900c5060826810007102f012008203e01e008003e01c), (59,0xdb047c1e60c806082000e204801f00ec04001f), (60,0x8f83cc1900c104001fc0fa06102f013c09004501f00f0076020), (73,0x39c14008003cc19e0c806082000fc07102400f8078020), (75,0x3141780a004e826810a01c), (91,0x5001e60e1064031418209a04001c409004101f00f004001c), (102,0x5f82740f3067832017c0ba05802a410808003f81f40e205e02400f807803b), (103,0x5002020f3066832018209d04001f00e204802080f8078020), (104,0xe2847c2000f307883801900c1040013c09004101f00ec04001f), (105,0xa003cc19e0cd064030416009d04001c409004101f00f0070020), (107,0x5f02c008003e81e80c205e0268114078020), (110,0xe705f028010007883b81a008003e81e80f207002080f8078020), (111,0x36c11f08003cc1c00c806082000fe04801f00ec04001f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6650070c04ec01c304590070c0c1c01c3059d02784001e0006000782e88001e0e76000780068001e0f06000782dc8001e10a6000782b98001e0e9a000783ab8001e0b66000783b88001e0b76000782de8001e000e00e182cb8038606c600e1801b8038601be00e18349803860e8e00e1823480386092600e1826080386097a00e182ca80386094e00e182c8803860bde00e181348038601c200e382f48038e01c600e9814b803a60f5e00e980c1803a6045e00e981438176a01c700030071c174401c7073b0071c0a7c01c702a50071c0a9c01c700110071c030401c705dd0071c15bc01c700350071c0d1401c705cf0071c15a401c700590071c19fc00d500e18001803860ba200e1839d80386000e00e1801b803860b6600e183b8803860b7a00e182cb803860e9a00e183c1803860b7200e183ab803860ae600e184298038606c600e1806f803860e8e00e1823480386092600e1826080386094e00e182f78038604d200e182ca803860d2600e182dd80386001a00e1803780386053a00e1815380386018200e182b780386068a00e181a1803860e2a00e182b18038605de00e18211803860b9600e182c180386006200e180c98013a000f05b30003c1dc4000f05bd0003c16ec000f00030003c1744000f073b0003c0034000f07830003c16e4000f08530003c15cc000f074d0003c1d5c000f05e70003c0784000f00070070c17bc01c300a30070c176c01c3003b0070c022c01c300890070c15bc01c3056b0070c0bac01c300590070c173c01c3035b0070c1c1401c300350070c037c01c303490070c11040e8d00a383b38028e0eca00a381f98028e09da05208003c179c000f05b30003c1dc4000f05bd0003c16ec000f00030003c1744000f073b0003c1e0c000f05b90003c214c000f05730003c1d34000f07570003c0054000f00070051c17b4014700f10051c1954014700190051c178c014707470051c134c014701fd0051c062c014700df0051c1764014700a30070c0d7c01c305db0070c172c01c3003b0070c03ec01c3001d00274001e0b66000783b88001e0bce000782dd8001e002a000780688001e0b4e000780f08001e04d20007800380a5a01a305bd0068c16ec01a3017d0068c08bc01a300a302ed4001e0b66000783b88001e0b7a000782dd8001e002a000782b98001e0006000784298001e0f06000782dc8001e0ba20007839d8001e00ee000782358001e04d200078003803460bce00d180f080346001a00d1815280346054e00d18060803460ade00d18068803860b0600e181de80386078a00e182ed803860bb200e1811780386007600e18064803ba01a305d10068c0aac01a305e70068c008c01a3003d0068c17ac01a3073b0068c01e401a305850068c108c01a3068b0068c0d6c0b9d00c182b980306026200c1841b80306011600c18332803060ad600c1801d803060e5a05da803cc0ac400f302af003cc0aac00f305a5003cc167c00f305e7003cc174400f30023003cc00f400f305eb003cc1b2400f30061003cc09fc00f30593003cc166c00f30035003cc13fc00f305cf003cc166400f301b5012d401de0b4a007782f3801de0ba2007783a8801de0ea6007783a6801de0eae007782f1801de0e8e007780e3801de0d9e00778384801de0dba0077824f801de0682007782b780cd2002b05e7000ac000c002b05d1000ac1cec002b0783000ac16e4002b0853000ac1da4002b0763000ac1d34002b0757000ac17a4002b0033000ac063c002b0225000ac0aac002b024b000ac01bc002b00f1000ac1954002b05e3000ac1d1c002b059b000ac1e9c002b0709000ac1b84002b0241000ac1c74002b00c1000ac1c9c0bad000d83c1800360b6e000d82ea800360b9a000d83b2800360ec6000d82d08003602b6000d8006800560d1a0015803b800560b6a0015805080056005a00158421800560ee2001582c2800560cf600158343800560d0600158342800560bda001582ee800560bd6001582eb800560b9e0015800b800560bd200158264800560a1e00158297800560a8e001582f7800560bce001580f18005200ef000d003bc1a3400ef02a3003bc0a1400ef015b003bc1e0c00ef05b9003bc16dc00ef05cd003bc168400ef074d003bc1d5c00ef081b003bc01dc00f305e9003cc034400f300af003cc14dc00f3054d003cc150c00f30549003cc1d1c00f305ef003cc179c00f305ed003cc17ac00f3058d003cc078c00f300790070c09a401c307770070c1b2401c300610070c1fac01c3009d0070c0a5c01c301530070c09fc01c306a30070c06fc01c3024f0070c176c01c3022d0070c03e401c3059b0070c1ae401c3069d0070c0884043d00d1803b803460bd200d18001803460ba200d1839d80346001a00d1834680346054600d181428034602b600d183c1803460b7200d18429803460ae600d183a6803460eae00d18068803860b2e00e181b180386006e00e1806f803860e8e00e1823a80386092600e1826080386097a00e1806e803860bde00e1800f80386044600e180a9803860bb600e182c18038601f200e1807e803860bb200e182eb803860e1a00e1817b8038609aa0394806ec165401bb05e9006ec206c01bb068d006ec1d9401bb0763006ec1d4401bb074f006ec169c01bb0269006ec12b401bb0297006ec216401bb059d006ec027401bb00dd0070c176c01c305eb0070c1cac01c3050f0070c120401c304c90070c173c01c305d70070c1a1401c300fd00a94037e0ea200df83a98037e0d9e00df804b8037e0ade03348068c01dc01a305e90068c000c01a305d10068c1cec01a3000d0068c1a3401a3015b0068c214c01a307830068c1d9c01a307650068c1d6c01a3075d0068c034401bf05e5006fc027401bf05db006fc037c01c305ef0070c138c01c305210070c0fbc01c3040d0070c102401c305dd0070c19ec01c301530070c03e401c300fd0070c040401c305d90070c175c01c305cb0070c1c3401c302ed0070c11cc01c303130070c0e7401c302fb0070c15f40711) (ReplayFast.packedGroup 3 0x5b70074c10bc01d305db0074c1fb401d3068d0074c000c01d305d10074c1cec01d308530074c15cc01d3074f0074c15bc01d300810074c03a401eb035b007ac103401eb041d007ac217401eb03a5007ac15f401eb079d007ac177401eb072d007ac0ddc064500e98071803a608ba00e9821d803a6087a03428071c10d401c7043901a1403860bca00e182c180386023200e182e58038608da030c8033c179400cf05e90033c1d4400cf074f0033c15cc00cf04af0033c179c00cf00070033c1a3400cf07830033c16e400cf08530033c000c00cf075b0033c1d4c00cf07590033c0aa400cf029f0033c0a9c00cf02ab0033c019c01c3056f0070c0cd401c301310070c1b4401c304310070c1bec01c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6780038019e0d1a006780018019e0ba20067839d8019e001a006783c18019e0b72006784298019e00ee006781348019e00ce00e1807f80386052e00e183d7803860bb600e182ce80386050e00e18070803a601d200f58046803d6060e00f5808f803d60cca00f580a9803d602ce01308074c179401d307530074c1d7401d307830074c16e401d3) (ReplayFast.packedGroup 1 0x56002a006782f48019e0b4e006783a88019e0e9e006782b98019e0bce006780f18019e095e))))
def a16 : List (Nat × Nat) := [(3,0xdb04001e60c8060820009004001f00ec04001f), (6,0x36c11f079832010004801f00ec04001f), (10,0x6d82000f307803801900c104001fc0fa04801f00ec04001f), (59,0x3cc1c00cc06403141780ba04f01f409001c), (60,0xbf84001e60f107003401900c1058026810007f03e81e80bc04801e00e004001c), (81,0x4001fe0f3067830415e07e), (96,0x9d04781e60c806082e80f405e027812007c03c01d808003e01a), (104,0x39e0f3078832018208003f81bc0c204801f00ec04001f), (110,0x17e0be05002000f3070837c1b20d0064030413c08003f81f40e004802080f8076020), (111,0xf306282f01740a004f027410a01c), (113,0x66832c18a0bc050027413401c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d10019c214c006700070019c019c006707470019c206c0067068d0019c1cec0067000d0019c16dc006707670019c1d94006705e70019c00cc010705950041c0784010705230041c147c010705e50041c1674010704ed0041c0fbc010704090041c024c010705db0041c1774010701610041c0594010701670041c040c010706650041c19ec010700b10041c020c010f0087006ec04d401bb00e70094402c60bb600b18076802c601de00b18058803760afa00dd8064803760bae00dd82ec803760e1a00dd817b80e72006705ef0019c1d34006707570019c15cc006705d10019c019c006707470019c206c006707510019c1d4c00670033006ec179401bb00a3006ec024c01bb05db006ec081401bb0081006ec103401bb0409006ec037401cb056f0072c0cd401cb008b0072c0ba401cb06fb0072c00bc01cb05cb0072c11b4062500dd82f3803760ba200dd80118037600f200dd801e817aa010307670040c1d940103051f0040c119c0a41007982f3801e60ba20079839d801e600f2008182c98020605f2008180fd802060692008180da802060e0a05ce803cc179c00f305d1003cc1cec00f30035003cc0d0c00f305cf003cc0bbc00f301b5003cc172c00f3019b00fb400ce0bde003382e8800ce0e76003383a6800ce0eae003382b9800ce00ce003383a3800ce01e2003383b3800ce0eca003383a8800ce0e9e003382e2800ce006600798258801e6040a00798291801e60a3e007981d6808a2002b0003000ac1744002b073b000ac1d34002b0783000ac16e4002b0757000ac15cc002b0853000ac001c002b0067000ac1d1c002b00f1000ac206c002b0751000ac1d3c002b0753000ac1d64002b05a7000ac09a4002b0015003cc165c00f30363003cc124c00f30081003cc01e401bb05e9006ec11d401bb04c1006ec12f401bb04ad006ec216401bb00e5006ec0a5c01bb059d006ec037401ef00e1007bc15bc01ef0335007bc1b4401ef0431007bc1bec01ef013b022f4037602ae00dd81408037201cb074d0072c1e0c01cb05b90072c1d5c01cb05730072c000c01cb05d10072c214c01cb00070072c019c01cb07470072c005401cb03630072c124c01cb00810072c01e401cb05e90072c206c01cb07510072c1d3c01cb05a70072c165c01cb04750072c130401cb04ad0072c216401cb009d0072c176c01cb04bd0072c1cec01cb00f10072c09a401cb068d0072c003401cb02a90072c0a7c01cb02a70072c038401cb056f0072c022c01cb01310072c219c01cb06670072c039402a500e182c8803860ba200e1839d803860eca00e183b1803860e9e00e183a680386006a00e181a180386068a00e182e780386090600e18177803860e2a00e182b4803860d0a00e18032803860b4600e1828780386099200e182e580386001205d68040c165c010305950040c07b4010304c10040c11a40bc900798001801e60ba2007983a6801e60f06007982dc801e60eae007982b9801e610a600798003801e600ce007983a3801e6002a00798249801e606c6007982cb801e60e7600798078801e604d200798346801e6001a0079803c802060bca0081823480206097a008182c88020601c20081807f802060f5e008182ed80206050e00818040803de011a00f782b5803de0156072c8040c1744010303630040c1cec0103056f0040c020401ef00b7007bc00d401ef0345007bc055c01ef05cf007bc15a401ef06850035403860e9a00e183c1803860b7200e183ab803860ba200e184298038600ce00e183a38038608d200e18249803860b4a00e182c6803860d1a00e183a8803860ea600e1815480386054e00e1815880386016e00e182b780386066a00e180988038605d200e18218803860cda00e18223803860b36027e803cc005400f30003003cc174400f3073b003cc1d3400f30783003cc16e400f30757003cc15cc00f30853003cc001c00f30067003cc1d1c00f300f1003cc09a400f3068d003cc003400f3006f003cc0aa400f302a7003cc02dc00f3056f0060400560006001582e8800560e76001583a6800560f06001582dc800560eae001582b98005610a6001580038005600ce001583a38005601e200158134800560b4e001583a8800560e9e001583a9800560bce0015800a801e603c6007982cf801e6095e00798070801e60bca00798235801e600f200f7814b803de0b3a00f7807a803de086200f7821b803de0a0600f7820e803de01c600f782b780cd201eb074f007ac1d6401eb045d007ac118c01eb06ed009d403a60b3e00e982c1803a601f200e98281803a609aa05d8803cc000c00f305d1003cc1cec00f3074d003cc1e0c00f305b9003cc1d5c00f30573003cc214c00f30007003cc019c00f30747003cc03c400f30015003cc038400f3009d003cc176c00f305e5003cc11ac00f305e7003cc078c00f30269003cc1a3400f3000d003cc0aa400f302a7003cc01e401d3056f0074c022c01d301310074c219c01d300e50074c199c02a500798155801e60552007982f3801e61036007982e8801e600460079801e801e60bd6007983bb801e602a6007982c1801e201c305e70070c078c01c300030070c174401c3073b0070c1d3401c307830070c16e401c307570070c15cc01c308530070c001c01c300670070c1d1c01c300f10070c005401c302690070c169c01c3000d0070c038401d302970074c1ebc01d3022f0074c176c01d303bd0074c0a1c01d300310074c172c01d304790182403860bce00e180f180386000600e182e8803860e7600e183a6803860f0600e182dc803860eae00e182b98038610a600e180038038600ce00e183a38038601e200e1800a8038604d200e1840d803860d1a00e1800680386055200e1815380386055600e1815880386018200e182b780386004600e1801e803860bd600e183bb8038600c200e180a9803860b2600e182c180386006a00e1803c803860b9e00e182c780386036a01f68033c1cec00cf07690033c1d8c00cf07090033c1b8400cf00df0033c105c0e39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1348019c0054006705ef0019c1d34006707830019c16e4006707570019c15cc006700030019c1744006708530019c001c006700670019c1d1c0067068d0019c1cec0067000d0019c1d44006707530019c00cc010f03630043c124c010f00830043c1794010f0087006ec15bc01bb0335006ec20dc01bb02e9006ec15ac01bb033f006ec0bac01bb0705006ec01640b9d0093801d8024e0062009382ed8024e02d205ca8043c1744010f04930043c0d8c010f073b0043c02dc010f03430043c0554010f05630043c0bbc010f05cb0043c0464010f00310043c064c009d008382cb8020e08d20083825381302006700150019c17bc0067074d0019c1e0c006705b90019c1d5c006705730019c000c0067) (ReplayFast.packedGroup 2 0x8782f78021e0bd2008781118021e0bb6008783468021e0ba20087839d8021e0f06008782dc8021e10a6008782358021e0102008782718021e07de008782068021e0812008780748021e0bba008782818021e0cca0087833d8021e08860087826a8021e087e008780a98021e0686008782ec8021e02ce008782b78021e0192))))
def a17 : List (Nat × Nat) := [(10,0xdb04001e60c806082000fe04801f00ec04001f), (25,0xdb04001e60c806082000e204801f00ec04001f), (51,0xf3062830417409e04e821408201c), (60,0x5801e60e006683201820a004d02000f207102f012004001c), (64,0x2000ff079833c17c07e), (65,0x4001fe0e106e033c19a0a0), (67,0xdb04001e60cf066832018208003f01c009004101f00ec04001c), (73,0x8003fc1e60e106403041780b8027812003e00f), (88,0x4b81e60cd06402f01600ae04e81b809003e01d80dc06000e), (112,0x4602000f307883701b20cd064030414009a024010404001c), (116,0x4001e60f1077034019a0c8024010406202f), (122,0x7983b81bc0d0067832819004e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5db0072c1da401cb07650072c03b401cb00b10072c15e401cb03d702ee403060ae600c18060803960ade008c8068c15ac01a302eb0068c016401a305cf0068c1c14065500c182e88030600f200c181028030601a600c180a98030600fe00c182f280306020600c182e58030601ca00c182ed80306087603048011c001c004700330011c1dc4004705b30011c103c0047041f0011c1084004705e70011c000c004705d10011c1cec0047074d0011c1e0c004705b90011c1d5c004705730011c214c004700150011c1d1c004700870011c00340047075b0011c1d440047074f0011c1d4c004707590011c169c004701e30011c12bc004700e70011c008c0183056f0060c03dc0183008d0060c022c018306d10060c0ba4018306fb0060c1c04018307030060c04ec018300c10068c179401a304590068c118401a3059d0068c10ec01a304f10068c0cfc01a303070068c1c1401a3005902e7403060b7200c182db803060eb600c183ac803060b8a00c1801d80306109a00c181d28176a004700e70011c17a4004705e70011c078c004707510011c1d3c004705730011c169c004704af0011c001c004700330011c1dc4004705b30011c107c004704210011c1064004700030011c17440047073b0011c1d34004707830011c16e4004707570011c214c004700150011c1d1c004700870011c038c004700c10011c1794004700230068c0be401a3043b0068c125c01a303490068c03d401a305ed0068c1c1401a3059d0068c09a401a305cf0068c0a5c01a306850068c0aa401a5002382f28008e0ba20023839d8008e01c6002382f48008e0bce002383b28008e0ec60023801a8008e0686002382e78008e05de0023821e8008e0d0a002382e58008e01ea002380698008e0232002380cd8008e0b3a002381028008e04920023811d8008e004600d1803c803460b3200d18285817aa018301e30060c1d34018307830060c16e4018307570060c15cc018300030060c1744018308530060c001c018300150060c1d1c0183000d0060c063c018302250060c0344018100e782f38039e03c600e783a88039e0e9e00e782b98039e0b4e00e782578039e000e00e780198039e0ee200e782d98039e083e00e782108039e000600e782e88039e0e7600e783a68039e0f0600e782dc8039e0eae00e784298039e002a00e783a38039e010e00e780068039e0ea600e782a48039e021200e782f58039e04d200e783bb8039e01ce00f382f2803ce013a00f38235803ce0bb600f38079803e601ea00f98218803e601c600f782b780cd201e705a70079c167401e704f50079c1e5401e701010079c03e401e700fd0079c172c01e705d90079c175c01e702ef03fd4039e021200e782f38039e03c600e782e88039e0ae600e78073803ce0ade00f38045803ce007600f38018803ce0bb600f382e5803ce08f203048073c179c01cf01e30073c174401cf073b0073c039401cf05930073c0be401cf00610073c0d2401cf028d0073c1c1401cf01fb0073c06d40b9d00e582f3803960ba200e5839d80396006a00e581a1803960b9e00e582b18039605de00e5817b80396036a00e582e5803960bb200e580c880396006200e580868039603ee00e580fe8013a006705e70019c1d34006707830019c16e4006707570019c15cc006700030019c1744006708530019c001c006700150019c1d1c0067000d0019c16ec006701e10019c0374006700890019c15ac006700330072c17bc01cb05330072c0bac01cb04870072c016401cb05cf0072c1ca401cb035b0072c1c140655003383c1800ce0b7200338001800ce0bce003382dd800ce03c2003382b9800ce001a003382e8800ce0e9a003383ab800ce10a600338003800ce002a003383a3800ce01ba00338045800ce0ade00338044800ce033a003382ed800ce006600e5811380396031e00e580688030201bb05bd006ec16ec01bb003b006ec00c401bb05db006ec172c01bb03bb006ec11b4060900c18001803060ba200c1839d803060ae600c183b4803060eca00c180608037609d200dd801a80376068600dd82e78037606be00dd8205803760b9600dd801880376011200dd82b58037600b200dd81ea8177201a3018f0068c078401a300030068c174401a305930068c125c01a307d70068c17b401a302ab003740306000600c182e8803060ae600c182b18030605de00c1817b803060b9600c182ec80306006200c1808880306011200c1802780306033a00c18079803060bb600c18064803ba010f07670043c1d8c010f06930043c1a3c010f05ed0043c1764010f04970043c135c0a21003382d3800ce0bce003382dd800ce03c2003382de800ce0e9a003383c1800ce0b72003383ab800ce0ae600338001800ce0ba200338429800ce000e0033800a800ce0e8e00338006800ce0bd2003382a4800ce01a200338084800ce0a86003381e6800ce08d6003382f5800ce0d2600338134800ce0d920033814b800ce054e00338155800ce055e00338158800ce018200338030800ce04fe003382b7800ce0b26003382cd800ce006a003382e7800ce0d16003380da800ce03ee0033812d800ce0322003382cc800ce0b9600338282800ce06be00338177800ce08ae0312800ac1cec002b0769000ac1d8c002b0709000ac1b84002b00df000ac10540e39000780068001e0f06000782dc8001e10a6000780018001e0ba2000782b98001e0e9a000783ab8001e000e00158033800560e8e0015800a800ce0bde003380198021e0bd2008781118021e0bb600878043803760bca00dd801d8037601ba00e582cb8039606c600e582498039608ea00e58260803960b2a00e5804580396011200e582b7803960ad600e5801a8039605d600e5802c8173a01bb05e5006ec17bc01bb05d1006ec1cec01bb0573006ec1d9c01bb0765006ec1d4401bb074f006ec179c01bb01e1006ec12c401bb008b006ec022401bb051f006ec15bc01bb056b006ec103401bb02eb006ec016401bb05cf006ec1c1401bb0035006ec0be40691) (ReplayFast.packedGroup 4 0x19c001c006700230019c1514006705ed0019c152c006705eb0019c1b24006705390019c17bc006702690019c1534006705e90019c000c006705d10019c1d34006707830019c16e4006707570019c15cc006708530019c0054006707470019c124c006703630019c1cec006700870019c0034006707690019c1d94006707510019c1d4c006700330073c1dc401cf05b30073c106401cf040f0073c02dc01cf056f0073c03dc01cf008d0073c0ba401cf056b0073c0cfc01cf07050073c173c01cf00590073c0f540bb900b782f6802de0ba200b78249802de06c600b7839d802de016e00e781a18039e051600e7817b8039e04fe00e7810d81762006705ed0019c09a4006700030019c17440067073b0019c021c006705730019c16ec006700dd0019c01bc0067008b0019c0ac40067056f0019c09fc006703430019c086c006702f702ec4008e0006002382e88008e0e76002383a68008e0f06002382dc8008e0eae002382b98008e10a6002380038008e002a002383a38008e010e002380068008e0bce002380198008e0ee2002382d98008e0832002382108008e083e002382078008e004600e782f78039e0a6e00e782998039e0bd200e782f58039e090e00e783bb8039e01a200e780608039e0b2a00e780f08039e035200e782f28039e0b3a00e782768039e01a600e782ed8039e02c200e780818039e01ca00e782b28039e005e00e782e58039e05de00e7823680c4a01cb))
def a18 : List (Nat × Nat) := [(3,0x6d82000f3064030410004801f00ec04001f), (10,0x10107983141820ba04f027410a01c), (17,0x6d81e60e0064030410004801f00ec04001f), (25,0x6d81e60c806082000bc04801f00ec04001f), (67,0x7983341900bc04e812007a03b), (91,0x1f80f307083341900c5060826810007a03a01c409004101f00f004001c), (96,0x23c0f307003341900c506082c014008003c81c40bc04802080f8078038010007c038016), (104,0x3fc1e60d806403041700a004e812003e017), (110,0x1cf07983341900c104e812003e00f), (114,0x9703cc19a0c805f02f01700b005702740dc04801f00ec06000e), (123,0x1b40ba04f026c12408a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc98003803260b6a00c983b8803260b7600c982f080326000600c982e88032600ee00c9805080326005a00c98342803260bda00c982e780326010e00c9838280326053a00c9807380d0200ef0023003bc000400ef05e7003bc001c00ef05b5003bc1dc400ef05bb003bc178400ef0767003bc1d8c00ef0249003bc0aa400ef0087003bc17b400ef0511003bc166c00ef04e1003bc135c00ef05e9003bc176400ef018f003bc089400ef010f011e4008e0bce002380038008e0b6a002383b88008e0b76002382f08008e0d1a002380018008e0ba2002382f18008e00460077839f801de0e82007782ec801de0bda00778417801de040a00778146801de01420077833882022004708530011c1d44004705730011c1d4c0047074d0011c1e0c004705b90011c1d5c004707470011c1b3c004700f70011c1b74004700030011c1744004707090011c178c004705e70011c001c004705b50011c1dc4004705bb0011c01dc004703410011c17b4004705930011c00b400470205040540006000e000182da800060ee2000182dd800060bce000180f0800060b7a000182f080006001a000183c1800060b72000182db8000610a600018001800060ba2000182b9800060eb6000183a8800060ea6000183ab800060046000182c680006016e000180aa8000602c2000181028000604ce000181548000601ce00018000803260e2200c9838c803260e7e00c983a0803260bb200c982f680326010e00c982f7803260192010580828041e068e010782b78041e01ee010780458041e0df6010783818041e0076010780188041e0bb6010782e58041e08da010782238041e0626010782cd8041e077e04dc8082c179c020b01e10082c15cc020b05cd0082c1d94020b05a10082c03bc020b00fb0082c168c020b06c90082c1a1c020b00fd0082c173c020b01b50082c07dc020b025d0082c07ec020b025b0082c05fc020b06a30082c06fc020b06bf0082c0224020b00590082c016c020b069d0082c096404a900fd80f0803f60ae600fd82b6803f606b200fd82e5803f6032200fd8018803f6021a00fd8044803f6009a00fd82b5803f60abe03288077c179c01df05910077c03e401df01f70077c0d6401df019102e540006000e0001805b800060552000181028000602c6000180b0800060046000182da800060ee2000182dd800060bce000180f0800060b7a000182f0800060d1a00018006800060f06000182dc800060b6e00018429800060ae6000182ea800060b9a000183a8800060ea6000182d08000601e200018043800060bde000180408000601920001807e800060ade0001807b80006011a00018045800060ac200018000803be007600ef80bf803be0bb600ef83eb803be03ee00ef81fb803be0d4600ef80df803be0b2200ef8419803be0bba00ef834e803be0cca00ef802c803be034200ef80de803be0f1200ef80db803be0c7a00ef831f81f6a019305930064c10fc0193043b0064c1f5c0193018f0064c05f4019301910064c05fc019305e90064c172c019304e30064c140c019305830064c0efc019303c70064c176c019305d90064c032401dd00fd82f3803f6000e00fd805b803f6055200fd8011803f601e200fd8043803f6000600fd82e8803f60bc200fd82da803f60ee200fd82dd803f602aa00fd8073803f604ce00fd8102803f602ae00fd80f0803f60b7a00fd8006803f60f0600fd82db803f60ae600fd82ea803f60b9a00fd83b2803f60b4200fd8274803f6068200fd82b4803f60e0a00fd82e7803f60d0a00fd807c803f601f600fd82d1803f60d9200fd80da803f603ee00fd812d803f604ba00fd8035803f600ca00fd80bf803f60d7e00fd802b803f600b200fd802d803f60c6e00fd8045803f604aa00fd8038803f604ae0788807dc1d9401f70763007dc14340bd500f983a7803e60e9a00f982c88121201e705e70079c174401e707650079c1d8c01e703490079c0d0c01e707150079c1c1401e705930079c173c01e701fb0079c164401e701b50079c14340bd500e782b18039e05de00e7817b8039e0b9600e782ec8039e032200e780188039e021a004e8043c001c010f05b50043c1dc4010f05bb0043c0784010f05a70043c09a4010f0087014b402de0bc200b783b2802de0ec600b78050802de108600b782c2802de0cf600b78343802de0d0600b78342802de0bba00b782f5802de0bae00b782e7802de0a1e00b78264802de002e05e88043c001c010f05b50043c1dc4010f05bd0043c16ec010f07830043c05f4010f01830043c08bc010f022b02ed400ce0b4e003382f0800ce0ba2003380198021e0b260087817c8021e0692008783828021e0b9e008783428021e0142008781028021e0552008783eb8021e02fa02968019c169c006705e10019c1744006703450019c0d0c006707050019c158c006702ef0019c0bdc006705cf0019c172c006705d90019c1a14006701910019c04340f25002382f38008e000e002382da8008e0ee2002382dd8008e0bc2002383468008e0006002382e88008e0bc600238011800ce0e7e003383a0800ce0bb2003382f6800ce105e00338102800ce051a00338050800ce0ce208088011c179c004700070011c16d4004707710011c16ec004707830011c16e4004708530011c000c004705730011c01dc004705ed0011c0064004702050016400560ea2001583a9800560d9e0015807b800560dba00158384800560e9a0015806f80056068e001583a0800560b26049e8003c1e0c000f05b90003c214c000f00030003c1744000f05730003c1d44000f074f0003c1d4c000f074d0003c1d5c000f073b0003c001c002b00150011c1d1c004700870011c008c006705970019c0d8c006705450019c152c006705390019c1534006704930019c17b4006705eb0019c17bc006705e90019c09a4006706c90019c00cc016f0595005bc07b4016f05bb005bc1794016f0771005bc11a4016f05b3005bc130c016f00b70073c164401cf00f70073c120c01cf02e90073c1c14067d) (ReplayFast.packedGroup 3 0x6370039c022c00e700710039c046c00e70073008ec1e24023b01d700e84046e0b46011b83b28046e0b42011b83648046e04ba011b812d8046e0d5e011b80df8046e0d7e011b834e8046e04b20254808ac159c022b05cf008ac1a14022b0765008ac1d8c022b0753008ac1d64022b0757008ac1d74022b05eb008ac14bc022b050b008ac17a4022b0599008ac1334022b0107008ac176c022b04ed008ac1fb4022b03b7008ac0c54022b055f008ac0df4022b006d008ac2184022b0059008ac0fdc0bb90107808181f92020b05e10082c0284020b08430082c1614020b067b0082c1a1c020b06830082c1a14020b05dd0082c17ac020b05d70082c173c020b052f0082c005c0bd100c98011803260bce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5730032c175400cb05cd0032c032400cb05ef0032c041400cb01550032c055c00cb02050032c092400cb02670032c039c00cb03430032c0d0400cb04e90032c03bc00cb05690032c1c1400cb05cf0032c0db400cb06850032c11b400cb01150032c06d400cb01f70032c07ec00cb006b0032c019400e7017f0039c1a8c00e700570039c016400e7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5b70032c008c00cb042f0032c163400cb00010032c001c00cb05b50032c1dc400cb05bb0032c179c00cb01e10032c16f400cb05e10032c003400cb00030032c174400cb) (ReplayFast.packedGroup 0 0xcb07830032c16e400cb))))))
def a19 : List (Nat × Nat) := [(0,0x6d82000f3070032010004801f00ec04001f), (3,0x36c0f3064030410004801f00ec04001f), (10,0x1e60e006603141740a004f027410a01c), (17,0x6d81e60e0066032010004801f00ec04001f), (25,0x3cc19e0cd06403001780a004d02000fe07a030817809e04801f00ec04001c), (50,0x1b607983801b80c805e026810004801f00ec04001f), (59,0x36c14107983801b80c805e02000fe04801f00ec04001f), (67,0x1b60bf03cc19008003f81f40c204801f00ec04001f), (91,0x280100079832018008002400f8076020), (115,0x8803cc19a0c804e82340c204f024010404001f), (119,0xb003cc1c00d9064028413a08002f013c090020), (121,0x2c010007983801900bc050026811808002f012004001c), (124,0xf30700364190098), (125,0x4001e60d806402e00f0048), (126,0x23c11007983601900b80508274132094030813c09004101f00b404001f), (130,0x5002020ff079832018008002400f8076020), (131,0xb802000e2068030813c08202f), (141,0x2f00f304001f80fa07903081740b005401c00d802e012)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57802d8015e00ae0063831d8018e00c6011583c4804560f660115812d8045604ae0115835f80952020305970080c1d3c0203074d0080c0d14020304c30080c1c14020305910241403f60e9a00fd83c1803f60b7200fd83ab803f6000600fd82e8803f60ae600fd8429803f6000200fd803b803f6004600fd83a3803f6000e00fd82da803f60ee200fd82dd803f6001a00fd83b4803f60eca00fd82d3803f601fa010181a080406068601018274804060e0a010181b0804060b9e010182e580406006201018044804060ad60101802c804060bba010181ea80406046203f8807ec001c01fb0001007ec15cc01fb0003007ec174401fb0853007ec1e0c01fb05b9007ec01dc01fb0065007ec03b401fb02a9007ec055401fb05b5007ec1dc401fb05bd007ec16ec01fb05e1007ec1d9c01fb0763007ec158c01fb02ef007ec0bdc01fb0443007ec172c01fb05d9007ec00c401fb010d007ec013c01fb017d007ec021c01fb051102f6403b60bc200ed8050803b6108600ed82c2803b60cf600ed8343803b60d0600ed8342803b60bba00ed82f5803b60bae00ed82e7803b60a8e00ed800b817a200ef074d003bc1d5c00ef0493003bc0d2c00ef00df03a340196000e0065805b8019602c200658001801960ba20065800080196006e006582cb801960b6a006583b8801960b7a006582dd80196001a006583c1801960b7200658429801960ae6006583a8801960e9e006583a9801960eb2006583a6801960eae0065803b801960ade0065807b80196106e00658367801960da20065837d801960e06006583a3801960276006582348019601da006582ca8019603da0065801f80196098a006582608019608ca006582f7801960b22006581ae8019606c2006580408019609da006582e7801960906006582e58019607fa006583928019201db00070076c02dc01db02a90076c000401db05b50076c1dc401db05bd0076c16ec01db000d0076c000c01db05d10076c15cc01db008b0076c00c401db01830076c172c01db00870076c0d8401db008302f7401de000e0077805b801de0552007780b0801de02ae007780aa801de0006007782e8801de00020077801b801de0b6a007783b8801de0b7a007782dd801de0bc200778006801de0f06007782dc801de10a6007783a6801de0eae00778011801de0e8e00778234801de00ee00ed82b1803b605de00ed817b803b60b9600ed82ec803b6006200ed8086803b6009e00ed80bc803b602fa00ed80c9803b60bd200ed8043803b600aa05ee8043c169c010f0269014b401de0b2e007782f0801de0ba2007782b9801de0682007781a1801de09d2007782b4801de0e0a007781b0801de0b9e007782e5801de0d0a00778018801de00ca00778044801de00d6007782ca801de0b2204c48032c178400cb05730032c1da400cb07670032c1d9400cb056b0032c016400cb05dd0032c0f5400cb03d30032c08c400cb05790032c176c00cb03f90032c040400cb05a70032c129c00cb00ed0032c16740a45002383848008e0dba03408000c001c000305b50000c1dc4000305bd0000c16ec000305e10000c0034000307830000c16dc000308530000c000c000305d10000c15cc000305e70000c0784000300010011c008c00cb0065003bc1c4400ef0717003bc1c6400ef073f003bc1d0400ef05d9003bc17b400ef00770043c0554010f02050043c0924010f02670043c0aa4010f00e70043c021c01fb05ef007ec03f4022b0115008ec0d1c023b0593008ec1f5c023b01fb008ec063c023b017f008ec1644023b05e9008ec0224023b052f008ec15ac023b05eb008ec06d4023b032b02e7404560bce011580f0804560ae6011583a8804560ea6011582b78045601ee01158045804560df60115801d804560062011580bf804560bb6011582e58045603ee01158236804560626011582c880456077e00c8807ec17bc01fb05ed007ec179c01fb01e1007ec178401fb0573007ec173401fb00ef007ec03f4022b05cf008ac1a14022b00c9008ac14bc022b05eb008ac06d4022b01f7008ac07ec022b017f008ac1a8c022b0089008ac0164023500c982f6803260bce00c982f0803260eca00c983b1803260bd200c982a780326031e00c9808780326043600c982d1803260a1600c982cc81eb200ef05e1003bc028400ef0843003bc041400ef0683003bc1a1400ef0583003bc043400ef0555003bc154c00ef05d7003bc173c00ef05cb003bc133c00ef02df01bf40196000e006582da801960ee2006582dd801960bce006580f0801960b7a006582f080196001a006582b98019600ca007782b7801de011a00778045801de0ad60077801d801de02fe007782ed801de00e600778050801de040a007783eb801de0b2600778003801de0bc2007782da801de0ee2007782dd801de0bce007780f0801de0ae600778006801de00ca007782b7801de011a007782b5801de01160077801d801de0bb600778039801de014200778124801de0046007782de801de0062007782e5801de08da007783a7801de0eb200778429801de0ea2007783a9801de01ee00778368801de0276007780bf801de030600778381801de0e020077837d801de0006007782e8801de05d2007782c6801de000200778223801de0b360077803b803260bde00c982768032608ca00c9828b80326074a00c98054803260b0600c9811e817a200e705850039c19ec00e7023102ee4019600460065800080196000e006582da801960ee2006582dd801960bce006580f0801960006006582e88019600ca007382c9801ce05f20073824b801ce0bda0073803980326040a00c981548032603f600c983eb80326010e00c980c780326032200c982f7803260bd200c982e5803260a5e00c982f580326036a00c982e7803260e0a00c981ac80d2200e700030039c174400e700230039c125c00e705ed0039c164c00e700010039c179c00e700070039c178400e7068d0039c028400e701050039c19c400e705ef0039c09a400e700870039c0ac404f9) (ReplayFast.packedGroup 3 0x563002dc175c00b70447002dc176400b70431002dc1c3400b70395002dc0e5c00b703af002dc15f40711005780008015e000e005782da8015e0ee2005782de8015e0e9a005783c18015e0b72005783ab8015e0006005782e88015e0ae6005784298015e00ee005780118015e0e8e005782348015e00ca005780768015e04ce005780aa8015e0b76005782f08015e001a005782db8015e0baa005782e68015e0eca005782d08015e01fa005782f78015e0a6a005782958015e0a62005782598015e003e005782f48015e0bda005782f58015e0d92005780808015e06ba005781b08015e0b9e005782e58015e00620057808c8015e0326005780458015e0112005780278015e009a005780388015e00b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5e10004c1d6c0013074d0004c1d5c0013075d0004c008c001307470004c1634001304690004c015c001305950004c07b40013003f0004c05e4001305ef0004c14d40013052b0004c14c4001305e90004c17b4001301010004c0d74001303610004c173c001305cb0004c04640013004d0004c1e140013004f0004c002400b7059b002dc086c00b7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10004c15cc001300030004c1744001308530004c1e0c001305b90004c01dc001300650004c03b4001302490004c0554001305b50004c1dc4001305bd0004c16ec0013) (ReplayFast.packedGroup 0 0x4c001c0013))))))
def a20 : List (Nat × Nat) := [(0,0x36c0f3070032010004801f00ec04001f), (4,0x6d81e60c805e026810004801f00ec04001f), (17,0x37018a0bc04e826810a01c), (50,0xdb04001e60dc06402f010004801f00ec04001f), (57,0x3cc1900af04b0120082039), (59,0x1e60e106e832018a0bc05d027813a01c), (67,0xbf02000fe07d037017807c03b), (100,0x2e010107e03cc1e00e006c03201800b8040013c09002d), (118,0x5002020f3070832018008002400f8076020), (128,0x7c03cc1c20de06e03401900bc050027413401c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b80fd800ee035e003b82c7800ee0b22003b82b2800ee0062003b80da800ee04a2003b82e7800ee0fd6003b814c800ee052a003b8382800ee0e46003b800c800ee101e003b82ce800ee0bca003b8046800ee08b6003b82b5800ee0276003b837480ca2006305eb0018c142401f5001d82f380076001a001d80128007603c6001d82df800760b62001d839a800760b5a001d82d5800760bc2001d83d1800760e3e001d842b8007606b6001d82e78007601f2001d802c8007601f6001d80da8007604a2001d8413807ea001b05ad0006c16ac001b05b50006c205c0b65000780008001e0b7e000782d88001e0012000782f38001e0006000782e88001e0e6a000782d68001e0b56000780f18001e04d200078003800360ade000d81ee80036001a001d841d8007602b6001d815480142001b05e70006c078c001b05a70006c15cc001b05e10006c1c7c001b08570006c0d6c001b05cf0006c03e4001b00590006c03ec001b008d0006c0944001b02a3014c4001e0002000782df8001e0b62000780048001e04d2000782f38001e03c6000782d38001e0d26000780018001e0ba20007839a8001e1062000782d68001e0b56000783b48001e0eca000783b18001e001a000782f08001e016e000780038007602b6001d80af800760552001d82f18007600a2001d83f580076025a001d8128800760bd6001d8284800760a1a001d807c800760e0a001d838e800760682001d82bb800760ac6001d81778007605ee001d82e5800760bb2001d808681ee2001b05a70006c179c001b05d10006c1c7c001b00350006c173c001b00f90006c19fc001b003d0006c03ec001b01b50006c0944001b06c90006c0a64001b02af012e400260ece000983b1800260f7a05ec8003c20ec000f02050003c179c000f08310003c16ac000f07650003c1d8c000f05a50003c071c000f04ab0003c07ec000f05eb0003c1644000f05090286400060006000182e880006000e000182f0800060d1a00018000800260012000d839f800360e82000d82ec800360bda000d8006800760b26001d8249800760bc6001d810e80076003a00318076800c6007e00318145800c60bde0031813b800c60a6200318364817aa003b0003000ec1744003b0009000ec1d04003b05ed000ec1cfc003b05d9000ec0004003b000d000ec124c003b05e3000ec0874003b0593000ec001c003b05b5000ec1dc4003b05bd000ec1784003b068d000ec1d9c003b0765000ec02dc003b0031000ec057c003b028b000ec17bc003b0277000ec129c003b0523000ec0154003b0675000ec13b4003b05e9000ec1ffc0bb5000d8001800360ba2000d8004800360e82000d839f800360002000d8003800360b6a000d83b8800360b7a000d83c1800360b72000d8429800360ae6000d83ad800360ea2000d83a9800360e9a000d83ab80036001a001d807b800760676001d8367800760e06001d83a3800760b1a001d823480076088e001d82cd8007609ba001d800e800ee007e003b829a817ba003b074d000ec1e0c003b05b9000ec1d5c003b0853000ec1d44003b0573000ec1d4c003b000d000ec03dc003b06cf000ec1d1c003b0009000ec000c003b05d1000ec0ce4003b0001000ec001c003b05b5000ec1dc4003b05bd000ec00c4003b008302f7400360006000d82e8800360012000d83a0800360bda000d839f800360bb2000d838c800360002000d82cb80036000e000d82da800360ee2000d82de800360b76000d82f0800360d1a000d8006800760f06001d82dc800760b6e001d82b9800760b9a001d82d0800760076001d80768007602aa001d81248007604ce001d814580076003a004f82c68013e007e004f82f78013e0a6a004f82988013e003e004f82f48013e0bd6004f80878013e0436004f83648013e0f0a004f813b8013e04fe004f83518013e04da004f80e98013e03b2004f834e8013e009a004f80448013e0306004f80bf808f2009b06af0026c1aac04b9003f8003800fe0002003f8076800fe0552003f8001800fe0ba2003f8004800fe0e82003f82f6800fe0e22003f82da800fe0ee2003f82de800fe0b76003f82f0800fe001a003f82b9800fe0b4e003f80f6800fe00de003f8043800fe0fd6003f82f4800fe0306003f8117800fe0a8e003f8044800fe0bb6003f82f5800fe0ad6003f8128800fe046205dc801dc000c007705d1001dc002400770741001dc17b40077073f001dc176400770719001dc000400770007001dc16d400770771001dc16f4007705bb001dc178400770783001dc16e400770767001dc1d940077075b001dc1d5c007700b7001dc05540077001d001dc163400770469001dc00c4007705ef001dc129c00770083001dc148c007704e3001dc0cf400770453001dc17a400770447001dc086c09b900318003800c6016e00318154800c60006003182e8800c60012003183a0800c60bda00318388800c60002003182da800c60ee2003182de800c60b76003182f0800c6001a003182b9800c60b4e003180f6800c6010e003183f5800c6030600318117800c60112003182ed800c60ad600318055800c6046205dc800ec1744003b074d000ec1d5c003b05e3000ec1d1c003b06dd000ec0d1c003b0361000ec172c003b0031000ec0634003b001d001dc0434009d0009800080026000e000982da800260ee2000982de800260b76000982f080026001a000983c1800260b7200098429800260006000982e8800260ae6000983a8800260e9e000983a9800260eb2000983a6800260eae0009803b8002600ca0009807680026049200098004800ee0ade003b807b800ee0d9e003b8368800ee0dea003b837d800ee0e06003b83a3800ee0276003b82c6800ee08d2003b8223800ee0b36003b801d800fe0116003f82ca800fe03da003f8232800fe0bde003f827a800fe09da003f82f4800fe0f0a003f80818176a007705d1001dc00ec007f0031001fc176c007f05cb001fc0d84007f0317001fc0c4c007f033f001fc157c007f03b7001fc1c1405c1) (ReplayFast.packedGroup 3 0x4f81c18013e014e004f82ec8013e0b3a004f810d8013e0222023c801fc15f4007f075b001fc1d74007f0343001fc10ac007f02f7001fc0ba4007f03b501c6400ee0b5a003b838f800ee0f46003b82d3800ee0e9e003b83a9800ee0ff2003b807f800ee0b3a003b82ed800ee017a003b81da800ee06e2003b8191800ee0dd6085c800ec1694003b01c7000ec0654003b0219000ec1f5c003b028d013d4001e0bce000780008001e001a000780018001e0ba2000782df8001e0b620007839a8001e1062000782d68001e0b56000782b98001e0ea2000783a78001e0eb2000780128001e0b4e000780f18001e000e001d8257800760b26001d800e800ee1076003b80ad800ee040a003b8154800ee0fae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f83b4800fe0ece003f81f3800fe0b5a003f838f800fe03c6003f82b9800fe0eca003f83b1800fe0eb2003f83ab800fe0bd6003f82a4800fe0a16003f82f4800fe0b32003f8266800fe003a003f82f1800fe0076003f8151800fe055a003f8044800fe0aca003f801f8013e06be004f820d8013e0b96004f80cd8013e005e004f82ed8013e06e2) (ReplayFast.packedGroup 1 0x3f82d5800fe0ba2003f82f0800fe006a003f82e7800fe00b2003f82df800fe0b62003f83d1800fe0e6a))))
def a21 : List (Nat × Nat) := [(0,0x1b6079832010004801f00ec04001f), (3,0x2000f3070032010004801f00ec04001f), (4,0x4001e60dc06402ec0f8048), (6,0x3821b7), (14,0x8003e81e80e206102f0134078020), (24,0x7382000f306c03200f0048), (29,0x1b70bf03cc1900c1054827813008003f81f40f407102f012007c016), (31,0xdb84041e60dc06c032013408003f81f40f4078030812008003e01e008003e01c), (38,0xbc03e010007903a015c070017)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3f83ab800fe0bc6003f826d800fe032a003f80fb800fe0b22003f8285800fe0b32003f8266800fe0482003f8113800fe0f9205da8017c0004005f05ab0017c179c005f01e30017c15cc005f05bf0017c00ec005f083b0017c056c005f05ad0017c0aa4005f01af0017c0814005f07a50017c169c005f00070017c000c005f05d10017c16c4005f07350017c20c4005f07650017c1d8c005f05a50017c09a4005f07f90017c1fac005f05530017c1554005f00510017c0944005f04cf0017c1424005f056f0017c142c005f05910017c03e4005f01fb0017c07dc005f07050017c05d4005f017b0017c0d04005f05e30017c0274005f02ef0017c176c005f002f02e5400ee0bce003b80f1800ee000e003b8001800ee0ba2003b8000800ee0b7e003b82d8800ee0e6a003b82d5800ee0ae6003b83b3800ee0ec6003b82f0800ee007e003b82b7800ee0666003b801d8015e0bda005784128015e0a86005782888015e0bd6005782f48015e0d02005781288015e00ae005b80278016e0b9e005b802c8016e036a005b80468016e012a005b81318016e00d6005b833b81eca00af059b002bc17a400af05ad002bc178400af071f002bc1e8c00af05d1002bc16fc00af05b1002bc1cd400af05ab002bc1d6c00af0757002bc178c00af04db002bc065400af0057002dc173c00b701b5042d4015e0ed2005783b18015e06b6005783828015e067e005782158015e0722071c801dc000c007705d1001dc0004007705bf001dc16c40077003f001dc0ccc0077056f001dc16b4007705e1001dc1c7c007707a3001dc179c007701e3001dc169c00770007001dc1cd4007705ab001dc15cc007705a5001dc1a4c00770269001dc00ec00af05eb002bc156400af0251002bc0f3400af0299002bc10ac00af02a3002bc0d6c00af008d002bc01640b9d003b82d6800ee0e3e003b82f3800ee03c6003b82d5800ee0ba2003b82b9800ee0eca003b83b1800ee0eb2003b83ab800ee0b46003b82a4800ee0bd2003b800e800ee0bc6003b8027800ee0b9e003b807c800ee00b2003b8285800ee011a003b82cc800ee0546003b801d81332009f05ad0027c1c7c009f05bf0027c16c4009f07350027c1da4009f07630027c1d4c009f07570027c1d74009f056d0027c0d6c009f07050027c0cfc009f071d0027c0bdc009f02f30027c15dc009f078b0027c0dbc009f031f0027c0b640f75003f82f0800fe0bce003f80f1800fe000e003f8000800fe0b56003f8001800fe0ba2003f83b3800fe006a003f82e7800fe00b2003f801f8013e0bda004f84128013e0a86004f82f58013e0bd2004f80da8013e04a2004f84138013e10b6004f80cd8013e032a004f82e58013e0bc6004f81af801e2007f0001001fc16ac007f0003001fc1744007f05e1001fc00d4007f05cf001fc19fc007f00f9001fc179c007f01e3001fc169c007f0007001fc1a4c007f0269001fc00fc009f05a30027c06d4009f02510027c1b24009f02990027c0abc04b9) (ReplayFast.packedGroup 4 0x3f82d5800fe0d02003f8001800fe0ba2003f82b9800fe0baa003f82e6800fe0b42003f801a800fe0b9e003f802c800fe036a003f801f8016e03fe005b81018016e104e005b84118016e00d6005b80468016e0112005b84098016e04a6005b832b8016e00e2005b83208016e0d3a005b80d08083a007f05e7001fc1744007f01f7001fc01e4007f019b001fc0d7c0b95003b80e3800ee032a003b810c800ee0fae003b8146809da005f00070017c179c005f00030017c1744005f00010017c16fc005f05b10017c1cd4005f08310017c16b4005f05ab0017c15cc005f07690017c1d9c005f07630017c169c005f01e30017c00ec005f07a50017c1a34005f083b0017c19ec005f01570017c056c005f015f0017c0814005f02490017c0aa4005f01af0017c1594005f002f001fc17b4007f0511001fc1384007f059b001fc17a4007f0551001fc1424007f003f002dc135c00b705d9002dc043c00b7005b0031c1c7400c700570031c15dc00c7056f0031c036c00c7012f00284016e0bb2005b80018016e0ba2005b82b98016e0baa005b82e68016e0b42005b82b48016e0e0a005b82e78016e00b2005b80358016e035a005b80468016e1026005b80368016e0362005b834e8016e00e2005b80968016e0342005b805a8036200af0769002bc1d8c00af071d002bc0d0400af0577002bc158c01a9003f8418800fe0a12003f82d1800fe0bd2003f82cd800fe0bce003f83b2800fe0ec6003f83ad800fe0eb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b5002dc023400b70095002dc080c00b70263002dc208c00b701f7002dc096c00b7055f002dc163c00b7019b002dc084400b705cb002dc175c00b7035f002dc0bbc00b703c9042a400fe0bce003f8003800fe005e003f82f7800fe0a5a003f829b800fe0bd2003f82f6800fe0a66003f82f5800fe0d92003f8349800fe0076003f82f1800fe0002) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x537001fc17a4007f05e7001fc16fc007f05b1001fc000c007f05d1001fc15cc007f003b001fc178c007f003f002cc15bc00b30333002cc013c00b305cf002cc016400b7) (ReplayFast.packedGroup 0 0x1fc0004007f05ab001fc1a04007f))))))
def a22 : List (Nat × Nat) := [(23,0x3cc1c00dc06402000fe04801f00ec04001f), (29,0x1f808003e81d00e206102f0134078020), (31,0x8083fc1f80f807983801b80c806082000fa07903a017809003e01e00ec04001f), (39,0x1b7079837019a0c104e826411401c), (43,0x2580f306e02f01700ac04e826812806c01e00c005a01c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1083 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1083 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1083 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 1, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1083 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<193) : outRef i%2≠0 → outRef i/2<1083 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<193 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<193 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<193 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<193 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<193 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<193 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<193 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<193 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<193 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<193 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<193 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<193 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<193 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<193 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<193 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<193 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 59, newAt (1024+i.val)<193 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1083) : newAt i<193 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<5946 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<5946 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<5946 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 1, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<5946 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<193) : outRef i%2=0 → outRef i/2<5946 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.H1 := by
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
