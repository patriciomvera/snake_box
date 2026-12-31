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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x21a430c15142fb19b030114f474d0c1c30615045400be066919a030014ed45f06144070630188061c3e704f413815c811515cc11302783e302880a01060055109407c106430a04ac09d02680cd05700be06e81ad06a41a801c4108002c170059015f057802903f400300100c6007c065 else 0x29bc77a1dd07721ea87591d407532ea4758297cb111584923159856424e857d15f057f102c40c217841021e442b2a34319244431027303132430316296831524389ca53a1495064c85a065c196065486f06fc9312108147050c14405d017724cc11f24b00aa21040ac02b80ad2130873) else (if page < 3 then 0x19f4d7e1a0067a360467c37f067e38a959a138c554154455037e4e08564955651593e74ed029f0c943220c84d7b0c9032336e832035dd54736ecdb7068019f07601d7370c1d60754dbc36e55463608152054417d50393b23268c9854d552854714fc53b14cc526548751994351dc0771 else 0x29b4dc83a6ceb6575955c26109d727589dc361c9d83a349da3614eb456793b923188c82480e8a2478e983a5d5c0567557a55693b8552d520540d49f523546c1e7879a1e60de737a4e1a5670d891c187611d8cdbe1d94dc01d987603704762382cdbd1d90e2c36fd59b353461a186c67b)) else (if page < 6 then (if page < 5 then 0x57e15f3575155255055265298bde2f68bd82f5d5f757c95d3554554054cd49151c4bc72f10bc32f095a33898bb02ec8baf2ec4bb357c55d2554153f52914702ce4b382cd0e20557cade2c84b1e2c80b223840e9e574554f541d4a3523d46f3778a7b29d4a7a29e0ea729a0a6a29b0a67 else 0x14b91004481113104cfbc3ee91143ee43ee0b982e70ba02eb0ba8fd7420506b41fcfb63ed101a41c906e41b4faf40550504115042055504e3e2d04340fd03e3e1cf86404500c03e8fe43f80f803df4f7c3ea4fa5314cc54315ce7e3154c583170e813bccc563164e823178ef53cad5f9) else (if page < 7 then 0x24a102b40a5203240890924109054714ff6475c8622190fc53f0d1d421187a21e8516842910a344cd132427917a42990a544d509f45911634289131461c7381ce47431d0874041dd07b447511c447c657196065e196c6591969104453d14b15b1020453101f44fc52a14ac53914b0533 else (if page < 8 then 0x35cd05d41712bc4ae92b94add02f328d1933108c48310cc6e31c8c7431d8c7731b5199490cbdf2f81180460d17d461917f49791824528bb62ee910f2c28b062c0924642e90af42d121c42cd1ed42b50b748b50b642b921947ad22b294508542211de271c9c226fc9c0415920624a4926 else 0x4e08ea53a8120139f0e7639e4e7839dd1a4469d32446a51a54d191aa46993474d153603918e4a4635192463131b4d64e3938d0e3838d517145dd1704c2534838511494ca0de443150c2430530343110c34c550c04c012ff41a4dad36c4db036bcdcd3730ddb3760dd73768dd935c0d74)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x1554439100c327076418404a40eb3dbcf6e3db4f6c3dacf6a4a7d2a04a8d3674a852a44da12a64da93964a892a54da52a74dad3974aa136c4e613a13d98f633d88f5f3d54f533d48f4f3ca4f283c9cf243bb4eeb493d24b49413923b20ec948e92404c8538e3afcebc489522448a9310 else 0x5db16075da80f9580c05f3424d0433e8cee3398cdd3348bff2b24a1126008d1205c6fb18604ee0ee82ae314560057f131236d92aa320d29c31412764960b0c3dd0f693d5cf2c3c24efb3b48ec73abce843950e433894df33620d432fc8b472a68a6e24fc92121f88591f007671a04589) else (if page < 12 then 0x15249162c40b0e0fb040221603fb2d103fd2a888522a7484b0fe80340fd03f20464109041408001c806d01ac068019003b00d4031009c025008801b00a00193a556bc3a1d7cf5aace285a88e065a70df65eed7b65a14d125e957a05e6d7965e4578c5e1d6321f0d77e5de57745840331 else 0x44191094735108473126b3e591c43e44f9043fd026406d018403cfc03ef8fb53eb4fab3ea0f973e48f8e3e30f893e10f823dfcfae3e14e013a44e003a4000124ec93e24f087d3a648553280c9f3a247c21610e2d1614e2b3830e093270c9b37e032f37dc0f60048ba519cc9ce2e8cb41)) else (if page < 15 then (if page < 14 then 0x29dcb36231c0f848d8a700518c780fd52900bc0bac1dbc12e42756c13dd40064884a7157ec9222f7432d1df03302f4d5fa5ea92564e6d39a4e651c04e2d37d4dd10f74d593434cdcd2b3de4c7f45b522045a928645b121f49e516b49e114047dd13a49b513e47d925b44f51f549690fa else 0xfa118819c855e57f811042e0b2e028cb2a0bd0c7a1e24b1a10285881d2c9cf40291f8295c84317189c13914ddc0c6c3ea43ecf782e98ba747c40530f942ec3dd813a12103eb29cc9d029e479d14d0c4014b4c4c2174a5004c91653d2cf4914bc530050485b1cf4b302cdc7c11e64bdb) else (if page < 16 then 0x1e442ee1dac224340cb053d20778337018f34201903e7d0660528fa226045762c4d18931a50f92b192d73408848029527546509684aad2fe40d529b49fc5351594c8814fd0ac029c13b01e0bd410110673744c473f3cbc01da476831e46711dd477605203030f90aa41e2c78f1db8795 else (if page < 17 then 0x168478216786540664427401c1bd06f11953d785a0167c60d194c7861de47832e846511d5ccfe1d5865f199875d0ca0b311574559444085f1e00a8c2cc818a156cf652d000bd157c55633644381e103084a78bc50bc8f640a8ccfd2b1c7853d701fa340466b19dc5580588a613124792 else 0x5f947871d185d519547881d1ccf957f474810cc6611dfc6642ea0652274cb3f299078133e1130)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x762d0859f0b3a15702ac05570a78019e007c059887010cc2138424081200221fc832a06520ca018c008d81950c240014308060a0c1017f82f501570bcc1770017801d005a000c2240438081c0cc019203220628003c145027804a8057802d814a029004e0050009c0128024807e806e00de0070013800d else 0x115a5320a6114b2274c4e309c31378043602c484810880332010c793001b1e403c40787016b01da035c09980611dac3b5000380631d5c01a474a0e9200ba085408c806d011a00c407c810d01c233b00dd810b014a335807a81af006a06fc0058cca0072330065f00f30132090c6530ca41944011c06c8c1a) else (if page < 3 then 0x3d947b20f5e1eb83d6c0214f481e4000a26e80db41b5800966840d070017003200540509a063404680001980ad33e467c00b28049012a0084cdc18d200d6019cc49006531140154bc500d300a65da0004800100265d400af97362d0001640cd81132cfc02f4b32166200ae0094b1b1626006e5828066808b else 0x12fe00714b5c955929e251c4a14055527f24ce4998017c011a35c46ac8ca91942312029e8b9006fa278010e89810cc2196432085c90b1007f419800a40c7a06a40248038fd6023b008a00acfa21f3e))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3300ea03a80ea03a80ea03a80e8000c05c027c062027809c0190068037805f003408e021c09a025c0b703a80ea02cc0a401080c301c80ea03a80ea00fc04b020c04f02a405a007401b03080ca000408603740a200d801c01c00af02c00ae024c02f0048000013409501940260068094 else 0x3a800503a805903a805101200ea03a806b03a80ea03a80ea03a805703540ea03a804101a80ea02600ea00dc08103a80ea03a80ea03a80ea03a808a03a80ea03a80ea00d407603a80a803a80ea03a805303a80ad03a80ea03a804703a80a303a80ea03a805b02000ea034c0ba03a80ea) else (if page < 3 then 0x3a80ea03a80ea03a80ea03a80ea03a80ea01b00ea03a80a503a80ea02440ea03a80ea00800e203a80ea035c0ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea01a40ea03a80ea03a80ea03a80ea03a80ea03a80ea00a405d03a80ea02300ea03a805801500ea03a80ea03a80ea else 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea01380ea01540ea03a80ea03a80ea01400ea03a80ea03a80ea03a80ea03a80ea023407303a802803a80ea03240ea03a80ea03a80ea03a80ea)) else (if page < 6 then (if page < 5 then 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea01180ea03a80ea03100ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea01dc0ea03a805e03a80ea03a80ea03a80ea03a80ea03a80ea else 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea) else (if page < 7 then 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea else (if page < 8 then 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea else 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea else 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea) else (if page < 12 then 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea else 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea)) else (if page < 15 then (if page < 14 then 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea else 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea) else (if page < 16 then 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea else (if page < 17 then 0x3a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea else 0x3a807f03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea03a80ea)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xdc05e029013e102080840238408202100cc101080640238408202100ec101080740230404201d00ce1020808403f8404201f008c1010807c0238404201f00cc1010807c0330807c032011c202100f80760808403e01d8403e01d008c201f00e80663e1198f027807c02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00e8f02780bc03e00f806802c00e8e02700b803c01000740340148e02700b803c010007403400c8e02700b803c010007402800cba02100e806fb00f806c0176c07601d00df601d00d802e3009801c008003201600a00223009802c00e004001900b00523009802c00e004001900b00223009802c00e004001900a0022100f806402f1604b015806c01e00b804800d5c06e01f00bee01900b801f700f806402f04062021008c40120050018008002200e006440120050018008002200e004440120050018008002200c0045101880440134402200f006c401e00d004cf017807c01f3c05e011007cf00f804401f7807c02200f9e011007801e7804401e00b86023009802c00e00340140049a02d00e8036680b402200d9a01d0088036d00e804401bd008803400bd00880340170804401200300100048018009080440120050010004801800948064022009c8044012005c8044012007,0xf540f270ef90ecb0e9d0e6f0e410e130de50db70d890d5b0d2d0d000cd20ca40c770c4a0c340bd00b6c0b080aa40a4009dc0978091408e608b9088b085e07fa0796073206ce06a1063d060f05e205b50587052304bf045b042d03ff03d303a503770349031c02ee02c0025c022e020001d201a50179014d00e900850058002c0000) else (0x140060020008203e01e00e006140060020008203e01e00e004140060020008203e01e00c004140060020008203c01c00c0041820410188087f80fc07601ffc07602f00ffe03b01b807ff810407e03b8203f01d807e080fc07602f8203f01d80de740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006a740ba03d00f807803b015006aec0f603b015dd80ec05601bf603b015806fd80ec06601b9b01d807c03801b80c804c0169b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016b703b80dc04f6e037013805e040e2041018f102080c4023c4082031014c101880a4023c4082031016c101880b40230406202d014f101880bc023c4082031017c101880bc0230406202f014c101880bc05b2f096cbc23f2e05700f806002f015009801d2e05701b807c03001780a804d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801dbc05e02b013de02b013803f780c405e02b9602b00d803c01800b40540249602b00d803c01800b405400c9602b00d803c01680a804800c9602b00d803c01800b404800cda02d0128037680b405600dd603b01780afb01780ac017d80bc05a02b9402a007003001480980480089402a00d003801800a404c0249402a00d003801480980480089402a00d003801800a404c0089402a00d003801800a4048008d20310148097380dc05e027,0x10cd106910050fa10f3d0f0e0ee00eb30e860e580e2a0dfc0dce0d6a0d060ca20c3e0c0f0be00bb20b840b200abc0a5809f409c5099609670939090b08dd08af08810853082507f707c9079b076d0757074106dd0679061505b1054d051f04f204c4046003fc03980334030602d802aa027d025001ec0188012400c0005c002e0000)) else (if page < 3 then (0xfa05d02a8077e81740aa04dfa06102e80770817409a01dfa06102e8137081740aa01dfa06102e8157081740b601dfa06102e816eb2153ac03600f005902b0150090018f206102c8067c81640aa019c205902a8067c81840b2055f206102c815ea6151a98516a6117a98426a6103a803400e00510270130090010e206102880478814409a011c20510268047881840a204de205102780470814409e011e2061028813e8813c09a011c205102781369e141e206f028813f0817c0a204fa703380dc05e028013c09400ea703380dc05e028013c08c00ecf037813c01f9e05f027803f3c0de05f027ef02f813c01f9e051027803f3c0de051027e7817c0a204fa68507e81b40ba04da603300d805c028013409400ca603300d805c028013408800cda04d02280369610da5840f140ca04d022e2815409a045a084ee82137a084d68212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020,0xb580b2a0afc0ace0aa00a720a440a1609e809ba09a40940091208e408b60888085a0844082e0818080207ec0788075a072c06fe06d006a206740646061805ea05d405a60578051404b004810452042303f503c6039703680352032402c0025c022e0218020201d301a4018e01780162014c01360120010a00f400de00c800640000) else (0x3f81c40de02ffe071037813ff81c40de067fe07103781aeda163b68516d80ec03801b40d406402600b3e81b409a02de206d02680b7e81c40da02dfa0710368137881b40ca02dfa0710368197881b40d602de206d0358137e81c40da06bb4854ed2103b403a00e00690330190090028b403a00f00690330190090028f207103480a7c81c40d2065e206903380a7c81c40d2067e206f034819ec615db1854ec614bb18516c6103b08506c2135b084bec211fb08476c2119b0038010006102f01700b0020b0038010006102f01600a0020b0038010006102e01600a0020c205f02c81470817c0ba051c205f02e8166be153af03780fc06002f81680ac04eaf03780c005f02d015809c01efe05f027807ff817c0ae01ffe05f02b813ff817c0b601ffe05f02d813ff81840be01fc205f027807ff81840be04fc205f02b807ff81840be057c205f02b813f0817c0b601ffe06102f816f0817c0b604fae854eb80dc03e01800ba05a02a0132b80dc03001740b40540260072b80dc03e01740b40540260073e817409a01d,0xc3a0c0c0bde0bb00b820b6c0b560af20ac40a960a680a3a0a0c09de09b009820954093e092808c408600832080407d607a8077a0764074e07380722070c06f606e006ca06b4069e0688062405c0055c052e050004d204bc045803f403c60398036a033c030e02e002b202840256022801fa01cc019e0170015a00f60092002e0000))) else (if page < 6 then (if page < 5 then (0xbf85e6fe171bf8586fe141bf84eefe135bf847efc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa179be85c6fa161be8506fa13bbe84defa11dbe8466f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f2f6153bd03e80fc07c03d81c80d405afe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfe07d03d80eef2171bc8586f2141bc84eef211fbc8466f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40e806802c00e3c81dc0d2059bb8516ec0f603f01dc0e406602b00dbf81dc0ce037f207702b80dfc81dc0ce037fe07903b80dff81e40ee057fe07903b819ee2161b88506e212fb8847ee211db88466e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3881bc0da069fe06f02780bff81bc0ce02ffe06f03580bf881bc09e02f,0xc940c7e0c680c520c3c0c260c100bfa0b960b320ace0a6a0a540a3e0a280a1209fc09e609d009ba095608f2088e082a081407b007820754072606f806ca06b4069e06880672065c064605e2057e051a04ec04d604720444041603e803ba038c035e03480332031c030602f002da0276021201ae014a00e600b8008a005c002e0000) else (0x1b00b8050026412808800c6c8284132095bf05b827c12f4209f04c825f5813c09804b824810c016b704f825c10f6e09904b821edc13e09904bcf826412e087d404e026012a0920420052c01400910470230110010d0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488238110010910478234113be0cf04f823e8413e091047e782bc13e08fcf057823c10f9e09f047821f3c13e08f045e782bc12208fcf04f824411f5e09f048823e7c12208f043cf824411e08bdd066827411ba20cd0488236c415a091046e602b012008d04502100199a0ad04e82373413a08d042e682b412208dcd04e824411b5a09d0488236b412208d042ce824411a085cd04e82341173a091046822f2815409a047023011600ab10548244113520990488226a4132089042d4824411208599048822410b52099044821e64122089043c081c40c20418103c8184083020790388106040f2071030c081f40c20418103e81c40830207d03c8106040fa079030c081f40f20718103f81840830207f0388106040fe079030c081fc0fa0418103f81f40e30207f03e81e6fe17d,0xd2d0cd70ca80c790c4a0bf40bc50b960b670b380ae20a8c0a3609e0098a0934090508d608a708780849081a07eb07bc078d075e072f070006d106a20673061d05ee05bf059005610532050304d404a50476042003f103c2039303640335030602d702a80279024a021b01ec01bd018e015f0130010100d200a30074004500160000)) else (if page < 7 then (0x1d40ba05702ac14408a0155d82bc15608bbb05682ac117760af05682aee01600a90530290110028e805c02c01520a605200a3a01700a90530290110028e805c02c01520a404400a3a41620a9052d882a414a089e905882a414fcc0ae054029c1440860137302d815c0a7051021804d6e0af053821edc1520a7043db82bc1520a7e405602a014a0a20420093801800a104f0260120020e006002841380980480083841820a104ef0828413a091c10508274123c20a104e82670414209d04cd08274132091e1060828413fc20a104f82470414209f048f0828413e099a104f8264123c20a104f82770414209f04ed0827c13a091a104f8274133fe0df05f827ef814009f04d025811c01ede050027c134096047007b7817c0a004f826812c01ede05f028013e09a047007b7817c0a004f825811c01ebf04f825c11fbe09f04d823f7c13e09b04bdf827c136097df050827c12f780a004e826812808c00e6e028013a09a04a0230039b80bc050027413409400e6e02f014009d04d0230039b80bc04e826812808c00e6e02f014009d04a0230039ba0a104e82577414209d04dd0827c13a09bda05d0270136092045006aec13a09b045dd827c13a09b9f04e826c117f20d905c8266e014009904b0250110018d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018,0xfdd0f870f580f290efa0ea40e4e0df80da20d730d440d150cbf0c690c3a0c0b0bdc0b860b300ada0aab0a7c0a4d0a1e09ef09c0099109620933090408d508a608770848081907ea0794073e06e80692063c060d05de05af0580055104fb04a5044f03f903a3034d031e02ef02c0026a023b020c01dd01ae0158010200ac00560000) else (if page < 8 then (0x3b01b80d0066831011804ced066831411bba0cd0628237b41ba0cd062f6834419a0c5dd068833418bba0cd06583173c19a0cb045e6831410a04580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e01400408003041780b805802800810106082840830106082c40830106082e40830106082f40830106082fc083820bf05081070417e0b1050e082fc17a0b1c005f82e816c0ae04f00fbf817e0ba05b02b813c03eff05f82bc13ffe0bf05b827efc16e0af04fff830417e09fc105f82bc13ffe0c105f82df0417e0b704ffd02f81780bb05902a8135760ab04d80eef41760ab01dfb02f81700b7059029812dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b4041e20c1058f88304162091c105882a4123e20b10568247c41820b1056e082c415a091f105882b4153620ad0548247c41620af048f883041620afc105882bc123620af0548247041620af056d882bc15a0a9c105f82c415fdc0be05802bc15408e0177782bc14e08fef05782ac11fde0b1057829fb01780b005682a814802cec05e02c015a0aa04600b3b01780ad055029011802cec05e02c015a0a404600b3b415a0ab046f682c415a0abea05d02b81580ab05100aba815c0ac055828811402a,0xeae0e580e290dfa0dcb0d9c0d6d0d3e0d0f0ce00c890c330bdc0b850b550b250af50ac50a950a660a370a0809b2095c092d08fe08cf08a008710842081307bd078e075f070906b3065d060705d705a80579054a051b04ec04bd048e045f0430040103d203a30374034502ef02c002910262020c01b60160010a00db00ac00560000) else (0x2020f907883a7e01e00e90730390190068f007483981c80c805401a3e41e20e9054c001c20de06e03601a0060e106f03701b00d00500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c10107083441430107083641430107083641a3010708374143c20dd06c8286020e106e8366020e106f8287841be0d9050c041c20df06cf0837c1ba0d98083fc1c20dfe006f83681ac0ce04f017bf81c00df06d035813c05eff06f833c13ffe0e106f827f841be0cf04fff83841be0cf8083f41c20ddfc07003741b40d40660173801ba0da06a033013805cfc07003741b40d404e0173f01ba0da06a033013805cfd06e833413bfa0e106e8277841ba0cd04efe83841ba0cd8083e41c20d9f806c83581a80c804c0163e41c20d904cc041e20e1068f803801a20ce06603200a1e20e10688247c41a20cd048f0834419a091f1070834419be20d10678247841a20cf048f883841a20cfd10678334123e20d10678337841a20cf066f703781a00cf065031811dbc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777037819e0ca063023809dde0cf047813f7c19e08f027f7837c19e04fef067832c09fbe0cf065813fbc1a20cf027ef834419e04fdc06803341940c40460133b01b80d0066832811804c,0xf2a0efa0ea40e4e0e1f0dc80d720d1b0cc40c6d0c3d0c0d0bdd0bad0b7e0b4e0b1e0aef0abf0a900a600a0a09b409850956092708f808c80872081c07c607700741071206e306b40684062e05ff05cf0579054a051b04ec04bd048e045f0430040103d203a3034d02f702a1024b01f501c6019701680139010a00db00ac00560000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x1320199700bca8056440231e00f8d006c5802e240130107f03f01f00f00700202020fe07e03e01e00c00404041fc0fc07c03801800808083f81f80f007003001010107f03e01e00e00600202020fc07c03c01c00c00404041e20e1060c041f20e1060c041f20f1060c041f20f1070c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9060c041fa0f9070c041fa0f9078c041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fbfc1f40f6077037817c07e8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e7e83e81e80ec06e02f00f90007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f107703b01a00b00384001e20ec07403401600708083c41da0b1f107683a41630107883bc1630107f83c41dfe00ef075039819c0ae0377f03bc1d40e606702b80ddfe0ef06782bffc1e20ef057ff83c41de0cf8083f41e20edfc07803b41d40e405601b3c01da0ea072033015806cfd076833415be20ed06682b7f41e20ed056fe83c41da0cd,0xec10eac0e970e820e6d0e580e430e2e0e190dc20d6b0d140cbd0c660c0f0bdf0baf0b7f0b4f0b1f0aef0abf0a8f0a5f0a2f09ff09cf099f096f093f090f08df08af087f084f07f807a1074a06f4069d064605ef0599054204eb0494043e03e7039003600331030102d1027b022501f601c701980168011200bc008d005e002f0000) else (0x2b3154ea9082ea914fe0a045002a9f081e06043001bf81e60c803f0123f01e60c803e0123e01e60c803c0123cc1e00c80380123cc1c00c80300123cc19c0c80270123cc1980c80260123cc1900c00240103cc1900b602400dbcc1900ae02400bbcc1900ac02400b3cc1900a802400a3cc190048011f9832013c04800f79832013804800e79832013004800c798320090013f30640240090010cf062830409e045020f10383ba0dbf3c19dcf027714189c5022704181c10206ec175b705b6dc06d01040ff81fff40fbf2079f3039f881c7bc0dfda06de9034f081877c0bfba05dd902ce881473409b9604bbf01fdc80e6c40635e02fab015d480a69c04f4a025a1010cf807e7403b3601b,0x84e0836081e080607e207ca07a6076a072e06f206b6067a063e060205c6058a054e051204d604a7046b042f03f303c40388033f0329031302fd02e702d102bb02a5028f02790263024d02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 12 then (0x4101c8066080e4053e40720378203901bcd00e803c01c00c8048014ea015ea0259402bd4073c8057a80cf3012f6037019da029012d500e8057a015002d500c8057a01900acb00d802f600f005cb006802e700b801ee00f003c7004801e7004801ee009003f802400f1404a0058a015002c500680162802400b2802400b500480174012005b002f002ccc0e603371a3828996640720193821bc7781b6c4b72d03680b5b68d8a2579581ac056d886af12aca80d402a6ae34de9a343e8633889264806401232d191f2318cf19187f0f182f0517defb178ef1173ee716e44471102880456e0b4b690b23640afb5f0ace213848124012,0x79f077e075d073c071b06c406b0069c068906750662064e063b061b05fb05da05bb059a057b055a053b051a04fa04db04ba049a047b045d043c041b03fa03d903b9039a037c036b035b0337031202ee02d602b1028d02680244021f01fb01e301cb01a60182016a0152013a0122010a00f200da00b5009100790061004900240000) else (0x29412b7a095bd052dc8256e414b7a0b9ad0528216b41520a59d04a82166412a0859d04c82572c13608bab047822e6c11e08b9b046822f1c12e087a704b821e9c11e087c7044821e9c11208797044821f1414a085c504a82171411a085a504682165411a085c50448216941120859504482162c10f16085fa07502afd03a8197c81d40abe40ea065fa07903aeb02580afd81ac057b40d602bee067013f7034819f2811404bb40ca045d2065022ed0348196c407203501980c8022b604b00dfb02f816ee816c037ec0ba05bee05f02bf702c815ee815408b640aa045ba05902ad480e405a02b01500255c0ab4a06501a80b404c025802a8806402a01300900450027d01e80efd01d8077d01d80b6080f4077e4082039,0x8a60891087c08670852083d0828080607e407c207a0077e075c073a071806f606d406b20690066e064c062a060805e605c405a20580055e053c051a050504f004cf04ae048d046c044b042a040903e803c703a6038503640343032202d802b70296027502540233021201f101d001af0165015100fa00a300820062004200210000))) else (if page < 15 then (if page < 14 then (0xb802000e206c03401400617804001e40ec06802c00e2d007003481980c80480145280de05a027012c015b705f82bee008003881b80d804f02680c25803c01d80c005e02d0148033760c1020dd02000f404101f00f0076030010006802bb706082ffb419a0c5058028012208e0086082ec08203bfe04001fc0f406e02f010407c03c01c00c0041fc0cf060024010007f03d014009e04101f00e00600200088032a414009904b0250123c6c4cf44092045021810902011004801400600273817a0adb803c019e08003881b00be04f01871036d2f07e02b010007d03d01b007803001680aafc0fe04001fc0f406903380fafc0fe03f81f40e407103301900bc05a02a00f8076037011004be01c008003c81d00d006102f01600a00380105480fa07903901840ba05902a004afc0fe04001fc0ec071030813c07dce0e006db38196fcc167f60f3f7079fa83cfcc147e60ebf3073f98397cc127e60dbf306bf98357a81b40ce0658228095c80d4066032018a084e406a032018a0840227e82f413bfa0bd056de82b413bfa0c105ee082f413b820bd056fe82f41777a0bb04ee082f4177f20b904cfc82e4153720a904cfc8304173820b904ce082e4153f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094,0xea40e4d0df60d9f0d550d320cce0c6a0c470bbd0b9a0b370b080a7109a6095d0945090908bf089c082b0815078a0726065a05c3055204e104be04a60491047c04670452043d0428041303fe03e903d403bf03aa0361031802cf02ad028b026902470225020301e101bf019d017b01590137011500f300d100af008d006b00490000) else (0x11c04e01f40b603c01d808003a014db82fc13f7c04001f40e805b01e00ec03b1e02c815c07c02000f806b9e1b78e02700b803c010007402800b8003841820be05e02e015e091db030416e0378c02600b002000c8058011c20c105f02dc1600378002080f8078038016808003a01a00a00479e0c1020fe038010007d03d01d00c205c02c0140078020c105b810406f1e02f016c07c03b010007c02dbb03d806ec0080030817009e04d010007ef80fc04001f40e806102680f005bd40da066032c115ce05c82a6e008003881b00c204f01800be5807103600f007602f0168093b01b80bc05d82c015a09d04600ec05801cec06082b415208c0166dc2fc0fe04001fc0fa06e02f6dc19e04fc004001c40d8068026810407c03c01c00477617c08e027010007d03c813404001d00a7a03041760b705202533c15e0a2049023c1097e07f01fc0fa07602f010407c03bbf03f80fe076037016c09e03e01dedc1c20c105782a62c05600f006002e0120035e02300f805b826010007903401600700370100064029a00cd05802a41440a0049024411c010bb051027c1360860424700fa06101e008003a0140067403601700b7054828013208801b80a00313403e81e407803701900900297003c81c40dc06803081400617c03e81e80e807103080f005b7004001c40dc06802800c2c008003081780b80500106c030417009d04c822003100070830417c0bb05c0274081c20b804c825812808800c70830417c0bc05c02bc15a040dd85f825c08003f81d80dc03e01800bc04db705782b415208e01747007802000e806802800cdb83e815409f04ec001fa0fa07a03b017607c8003f41f40f406e02ec0f96e0a004e826412c08800c5c028013a09904b02200312c01e00c005a02a01200325c06e01f00c005e02a0136dc1bc09f04d025811c01ebf05e00fe07a03c81d80e806102e80f80717803c81d80e807102c00e2c407f03901bc0c804f0115800f207103081780b00500105f810007f03d01d80bc03e,0x16d91668164515e1158a1574151014ac147c142513dc1352132f12981269120511e2117e110d10d110ae104a0fe60f5c0f130eaf0e8c0e020d770d2e0ce50c740c030bc60b6f0abd0a4009f70993090908a5084107dd0786072f06d90675061f05bc053104e70490045303fc03a5034f02f902a2024b01f40169011200bb00570000)) else (if page < 16 then (0x5801e60c805c01fc0c205e02e0140090020f306803341820b004c824411c010a001c40c204101f00f0052020f306803341900c105802bc09003b00f0043cc1e20cd06403040f8048f305c02dc15e09601b7e83cc1e20dc05d81f2800f3064030010004801f00ec070020f3078832015e04e0246ec2fc11e05b827810007f02f00dc04001f0077983b81bc0c805f01f8091bb0bf047813c08003f81e40c2037010007c01dce0db04041e6085ee05d82c015e0a60477983b81bc0cc064030015e090047813809004101e00e006000ce606b032018e086db83cc1e20cf06683201780af02400b376141079832017c0bc05782000fa07902400f006e03201800a403e01bfe07e03cc19008003c817809a04802080ec06f0107e03e01be0cf060027e020f306082901280418003cc1e20ee06803301900c10580290129e60c806082bc12c04801b7c03cc1c00d90644001e60ec06402f00f8048f306282b01500a501246013005802080e003a0190047381f20b9fe07e03c01c20de06e03401800a0e003841b80bc05802bc15a09d04880ec059cc0e406b03501980c80638316000fc07083781b40d806a0340199b80b904e8268119b707f82fe000fd07d03e41b80bbd8060827413208800c4e80f403e01e00ec05401adb85100c8054026012008bbb04e01f40f206102e0074033dc0cf05f02bc1520a6048ca02300b705401a007003701800a40400190044700c204d020808003a0190064600700370100064028011003df81fc08003f81e80ec04f01f6002000f207602c010407c03c01c0080032016ee05f02c015e0a604773819e0c1027c001820be05e02dc140040d0058028012208c0446d817603bc005601b008203b01c00c005e02d01200836e0a8034010407803001780a4048020e003040833a05d01fc0b603e01e00ec06401de006002000c205e02e014008203e0180082800c0040010407c0300106dc158080036010407002f01680330016e0ae04f017808203e01e00dc05e02a010007c02318030815c0700370100064029b7019df02c010007c83d817008003e81e80c205e02e00f0041b70a00200082020a0030010004101e00e005e020b0038010006102e015c0a0020,0x191b1890182017bc173216dc1693164a15cc158314eb149513fd13c0137712ac127011f2110c1075101e0fd40f490ef30eb70e600e170db30d900d200c950c320bc10b850b620b180acf0a780a2109bd096708cf086b080707a3070c06c30693063c05f305d0054604c804a5043403aa035302e2023101cd01b7010500c800640000) else (if page < 17 then (0x16008003cc1c00c805e028013408c040017809002000e5002000f3064030010004801f00ec041e60cf06683201800bc050026810007f03d01840bc04f02400f807602000e7983801980c505d028013c09d04280725c0f3066832017c0bc05c02c015c09d037012007c03b018003bfc1e60d806403041700a004e812003e017da05d027813609204573c1e60cd064030413a04800f803e000ff07983841900c105e02e009e04800f803e000ff070837019e0cd0504001fe0f306782f80fd60079838019a0c8060828013408003c81c40bc04801000723010007983c41b80d906683201820a004d012008202000e7983141820ba04f027410a04100e7983141780ba050027813a08500e5f02c008003e81e80c205e0268114078020a003cc19e0cd064030416009d04001c409004101f00f0070020a004041e60cd064030413a08003e01c409004101f00f00417e09d03cc19e0c805f02e81600a904202000fe07d038817809003e01e00ef141780a004e826810a01cbf02000fe07d038813c07c03b00fc001e60e106402f013a07c0244b82000f307883201780b705001fc09e04802000f807601fdc060827413409900e79832009003b010007c03bc00db84001e60e006401f809001fbc04701f00dc04001f00f207603901800b405601e00e004001d00d00500257807c02000f207602e8154071b70bf05e025011e07c03cc19008003f81c40bc04802080f804001f00d4702000f306783201760b704701f009003c0100074035b707982e015e0a904b5e02500f8079832015008003b01c409004101c009a800fd079832018008002400f8076020f306402e016e0a904c81c4090041018de01f008003c81d00be05701c4b823c0b705701b807c03701800bc04001f00d003b6e17808f03e01e60e106402000e807102f012007c038017808003e01a8003fc1e60f1070833c0fdfe0f3070832009004101cc080440120078034014009db85f823c08003f81e80bc03e010007c0351c079832018007f03e817009003e01d808003a01ae004001e60c803f0138091b703b805ee014008003cc1da0e106f03741980c806082f015e07f027012007c03c01050010007102080f80780380100046000f907983601837c03f81f40f407902e00f3cc1a00cf066830415a0a004c8244021fe0f3078837819e0c103f7983c01da0d006603201820ae05002380fe04e0240042000f307803801900bc04e01f0091fe0f3064030412c04801b5002000f306703201820ae03f01f40e204801f00f00410007f83cc1e20c105781fbcc1b00c806082bc15208c02400600210007983341900bc03e0122c00e004001c40c205e026808003be60f1070032018207c0240076f811c03f81f40c203b0100074035e60f1064030415405102400b002200dbf01fc0fa07a038817807c02fe106082f81700ad0548102c00f306402e00c205e02e0140090020,0x20d920271fa91eb71e3a1d6e1ce41c9b1c2a1b921b3b1af11a321973190318931808173c167d158a153414c3145f13a0135713011290119d113910530fa10f570eb20e340db70d530cae0bc80b710b1b0ac40a390994093d091a082707b60779072206a5064f059e052d04d7042503ce035102fa0289022601b5013800d4007e0000) else (0x8083fc1f80f807983801b80c806082000fa07902f012007c03c01d808003ff808003e81d00e206102f0134078020f3070037019008003f812007c03b010007e580f306e02f01700ac04e826812806c01e00c005a01cdb83cc1b80cd060827413208a00e4001f40f4071030817809a03c0104001e60e0064020009003e01d808003fce08003cc1b00c803c0123821b7db03cc19008002400f807602000fde01f008003c81d00ae03800bfc03cc1c20de06e03401900bc050027413401ca004041e60e1064030010004801f00ec041e60e106e832018a0bc05d027813a01cbf02000fe07d037017807c03bdc06282f013a09a0428072e010107e03cc1e00e006c03201800b8040013c09002df306402bc12c04802080e6e008003881a00c204f02080be8010107f83cc1900c0040012007c03b0104001e60d806402e00f0048f30700364190098,0xa30093d08c008360784071306a3062505ce05b8054704e3044c03c1034402e0028a01d80182011e0093003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1110 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6117 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank) i else 0x29108000110000102000000000000000122000000400001005800000180000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6118 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6118 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6118 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6118 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6118 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6118 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6118 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6118 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6118 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6118 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6118 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6118 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6118 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6118 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6118 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6118 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6118 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 22, refAt (1088+i.val)<6118 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1110) : refAt i<6118 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he9_13 : i<832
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
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
    · by_cases he13_15 : i<960
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6118, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1110) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6118, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1110
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x498452801260a1200498280801260f360049802c801260ac20049827e8012610520049806680126108608408012c2264004b005b0012c1e14004b021d0012c070c004b01110012c043c004b010d0012c042c004b01070012c14e4004b05f90012c152c004b06f10012c229c004b05730012c1ef4004b089f0012c15ac004b084f0012c155c004b053d0012c1a64004b07770012c14ec004b06c30012c1b04004b06bf0012c14cc004b01bf0012c15b4004b04e50012c14c4004b07c90012c08e4004b05670012c0094009305230024c0664009304b50024c15a40093052b0024c124c009305610024c02ec0093004900abc140402af083900abc007402af055100abc0aec02af0157015fc1294057f0881015fc19ac057f034f018d4055e0ada015782ab8055e0d320157835c8055e0d6e015782938055e08f6015781088055e0a52015780f68055e0abe015781d381d4a009305610024c14c40093056b0024c155c009306990024c1b14009306c30024c1b04009306bf0024c0f0c0093050f0024c1c34009300ab0024c03340093001d0024c1544009302bb0024c0c74009304fb0024c19ac009305550024c2204009300410024c1294009301b10024c149c0e55002582b3800960eee002583e4800960ada00258301800960a960025837880096109e002582ab800960a7a0025834c800960a760025829c800960a0a00258362800960d8200258024800960a02002581888009600b20025802b8009609fa0025801980096019a002581de800960aaa0025833580096004a015782b08055e003a015782a88055e0576015781a780c6a004b06c50012c155c004b054b0012c14f4004b06990012c1afc004b066b0012c1a04004b05090012c14e4004b05f90012c14ec004b06b50012c1af4004b08430012c0d94004b055d0012c1b7c004b00c70012c0234004b02bf0012c19cc004b031b0012c157c004b034f0012c07b4004b00990012c00940aa1004982b3801260a62004982b6801260bf200498301801260ad600498427801260aae0049834c801260a0a004982ad801260aa600498362801260d8600498360801260d7e00498297801260d7200498357801260d6e004981e1801260a1e0049810c801260cfe0049827d801260cd600498337801260aaa0049844080126006600498020801260f1600498252801260ec60049802c8012600aa004980218012602ca004982938012600920157827b8055e0b96015782788055e0c220157823d8055e02ae0377841880dde0dba037782e180dde0b820377800180dde0d52037782a880dde05760377811d80dde0ac20377801180dde0176037782b480dde0e1e0377821080dde0abe037781ff80dde070a02e6811dc143404770361011dc0e7c06ed021982ab808660d3202198362808660d86021981e1808660432023b81bc808ee0abe023b8061808ee03da08a4811cc14c4047306c3011cc1b04047306bf011cc05dc0473014d011cc07ac04730729011cc06cc04730523011cc147c047304b5011cc12940473052b011cc149c042501bf844c806fe00b601bf83c2806fe04c601bf80e1806fe021601bf8083806fe0a7201bf82fc806fe0c0601bf82a5806fe0de201bf8453806fe0ae601bf83de806fe113e01bf82b5806fe0a7a01bf829d806fe109e01bf82ab806fe0a0a01bf8359806fe0d6201bf824c806fe098a01bf83f5806fe0ade01bf83e8806fe0a4601bf822b806fe0c7201bf83a6806fe0fde01bf82b0806fe042a01bf80df808e60ace0239810c808e60a020239802c808e600ae0239827e808e600660239800e808e60aaa023982a8808e60d0e023981a780c1204330561010cc155c04330699010cc1414043306c5010cc1b0c043303c3010cc0c740433050f010cc0aec0433078d02a8406fe02ee01bf80df808660e52021980a781542042b04fb010ac19ac042b0555010ac00cc042b01690020406fe0a6601bf82ab806fe0d3201bf80bb806fe0eba01bf8129806fe0abe01bf8294806fe075e01bf815c81d4a00b70899002dc229c00b70573002dc1ef400b7089f002dc15ac00b7084f002dc155c00b7054b002dc14f400b70699002dc14ec00b70539002dc156c00b70553002dc1b0c00b706c1002dc14bc00b70565002dc1a0c00b704cd002dc132400b704c3002dc15b400b7056f002dc15c400b705fb002dc18e400b70609002dc22ac00b70523002dc063c00b70195002dc066400b704b5002dc15a400b7052b002dc124c00b70561002dc02f400b708ad002dc159c00b701bf002dc140400b70311002dc228c00b70555002dc00cc00b70169002dc001c00b70153002dc154400b70355002dc0aec00b703eb002dc0c6c00b703b1002dc13ec00b7055d002dc010400b701d7002dc08e40465000780b48001e0066000782fd8001e0a0a0007810a8001e0372000780de8001e043e000783b78001e00820007802d8001e0416000782788001e0b7e000782ef8001e0b960007800e8001e03ae000783088001e02b20006810ac05a4042b0033010ac18e4042b05fb010ac1414042b023b010ac06cc042b0215010cc0864115f021b0457c05cc115f076f0457c0104115f005b0457c0244115f06110457c16fc115f05cb0457c055c0db901bf82b0806fe0c7201bf82b6806fe0ad601bf82ab806fe0d3201bf82ad806fe0aa601bf8362806fe0d8601bf8297806fe10a201bf81e1806fe0aaa01bf8287806fe02d201bf810d806fe048601bf82a8806fe02a601bf800e806fe047601bf80df802aa048703550121c0aec063d023b80d9808ee02e6023b8308808ee0396023b8106808ee0416023b80f3808ee03c2023b80e881892043705fb010dc086c04770243011dc1c34047700cf0383402c60bf600b18058808ee047608af8386822be019e07068456c05dc115b014d0456c07ac115b020d0456c099c04a500bd82b2802f60a2600bd805e822b607d608ad81aa815421157089f0455c229c115705730455c130c115705710455c1824115704c90455c22ac0add) (ReplayFast.packedGroup 3 0x4982a5801260a7a0049834c801260a72004982fc801260f0a00498083801260ade0049810a801260d7e0049811f8012602ae00498340801260a1200498378801260ae6004983de801260d8600498360801260abe0049806180126009201bf8291806fe033201bf83cd806fe096a01bf82b4806fe0926056080abc15bc02af077700abc14ec02af053900abc1d6402af068700abc157402af055500abc075c02af003300abc05a402af004100abc17d40465004982af8012601860049844c801260f0a0049811f80126021e004980868012602160049829c801260bf200498301801260a960049837880126109e004982ab801260a7a0049834c801260a7600498282801260d8a0049835f801260d02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6bf0012c229c004b05730012c016c004b07850012c17e4004b01070012c0874004b023f0012c0094009305710024c12b4009304bf0024c12f4009305290024c15b40093056f0024c0854009301570024c1a040093004900dfc121c037f067100dfc159c037f055d00dfc0534037f00c700dfc075c0dfd0049836280126109e004982ab801261132) (ReplayFast.packedGroup 1 0x12c227c004b056b0012c213c004b05570012c2264004b054b0012c14f4004b06990012c14e4004b06c50012c1b0c004b))))
def a0 : List (Nat × Nat) := [(3,0x1e00e005b826010007d03c81c80e206e03081680ac05002400f807603701800bc04402000f8068032012), (18,0x1e60e006e032010004801f00ec04001f), (88,0x8f82dc0f207403881b80b003e01b80c005e02a), (94,0x3cc1900be05e02e013a071024010006202f), (266,0x8c03cc19009d04a81e40c204801c00dc04001f), (268,0x4b01e60dc06683201800be05d82e016e09a04a01f40e205e024010407c03c01b808003e01c), (269,0xb882dc0f207403881b80b003e01b80c005e02a), (284,0xb805801fe0f907983c01c00be05c02000fc07d038818409a020), (285,0x2e016e0af0548290122088), (289,0x6e03341820bc04e826812201c), (1110,0x3f01e008003e81d00e206e0308134078030)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f82b28057e0d06015f82b68057e017a015f81aa8057e07d6015f81d88057e0756015f82ae8057e0abe015f80eb8057e03da015f80478057e0436021080abc14ec02af068300abc155c02af054b00abc14f402af069900abc1afc02af06b500abc1af402af055500abc0d4402af066b00abc1ee402af032500abc0c1402af074700abc192402af031100abc0bcc0dbd0155844c805560a720155802d805560ade015582fd805560fa2015582b6805560a760155801b805560aca0155834180556004a0155829080556113e015582b5805560a9601558427805560aae015582828055602aa015782b98055e09de015781128055e0882015782b38055e029a015783ff8055e0372015780de8055e04f60157810a8055e04de015783b08055e00b20157827e8055e0066015782aa8055e06a2030480aac016c02ab07d100aac15bc02ab056d00aac226402ab053b00aac00dc02ab056500aac1a0c02ab002500aac148402ab089f00aac152c02ab053900aac213c02ab055700aac141402ab06b300aac1abc02ab04c300aac15c402ab044900aac182402ab063900aac055402af01bd00abc099402af025700abc1d8402af005900abc00cc02af087500abc0d440aa90155829d805560aca01558341805560dda015582b5805560a960155829e805560d320155835f805560d6e0155835e805560e52015580db805560a3a015580a38055602a6015580b4805560ad2015582a8805560aaa015581aa805560cd6015583dc80556103e015581f5805560e8e015583248055606da0155828480d7a00b7056d002dc226400b7053b002dc00dc00b70565002dc1a0c00b706ed002dc009400b70521002dc227c00b7056b002dc213c00b70557002dc152c00b7053d002dc1a6400b706c5002dc1b0c00b704d5002dc132400b70571002dc15cc00b70609002dc066c00b70245002dc016c02ab01bd00aac09ec02ab026500aac20bc02ab080500aac095402ab050100aac158402ab01ed00aac0f0c02ab037902af4016e0a62005b82b68016e0aca005b82b58016e0d82005b835f8016e0d72005b835b8016e0ffe005b80db8016e02a6005b828f8016e0aa2005b82528016e06aa005b82938016e07d6005b81d8811ea006f0025001bc1484006f089f001bc15ac006f0899001bc1ddc006f054b001bc14e4006f0505001bc1aec006f06b3001bc1ac4006f06b9001bc1abc006f0785001bc042c006f01c3001bc09e4006f005b001bc055c006f056f001bc00dc02ab056700aac112402ab075f00aac12fc02ab056900aac15cc02ab019b00aac1fa402ab022500aac1ca402ab045500aac13dc02ab026b00aac147402ab052b00aac105c02ab041500aac1d6c02ab064503f0400de1132003783bb800de113e00378012800de0a42003783c2800de03860037802d800de02ae003782b7800de0a5a00378131800de021600378301800de0a9600378378800de0ad60037829e800de0a760037829c800de109e003782ab800de0a0a003782a9800de0d6600378358800de0a5e0037828d800de0882003782b8800de09d60037831c800de0a6a003783de800de09320037812b800de0fd6003783b0800de04920037806f800de0a460037822b800de00b200378394800de036e003783a6800de083e0037801b8055602c6015583f7805560c22015582b08055602be015583c68055202af056b00abc1b0402af06bf00abc14c402af07c900abc131402af047f00abc15cc02af04a500abc066c02af051f00db4016e1132005b83c28016e043a005b80e18016e0a96005b83788016e004a005b82908016e113e005b82b58016e109e005b82ab8016e0ab6005b82a98016e0d86005b83608016e0a5e005b82b68016e00b6015782738055e0ade015782728055e0a6a015783de8055e0882015782b38055e029a015783af8055e0e52015780d98055e0f02015782b48055e0a46015780c78055e02c60157825a8055e0c22015782958055e0926015780e58055e0ac20157805d8055e0e5e015781068055e03aa015780e88055e03c60624802dc15b400b70899002dc1e1400b701c3002dc009400b70521002dc227c00b7056b002dc1ddc00b7084f002dc155c00b707c9002dc016c02af057100abc110402af04bd00abc159c02af057300abc053402af019b03ff4016e0a62005b82b68016e1132005b83c28016e04c6005b810e8016e0222005b80868016e0216005b829c8016e0bf2005b83018016e0a96005b83788016e004a005b82908016e113e005b82b58016e109e005b82ab8016e0a7a005b834c8016e0a76005b83628016e0d86005b83608016e0d66005b83578016e0a66005b82748016e0892005b829a8016e0f7a005b81648016e00b6015782918055e031e015780ca8055e03320157825a8055e0ad2015782958055e0926015782b08055e0176015780ab806fe0a1e01bf806e806fe01be01bf8047806fe078601bf841c806fe04aa01bf812b806fe0abe01bf818b806fe09ee01bf800e806fe014601bf8294806fe0be601bf81c5806fe0aa201bf8338806fe084201bf82ae806fe05d201bf82788023202af056100abc14cc02af056d00abc154c02af052f00abc02ac02af070d00abc007402af007f00abc020402af055100abc157402af004900abc094c02af021100abc190402af063f00abc149c02af01d900abc077c0c21005b80128016e109e005b82ab8016e0d66005b83578016e0a42005b82998016e0892005b81648016e1132005b83bb8016e0f92005b82988016e0ada005b83c28016e04c6005b80e18016e0216005b83018016e0ad6005b82a58016e0a7a005b834c8016e0a72005b82828016e0aa6005b83608016e0d7e005b82978016e0d72005b835b8016e0e52005b80db8016e02a6005b828f8016e0aa2005b82528016e0a4e005b823d8016e0092005b81298016e04aa005b83208016e0ec2005b81248016e00b2005b83bc8016e0066005b83088016e02da016a8024c14a4009301ed0024c157c009306710024c0e9c0711) (ReplayFast.packedGroup 3 0x5b826c8016e0ade005b82b98016e0ae2005b80cd8016e044a005b83048016e048a005b84108016e0502026e8003c2264000f053b0003c00dc000f05650003c1a0c000f06ed0003c0094000f05210003c227c000f056b0003c213c000f05570003c152c000f053d0003c1a64000f05390003c156c000f05530003c1acc000f052f0003c1abc000f056d0003c016c000f056f0003c1f44000f01550003c148c000f019b0003c063c000f01950003c0664000f07eb0003c15cc000f05690003c14ac000f04930003c130c000f05610003c15c4000f04490003c02f4000f06090003c18e4000f02c90003c055c000f04ff0003c05a4000f015f0003c1544000f01530003c1d9c000f076100034057e0c72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4c70012c12dc004b04b90012c21ac004b04a90012c129c004b05230012c14ac004b05270012c11ec004b051f0012c117c004b04350012c125c004b08430012c1554004b04fd0012c0164004b00410012c1404004b04fb01904001e11320007829c8001e0ad60007844f8001e004a000782908001e006e000782b28001e000e005b826f8016e099a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7770012c1f24004b05310012c155c004b054b0012c14f4004b06990012c1414004b06c30012c1b04004b06bf0012c1aec004b06b90012c1adc004b05350012c1ef4004b) (ReplayFast.packedGroup 0 0x4b))))))
def a1 : List (Nat × Nat) := [(3,0xf3070032010004801f00ec04001f), (18,0xdb84782300ff07c83cc1e00e106e032009003e01c008003e01c), (36,0x1e60c805e02a412208c03e81c40da048), (171,0x1b707983601900c10460120038018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51f002dc19ac086d001f83c28007e0216001f80828007e0a96001f829e8007e0d32001f83c48007e0a72001f82828007e0aa2001f80648007e003e005b80a58016e00ae005b802a8016e005e005b82808016e0fba005b827e8016e09ea005b83df8016e1086055c801bc1494006f0357001bc10ac08dd001d844c800760f7a001d829a80076004a001d82b7800760ada001d83c28007604c6001d811f80076043a001d829c800760bf2001d830180076000e001d8292800761136001d8427800760aae001d82a5800760a7a001d834c800760aa6001d835d800760a5e001d835c800760982001d822c800760ae2001d83f5800760c72001d829580076006e001d841d80076003a005b802c8016e0ace005b80f58016e04b2005b81298016e0492005b80be8016e0c22005b80d58016e0352005b83a68016e0dea005b824b8016e0a26005b80618016e0f8a055e802cc0d5c00b306b1002cc1abc00b302bb002cc016c00b3031b002cc147c00b3066b021b400761132001d83de800760a6a001d80038007608b2001d83f5800760a56001d8260800760ae2001d8012800760ade001d82b6800760f0a001d810e80076020a001d8427800760aae001d82a5800760a7a001d834c800760a76001d829c800760aa2001d806480076003a00598249801660ad20059800f8016602960059810680166041600598017801660a52005980f68016603ae0059827a801660abe005982ae8016607360752800ec0444003b010b000ec1584003b001d002cc20e400b300dd0055400de004a003782b7800de000e00378260800de0ae20037831c800de08b2003782b6800de1132003783c2800de04c600378085800de0c06003782a5800de0a760037829c800de109e003782ab800de0a0a0037805e800de006e005982b38016603d60059812c801660ec20059802c8033e09fa00cf80198033e0aaa00cf83358033e06a600cf834380c12017b0785005ec08fc017b010b005ec14e4017b05f9005ec152c017b053d005ec1a64017b0505005ec147c017b046b005ec11a4017b0235005ec2254017b0829005ec140400b10037828d800de1132003783de800de0a6a00378003800de08b2003783f5800de0a5600378260800de0ae200378012800de0ade003782b6800de0f0a0037810e800de028200378085800de109e003782ab800de0a0a003782ad800de0a5e0037801b802f60ad200bd802d802f60aa200bd80a5802f6019200bd800f802f6041a00bd8105802f6027600bd802b802f603ce00bd80f0802f603a200bd828c802f60bb600bd8311802f60c1a00bd80e48189200b70525002dc0d5c00b7042b023a400de004a003782b7800de000e00378260800de0ae20037831c800de1132003783de800de0a6a0037822c800de0fd6003782b6800de0f0a0037811f800de02160037829c800de0bf200378301800de0a9600378378800de0a4a0037829e800de0a7600378427800de0aae00378282800de09260037820e800de0ac20037823a800de106e003781ab800de01ba003783c681542004b056d0012c2264004b07850012c098c004b06030012c001c004b07770012c213c004b05570012c1b0c004b06c10012c1afc004b05310012c1f24004b0025001bc1484006f043d001bc10fc006f0567001bc15c4006f01eb001bc0954006f0245001bc15cc006f07bd001bc131c006f04b7001bc116c094d0025844c800960eee002583e4800960a62002582b6800960f0a0025813c80096043a0025808880096021600258083800960a72002582fc800960c06002582a5800960de20025800380096109e002582ab800960a7a0025834c800960d8600258360800960d7e0025835c800960d6e00258012800de0ae60037801b8016e0a46005b80d28016e0ad2005b805e8016e10aa005b83dd8016e0952005b81228016e0a4e005b823d8016e00b600cf82128033e083a00cf82a88033e0ace00cf80f581d2a017b0569005ec15cc017b0777005ec1f24017b0531005ec15b4017b0539005ec17e4017b0603005ec152c017b06f1005ec1b04017b06bf005ec1ae4017b06b7005ec134c017b0439005ec15c4017b04a5005ec0914017b0527005ec11ec017b005b005ec1094017b041d005ec1544017b0567005ec07ac0e95005b82b88016e0ae6005b82b68016e0a96005b83788016e0a76005b829c8016e0a0a005b83e38016e06a6005b81ab8016e0aaa005b82a88016e0066005b80648016e00b600bd82b0802f603fe00bd800e802f604e200bd8067802a200b70569002dc15b400b706b1002dc1ad400b70511002dc210c00b702f7002dc0b6400b70661002dc1c7400b70415002dc157c00b7052b002dc07b4042100378427800de113200378003800de0a72003782fc800de0f0a00378083800de021600378012800de0ae6003783bb800de0f9200378298800de0ada0037813c800de021e00378301800de0a9600378378800de0aae0037829e800de0d320037829d800de0a0a00378362800de0d8600378360800de0d7e0037835c800de0d6e003783f6800de09ee0037801b8016e10aa005b82548016e094e005b81228016e0e9e005b842b8016e0e86005b82938016e08f6005b828f8016e086a005b84028016e105e005b82958016e0ad2005b84148016e0aaa005b80208016e0ac2005b82808016e09f6005b837b8016e06c2005b838e8016e0786005b818e8016e0d02005b810c8016e0f62005b81be8016e09ea005b832780b0a006f0899001bc14e4006f0785001bc09e4006f0505001bc152c006f0573001bc042c006f053b001bc1fb4006f04f7001bc1ddc006f07c9001bc14c4006f056d001bc098c006f010f001bc180c006f0007001bc14f4006f06c1001bc1afc006f06b9001bc1adc006f04d3001bc10e4006f0571001bc1294006f0245001bc1d3c006f0527001bc11ec006f0805001bc20bc006f052b001bc1584006f00dd001bc1bdc006f0361001bc1c74006f07a5001bc157c006f0513001bc07b4006f009f001bc17cc04b1) (ReplayFast.packedGroup 3 0x5b813c8016e043a005b81388016e0422005b81258016e03aa005b80e881892003f0539000fc15bc003f0573000fc0894003f0785000fc09e4003f023f000fc0434003f010b000fc152c003f0847000fc1d8404dd001d8012800760ade001d82b6800761132001d83c280076043a001d830180076000e001d844d80076109e001d82ab800760a96001d829e800760d32001d8361800760d82001d835d800760d72001d829a800760f7a001d800e8007e10aa001f84158007e096e001f825c8007e10d6001f82918007e0a56001f824b8007e003e005b801b8016e0ace005b80f58016e0dea005b82898016e0186005b83e28157a006f0357001bc1ac4006f06af001bc0aec006f0037002dc0c6c00b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51b0067c0164019f05510067c1074019f00c90067c033c02bf061100afc072c02bf018900afc016c02bf018500afc14a402bf015500afc15c402bf02450410405560d860155835f805560a6604ac8067c1494019f063d0067c1c1c019f051f0067c059c019f04750067c0d4c0aa9005b802d8033e03f600cf80fc81892017b063b005ec0754046d) (ReplayFast.packedGroup 1 0x19f023f0067c15b4019f056f0067c02f4019f05730067c098c019f06030067c1494019f05570067c156c019f05530067c14bc019f))))
def a2 : List (Nat × Nat) := [(14,0x7f83cc1e00dc064020009004101f00ec04001f), (15,0x1b707f03e01e60c804001c40bc04802080f804001f), (18,0x3e41e60f0064020009004101f00ec04001f), (27,0x4001f00f3070837019a0c805e027412201c), (44,0x3e01e60e106f037019a0c805e027412201c), (45,0xb105041fc0f004001fc0f207603901c40d806401f00ec060022), (94,0xbc03e010007903b01c40ca038), (103,0x2820fe07c03cc1e00e106f037019e0cd06402f010007602d015809004101f00ec07001c), (170,0xfd07983b01b80bc)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d82b6801760dae005d83ce801760d92005d82a2801760a92005d83558017610d6005d840e80176091e005d8337801760caa005d843c8017607b2005d820281f5200ab069f002ac1b1400ab06c1002ac1afc00ab06b9002ac1adc00ab0531002ac208c00ab068f002ac220400ab04a9002ac0d4400ab066b002ac149c00ab03e9002ac0f9c00ab0681002ac1bb400ab0509002ac0dbc00ab06d7002ac11ec00ab0545002ac0eb40f99001f84278007e0aae001f800e8007e000e001f829b8007e019e001f80198007e050e001f81498007e0ae6001f800f815ba006705710019c1a9c10a9001f829a8007e019e001f84278007e0aae001f800e8007e000e001f80538007e0ada001f829b8007e106a001f82b48007e0a92001f84198007e0a4a001f82828007e0d8a001f83608007e0d62001f835a8007e0d5e001f835b8007e0a62001f83e48007e113a001f821a8007e0aaa001f80788007e0dae001f83ce8007e0d92001f82a28007e0a82001f834f8007e10ca001f81ac8007e10de001f84488007e0d56001f82148007e08e6001f82918007e003e003382b1800ce102e003381e3800ce09fa0033817b800ce0cbe03ba800fc1414003f0033000fc007c00ab005d002a403c60a6a00f1841a803c60a9200f18298803c6113a00f1821a803c60aaa00f182b4803c60aae00f18282803c60d8600f18360803c60a7200f182a5803c60f7a00f18019803c60a7a00f1825c803c6096e00f1834c803c6092200f18291803c608b600f182b0803c6003e00f18011803c600ba00548067c213c019f05570067c0074019f00070067c029c019f056d0067c14dc019f05050067c1b14019f06c30067c1b04019f06bf0067c1abc019f06b70067c15ac019f02970067c0a74019f028d0067c15c4019f056f0067c15cc019f06a70067c203c019f04b10067c0334019f06d70067c1e74019f05450067c1aac019f066f0067c1944019f06550067c192c019f08650067c21e4019f06810067c1f24019f06890067c1a54019f05490067c2204019f035d0067c21ac019f04ab0067c13e4019f04270067c0f54019f049d0067c0b4c05cd00cd844d82132014f05370053c1b0c014f06bf0053c0a54014f029f0053c15c4014f056b0053c1a9c014f043f0257400760a0a001d8362800760d82001d835f800760d62001d835a800760a2e001d80768007601e2001d807a8007601e6001d82b2800760a72001d82b1800760ae6001d82b0800760d3e001d8341800760dae001d840b800760776001d82a28007609fa001d832f8007606c2001d817b8007606a2001d83358007607d6001d834080076073a001d828481f32000f084f0003c155c000f08990003c14e4000f053b0003c152c000f053d0003c1a64000f0007000ec0074014f05650053c1bb4014f06830053c1db4014f07250053c0ed4014f04db0053c1384014f04cf0053c15b4014f05710053c15bc014f05730053c1824014f02450053c17ec014f02250053c18e4014f00570053c09c4014f01ff0053c1584014f073f0053c1c84014f055d0053c157c014f01d70053c07b4014f02370053c09a404b1005782b88015e0ade0057831c8015e0aca0057813f8015e05020057811b8015e04b2005780eb8015e03da005782ae8015e1006055e8012c18e4004b023f0012c098c004b02790012c08dc004b02590012c082404e1001d8003800761132001d83bb800760a72001d8427800760aae001d8360800760d7e001d8301800760f0a001d82fc80076020e001d8085800760222001d813180076003a002580128015e0ae60057802b8029e0a4200a7821f8029e0ae200a781228029e104200a7812b8029e0ade00a782fa8029e0f9200a7826e8029e094e00a7828f8029e086a00a782aa8029e00660040802bc226400af0007002bc1e1400af010b002bc044400af001d002bc009400af0573002bc09e400af0263002bc08fc00af0107002bc14e400af05f9002bc180c00af0525002bc213c00af0557002bc152c00af053d002bc1a6400af0777002bc154c00af052f002bc007c00af056f002bc089400af00a7002bc14cc00af0639002bc091400af00570066c2084019b0127012c4029e0fe60570802bc180c00af0639002bc091400af0743002bc08d400af0821002bc068c00af019f002bc184c00af0185002bc06240c210025844d800960a960025829e800960a760025829c800960a0a00258361800960d820025829a800960f7a002582658009610560025825b80096097200258291800960a5600258248800960ac2002580118009600ae0025802a8009601ba002580668029a003f0557000fc1b14003f06c1000fc1afc003f06b7000fc1af4003f0531000fc1f24003f04dd000fc12a4003f04a7000fc11e4003f051f000fc10d4003f055d000fc1554003f0033000fc1dbc003f0041000fc0014003f04fb000fc17c4003f0551000fc1a04003f0357000fc0c6c003f02b5000fc0ae406bd001d844c800760f0a001d8131800760c06001d800380076109e001d82ab800760ada001d8012800760ade001d800e8007e0a42001f821e8007e087e001f82b38007e0ae2001f831c8007e03d60252800ec0094003b056f000ec15b4003b0899000ec1e14003b0263000ec0874003b0539000ec17e4003b0603000ec152c003b06f1000ec001c003b084f000ec155c003b053d000ec1a64003b053b000ec1b14003b06c3000ec1afc003b06bb000ec1ad4003b06b7000ec1af4003b001d000fc15cc003f0225000fc007c019f05230067c0694019f01a30067c067c019f05690067c033c02fb056700bec057c02fb057100bec12b402fb052900bec122402fb016700bec154402fb00c900bec1d2c02fb015100bec075c02fb020d00bec157402fb01ff00bec1a1402fb067100bec158402fb068100bec1c7402fb066f03a24059e0a4a016783588059e0d5e016781ab8059e084a0167815c8059e08ea0167818d8059e0a3e01678335810da02bf053300afc18e402bf024500afc07ac04b1) (ReplayFast.packedGroup 3 0x53f0066c1414019b06c10066c1afc019b06af0066c1adc019b05310066c1a3c019b04a90066c0fa4019b03e70066c1bb4019b05130066c0e64019b06d70066c1e74019b06c90066c1584019b05450066c151c019b05490066c2244019b08630066c1aac019b051b0066c1074019b086d0066c11cc019b05730066c0f4c019b04090066c0a14019b056d0066c0eb4019b04790066c1274019b08530066c157c019b055d0066c1004019b00b30066c13d40de5005d8427801760aae005d800f801760aca005d834f801760a7e005d800e80176000e005d829b801760a0a005d8357801760d6e005d82b58017600aa005d82b7801760512005d8148801760532005d82b980176019a005d841580176101e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f800f803360a7e00cd82b2803360d3e00cd802e80336006600cd81ac80336019a00cf82b78033e050600cf81478033e0ae600cf82b68033e106a00cf82a48033e0d9200cf829d8033e0f7a07a08066c213c019b05570066c0074019b00070066c14dc019b005d0066c00cc019b06090066c007c019b05650066c0d64019b05250066c1a7c019b) (ReplayFast.packedGroup 0 0x1e109e000782ab8001e003a000780038007e0a6e))))
def a3 : List (Nat × Nat) := [(3,0x1e60c802400ec04001f), (14,0x3cc19009d02400fc07601f), (18,0x2820fe07e03e010007f03e81e80f207603880f8078038), (25,0x4001e60e106402740f8048), (42,0x8003e41e60e0064030413a040), (43,0xbf83f01f00f3070832017c0b804001e80ec0710240100078038), (46,0x3cc1c00c802400ec04001f), (83,0x3cc19009d04081c4090041), (175,0x17c04001fc0fa079038813407803b), (179,0x7c03cc1c20de06e033c1900bc056827412201c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698047801a600fe00698302801a60c9e006980ab801a60fa20069826a801a60992006982b8801a60ae6006980f6801a6048a006980ff801a60daa070c8031c001c00c705070031c01b400c700710031c018c00d300690067c1544019f056b0067c155c019f05550067c19ac019f001f0067c15bc019f00cf0076c0a4c01db053700194033e000e00cf82838033e00d200cf80368033e0aa200cf80388033e0ad600cf82aa8033e00c600cf82ab8033e0cd600cf800f8033e0ade00cf83008033e01da00cf83018033e0a0a00cf83578033e0d6e00cf8067803c6085e00f180788042e0dae010b83ce8042e0a8a010b80798042e0d46010b83538042e0d3e010b82af8042e0ae2010b82a08042e0c72010b83648042e0a8e010b82a48042e031e010b8085805f602fa01958239806560a420195821e806560ace019583558065603e2019583258065604a6019583cf8065604c601958289803fa02fb000700bec01b402fb055100bec018c02fb055700bec03c402fb06d700bec151402fb018f00bec141402fb050700bec01c402fb056b00bec01a402fb055500bec19ac02fb079d00bec03cc02fb069f00bec150402fb06c900bec152402fb054700bec1a8c02fb055f00bec033c02fb042f00bec007c02fb056f00bec180402fb00ed00bec180c02fb044d00bec103c02fb057300bec0b9402fb051300bec0e9402fb00ff00bec158402fb011100bec008c02fb020700bec023c0155010b83358042e01e6010b833a8042e0d5e010b835b8042e0216017d821e805f608c6017d8355805f60c9602fe8085c063c0217066b0085c03cc021706750085c10bc0217010b00bec117402f9018f83578063e0d6e018f815d8063e056a06aa80bec1acc02fb06b100bec1ad402fb06b900bec0c8c02fb087300bec191402fb066500bec19a402fb07e100bec0b9402fb049b020d4042e085e010b83358042e0d5e010b835b8042e05fe010b823a8042e054a010b82078042e0812010b83558042e0a36010b815d8042e0802010b824f80b9201e300070078c01b401e305510078c01c401e3056b0078c033c01e3042f0078c141c01e300690078c155401e300630078c155c01e3066b0078c007c01e3056f0078c180401e306030078c1acc01e306af0078c14e401e300cd0078c148401e3043d0078c10fc01e305670078c15c401e306390078c03c40217010b00bec15cc02fb07db00bec091402fb022500bec148c02fb082100bec1f0402fb026900bec147c0469010b83628042e0a76010b83438042e0cd6010b835f8042e0a96010b829e8042e0d32010b83408042e0a12010b83618042e0d82010b835a8042e0d6e010b835e8042e0a6a010b83de8042e096e010b822d8042e05fe010b81558042e054a010b81508042e06be010b836f8042e06f6010b818880f0a01e300070078c01c401e3056b0078c018c01e305570078c141c01e3006d0078c154401e300690078c155401e300cd0078c10fc01e305710078c10f401e305670078c148401e3053b0078c1a1c01e305390078c1d9401e300cf0078c19ac01e3001f0078c15bc01e306010078c03b401e306030078c132c01e304630078c15cc01e307db0078c0bfc01e302450078c069401e302ab0078c208401e307ef0078c157401e302630078c158401e300b7007f4033e000e00cf82838033e00d200cf80368033e0aa200cf80388033e0ad600cf82aa8033e00c600cf82ab8033e0cd600cf800f8033e0ade00cf83008033e01da00cf83018033e0a0a00cf82b68033e019e00f18019803c60a6600f1831c803c601e2010b836b8042e0f3a010b82a28042e01e6010b83518042e0d3e010b82af8042e0a82010b80618042e03da010b83648042e01fe010b82a38042e0a92010b81318042e04f2010b842b8042e084a010b81298042e0ae6010b82908042e089a04728078c14cc01e305570078c14e401e3053b0078c033401e307650078c1a1c01e305210078c10f401e305670078c07ac01e302530078c098c01e300ff0078c031c01e3083d02ae4033e0ada00cf80038033e0a0e00cf80348033e00da00cf82a88033e00e200cf82b58033e0aaa00cf80318033e0aae00cf83358033e003e00cf82828033e019e00f180788042e0dae010b83ce8042e0a8a010b80798042e0d4e010b834f813b201e706b30079c1ad401e708910079c0c8401e7031b0079c198c10e500f1829c803c60a7600f18066803c60eca00f1821f813b2019f00070067c141c019f00690067c01b4019f05510067c01c4019f056b0067c1554019f00630067c155c019f066b0067c007c019f056f0067c1804019f00ed0067c180c019f05050067c156c019f052f0067c133c019f04c10067c1164019f05410067c15c4019f06390067c033c01e306d70078c1e7401e306c90078c150c01e305450078c151c01e305490078c109401e300f10079c19d401e7067b0079c1a8c01e7055f0079c030c01e701ed0079c03fc01e7021d0079c08fc01e702630079c096401e702530079c091c01e702490079c148401e706170079c11d401e7051f0079c08cc01e705270079c075401e701d10079c075c01e706250079c157401e701cd0079c0aac01e701850079c0dc401e706f50079c0e7c01e7020102b0403c60d5e00f1835b803c6112200f18431803c600b206aa8067c1554019f05570067c19ac019f001f0067c15bc019f04c10067c15c4019f06390067c133c019f06010067c14ec019f06870067c0334019f05210067c10f4019f04630067c159c019f02ff0067c07ac019f02ab0067c094c019f055d0067c098c019f00c7007f403360d8a00cd829d803360d0e00cd8335803360d7e00cd82a5803360a7a00cd834c803360d0200cd8284803360d6a00cd835b803360d7a00cd819080336063600cd818880336056a00cd815c803360dbe00cd81af8033605e606e2800fc1b04003f06bf000fc1ae4003f06b7000fc14c4003f0435000fc1a54003f02ff000fc129c003f04a5000fc0aac003f04dd000fc149c08f5) (ReplayFast.packedGroup 3 0x7a08034c1b1400d3068d0034c19ac00d306bf0034c1a7c00d306810034c142400d306b30034c1ad400d306af0034c1adc00d306bd0034c1b5c00d3079d0034c1b2400d305450034c152400d308630034c063c00d306ab0034c0c6c00d303250034c0fd400d3081f0034c21cc00d307cd0034c199400d303b1039c400760a6e001d83628007600c6001d82b280076000e001d82b58007600d6001d82aa800760d1a001d8032800760aae001d8335800760d7e001d834f800760d02001d828480076003a00698037801a60aa200698283801a60d6e0069835e801a60a7200698376801a607d600698289801a6076a006981d0801a60756006981d8801a60ada006982b0801a60abe006982ae801a606be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2250032c1a0c00cb00570032c09c400cb01ff0032c158400cb073f0032c1c8400cb055d0032c157c00cb01d70032c07b400cb02370032c09a404b1001d8031800760aca001d829f80076000e001d8283800760a0a001d82b58007600de001d80328007600d6001d82a8800760aae001d82aa800760d3e001d8034800760a76001d837680076003a) (ReplayFast.packedGroup 1 0x32c15c400cb056f0032c18e400cb05730032c159400cb05390032c14ec00cb06ed0032c17ec00cb))))
def a4 : List (Nat × Nat) := [(14,0x1e60e0064012007601f), (15,0xf907983841900a004c8250122018), (49,0x1e60c8024010407601f), (50,0x6dc1fc0fc07c03cc1c20c805e02000f4071024010007c03c), (102,0xdb83cc1b80a004e826412201c), (121,0x3cc1c20c806282f01740a004f027412801c), (199,0x1e60c8062827412208d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6782b58019e0a820067800e8019e0d92006782a38019e0292006782a48019e0dae006782a28019e0a86006783618019e0d7e00678033801ae0a66006b825e801ae0ae6006b8077801ae03fa006b80cb801ae041a006b83c9801ae0a52006b8290812b200cf05570033c0cfc00cf05510033c15b400cf00c90033c15ac00cf01490033c0cf400cf08810033c155400cf03150033c0f9400cf05070033c14dc00cf05530033c1acc00cf052f0033c1abc00cf05710033c13a400cf00670035c148400d704490035c06cc00d707290035c1e0400d7051b0035c059400d706d90035c062c00d701350035c079c00d706110035c00bc00d7015d0035c17140c15006782298019e0a6a006782988019e0aa2006782b68019e0192006780a48019e0aae006783608019e0d7e006783578019e0d6e006784468019e0d56006780308019e0fd6006781e88019e0ac2006784438019e0042006782938019e005e006782528019e09ea07be8030c146c00c3056d0030c154400c3052b0030c101c00c304930030c102c00c3020d0030c158400c305290030c008400c304010030c13d4005d001d8003800760ab2001d819f800760aa2001d819e800761102001d82aa8007607ca001d8283800760ad6001d829b800760d86001d829d800760a96001d83be800760f0a001d838c800760a7a001d80e180076043a001d81df80076003a0061802f801860ade006180b48018600c2006782758019e0a66006783f98019e0a42006782208019e0366006780a78159a00c3056b0030c14dc00c305350030c126400c307eb0030c148c00c304530030c06d400c3014902b44017e0d82005f835f8017e0a62005f823f8017e0d1204a4800ec0cfc003b0551000ec0cf4003b0881000ec1554003b03e5000ec141c003b056b000ec14dc003b06c5000ec1b0c003b06c1000ec1afc003b06b9000ec1adc003b056d000ec054c003b00c9000ec007400bf0571002fc00ec00bf0529002fc12b400bf0521002fc0c6400bf0441002fc06cc00bf0567002fc05a400bf01ef002fc15bc00bf055f002fc1a2400bf04a5002fc1a0400bf0527002fc19c408f5003b82b6800ee1102003b82aa800ee0ad6003b829b800ee041a003b837f800ee0a56003b8293800ee0046003b82b7800ee09ce003b80b4800ee0a6a003b80da800ee0a4607ea8011c1b04004706bf0011c14c4004706890252400760ad6001d819f800760aa2001d82b68007602a6001d819e800761102001d8283800760a6e001d8362800760d82001d835f800760d72001d835b800760a66001d82748007609ca001d829a800760a62001d8344800760472001d8252800760ace001d82938007608f6001d837f800760e56001d82948007603da001d8295800760abe001d83f5800760582001d833880076064e001d81c48007606d603bc8003c001c003b0507000ec018c003b0565000ec00740047003b0011c01940047079d0011c019c004705030011c01840047005f0011c1544004705550011c01b4004700230035c01ac00df067d0037c1a8400df001f0037c15c400df028f02b7401b60aca006d8346801b60a7e006d8032801b60d92006d82a4801b60aa2006d8212801b60a8e006d836b801b60a8a006d8292801b60d66006d8357801b60ada006d81d9801b607ce006d833d801b60cfa006d8350801b600da006f8239801be0a42006f8221801be07f2006f83fe801be082204a28036c0ecc00db040f0036c103400db07fd03ea401ae00c6006b829f801ae000e006b8283801ae0aca006b801d801ae00ca006b8364801ae0a92006b800e801ae0f3a006b8033801ae00c2006b82a8801ae084a006b802f801ae0aaa006b8303801ae0a06006b82a3801ae0a4a006b8361801ae0d82006b8359801ae0d5e006b8011801ae0cfa006b8350801ae0d3a006b800f801ae0ae2006b82af801ae0ade006b80f6801ae0c72006b8034801ae0ae6006b8435801ae089a006b81eb801ae08e6006b825d801ae0a42006b8221801ae082207fc8034c03d400d302450034c215c00d30281012c4008e00c6002382b28008e000e0023800e8008e0076002382838008e00ca002383ce8008e00ce0023802f8008e0aaa002383468008e00c2002382a88008e0c0e0023829f8008e0d92002382a38008e07d2002381f38008e0a2e002381cc8008e0a26002381d58008e0762002382b08008e0abe002382ae8008e004600698100801a6011e006982f2801a6015600698059801a60eaa00698294801a603da07ce8033c14fc00cf05070033c159400cf00650033c1b2400cf05490033c151c00cf06d70033c151400cf05250033c141400cf06bb0033c1abc00cf06b70033c155c00cf069f0033c00cc00cf00f30033c224400cf08630033c14cc00cf06790033c19ac00cf06ab0033c0f9c00cf05550033c146c00cf041d0033c019c00d304730034c154400d304090034c063c00d303b30034c0eac00d304010034c14a409150065829d801960a9600658376801960a7a0065834b81e820077001d001dc018c00770565001dc14fc00770007001dc141c00770537001dc1384007704e3001dc133c007704db001dc15bc0077056d001dc15cc00770571001dc18e4007700f5001dc091400770609001dc00ec00cb00610032c017c00cb05510032c155400cb00530032c1b2400cb05470032c152400cb08570032c109400cb02810032c057c00cb02590032c159c00cb01ed0032c207c0abd005382b28014e0a96005380328014e0d2e053c801dc018c00770565001dc0074007704db001dc15c400770609001dc133c00770573001dc0914007700f5001dc138c0077056d001dc138400770537001dc14fc00770007001dc141c00770505001dc1abc007706b7001dc155c0077069f001dc0194007706d7001dc1e74007706c9001dc151400770547001dc03cc00770891001dc218c007701a5001dc215c0077066b001dc1aac00770273001dc155400770871001dc019c0077003b0029c154400a700530034c14040485) (ReplayFast.packedGroup 4 0xdb056b0036c15bc00db01690036c14b400db05510036c052400db05ff0036c0f9400db05070036c14dc00db05530036c14bc00db05710036c13ac00db07d90036c18e400db05350036c126400db07eb0036c145c00db03d10036c03f400db05610036c041400db01c30036c08fc00db00b90036c008400db01b50036c06cc00db02330036c08d400db002d0036c064400db018b0036c05cc00db06290036c18bc00db00050036c184400db01df037d401ae0aa2006b80a4801ae0bfe006b81f2801ae0a0e006b829b801ae0c06006b8360801ae0d7e006b8298801ae08fe006b8268801ae098a006b8252801ae0ae2006b82b9801ae0d26006b8077801ae032e006b8122801ae0aba006b807e801ae000a006b8062801ae020a006b8016801ae026e06e68033c001c00cf05590033c155c00cf033f0033c154400cf056b0033c0f9400cf05410033c007400cf06c90033c151c00cf01490033c152400cf033d0033c155400cf05ff0033c141c00cf05370033c180c00cf056d0033c032400cf00f90033c070c00cf021d0033c019c00d7056f0035c139400d701690035c1c0c00d701b30035c1b6400d705210035c14a402a9006783018019e07ca006780038019e0ab2006782ab8019e067a006782aa8019e0bfe006782838019e0a6e0067819f8019e0aa2006782b68019e01920067807c8019e043a006780e18019e020a))
def a5 : List (Nat × Nat) := [(3,0xf3064012007601f), (14,0x36e10107983801900a104e812008203b), (17,0xf907983a01b00b7), (29,0xb805802020f307803801900c005f02dc13006c0280120060020), (41,0x36e0fe07e03e01e60e106402000f4071024010007c03c), (47,0x2020f907983c41b00b7), (48,0x17008803fc1e60f0077837019e0cd06402401000500278120060020), (50,0x1b70800304140040), (51,0x4041e60f007003201780a1024010407601c), (52,0x3f010007f03e81d00e206c02780f007601f), (53,0x4041f20f3078836019e0c805082400c204f0240104076019), (54,0x10107e03e01e60f1070033c1900a104f824009e0480228104078019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5070067c14dc019f06030067c001c019f05590067c033c01eb0345007ac0be401eb0695007ac154401eb00c9007ac03c401eb00fb007ac087401eb00ed007ac148401eb017b007ac15c401eb04bd007ac055401eb0573007ac14a401eb01fd0106403c60d8a00f18360803c60a2e00f18074803c6077205628076c14c401db01470076c1b0401db06bf0076c070c01db021d0076c1ca401db01b30076c04cc01db051f0076c082c01db052702524033e0ada00cf82b58033e07ca00cf82a08033e00ce00cf83648033e0a8e00cf80a38033e0a9200cf836b8033e0a8600cf800e8033e0a0e00cf829b8033e0c0600cf82aa8033e0bfe00cf80598033e097a00cf82b98033e01de00cf80fe8033e032e00cf807e8033e038600cf810e8033e0e5200cf84068033e0a4200cf82b38033e02aa00cf82438033e0a5200cf82af8033e0186020c8059c1554016705ff0059c0074016703e50059c141c016705370059c180c016700070059c1564016705710059c13a4016705350059c114c016700990059c1fc4016707830059c145c016705610059c124c0fd5009982b58026602f6009982aa802660bba00998440802660a62009982b680266028e00998281802660c06009982a9802660d820099835f802660a5e009980848026603860099810e802660efe0099839a80266036600998394802660f02009982e28026602ca00998099802660c22009980ae8026600de0099810680266042600998063802660a4e009982ae802660d2604a48037c07ac00df01e703054019e0ada0067800e8019e0a06006781f28019e0a0e006782b58019e0a6e006783018019e000e006782ac8019e0d8a006783618019e0d820067835f8019e0a720067829d8019e0a96006783be8019e0f0a006780748019e0bf20067829e8019e0212006780838019e02220067810e8019e047e00678033801be0a66006f8037802660ade00998273802660a6a0099801a8026605e2009981a2802660d0e009982a880266077a009980a98026601920099828580266013200b380eb802ce0aba00b38421802ce0ac200b380598033e0a5200cf81048033e095a00cf80568033e0a4200cf82878033e01ba00cf80478033e009e00cf82af8033e09ea00cf833880e2a016705350059c15b40167020d0059c1d5c0167052b0059c15a40167045303f5402660a66009982b5802660d860099835f802660e5e0099837f802660a5600998294802660fd600998256802660a460099829081e4a00e306b90038c1adc00e30527023e400d60ade00358003800d60ab2003583be800d60a760035829c800d60a060035835e800d60ab6003582c5800d60d6a003582a9800d60b02003582ce800d60d8a00358360800d60d6600358358800d60d7200358357800d60d6e003582aa800d60bba003580b4800d60e76003583c5800d60082003580e8800d603aa003580eb800d60b520035827e800d610520035801a801c60b6e007182d9801c60aba00718383801c60dc200718342801c60c7a007182da801c6077a007182d2801c60b62007181b1801c60aea007182bb801c60af6007182bf801c60b06007182c2801c60b0e007182c4801c60b1a007182c7801c60b22007182c9801c60b2a007182cb801c60b32007182cd801c60d8e007182cf801c60b42007182d1801c60b4e007182d5801c60b5e007182d6801c6008e007180b88014200df00670037c14dc00df05070037c1e1400df021d0037c070c00df010f0037c1ddc00df053b0037c15b400df05030037c0f9400df056b0037c1b1400df06bf0037c1f2400df04bd0037c15cc00df006f0038c154400e3035b0038c054c00e300c90038c0bc400e30071004cc008c0133051f004cc0bf4013301b3004cc1a0401330521004cc05e401330509004cc055401330567004cc14a401330487004cc157c0133000f004c401c60ada0071835c801c60d6e00718293801c608f600718395801c61086007180ff8158200df05730037c1ddc00df07c90037c14c400df05070037c1e1400df02790037c087400df01070037c042400df05390037c17e400df056d0037c15ac00df06c10037c1afc00df06b90037c1adc00df02dd0037c0d1400df05550037c220400df04a50037c149c00df047b0037c01ac00df006d0037c030c00df00bb0037c157c00df071d02b0401b60bba006d8299801b60a96006d8281801b60d86006d835f801b60416006d8108801b60a52006d8256801b60a42006d8028801b60ec2006d8136801b604e2006d80d8801b6105200408035c152c00d7053d0035c14ec00d7052b0035c07fc00d705610035c0e7c00d7036103f24019e0a6e006782838019e0f0a006781318019e043a006780e18019e0212006783be8019e0eee006782a58019e0ada006781f28019e0ad6006783608019e0d7e006782b88019e09d2006782728019e02f60067829a8019e0a62006783e48019e00ce006b82a8801ae02a6006b8064801ae0366006b8394801ae0a3e006b8291801ae094a006b83f5801ae0a4e006b829581caa00cf05310033c15ac00cf05710033c05ec00cf056d0033c140c00cf05070033c1b0400cf06bf0033c1ae400cf06b70033c0d1400cf05550033c220400cf05dd0033c129400cf00510033c1cd400cf05270033c1d8400cf04f50033c11ec00cf0049012a4007607ca001d82a0800760a0e001d829b800760c06001d8003800760ab2001d82ab80076067a001d819f800760aaa001d8440800760aa2001d82ff80076003a006783648019e0a8e006780358019e0ada00678033801b60192006d833a801b60d46006d8353801b601f2006d82af801b6043a088a8035c001c00d705590035c0cfc00d705510035c15ac00d703e50035c150400d7001d0035c1b2400d705470035c052400d705490035c1b5c00d705430035c0cf400d705550035c17fc00d708810035c141c00d705370035c180c00d7006b0036c15bc00db01690036c01b400df04bf0037c15cc00df00ef0037c065c00df00fd0037c070c0369) (ReplayFast.packedGroup 3 0x14700abc06cc02af072900abc1e0402af016300abc062c02af013500abc1b6402af061100abc00b402af002f00abc18ac02af012100abc057402af05c303054042e0a0e010b816e8042e068a00f4807dc001c01f70559007dc114c01f70535007dc180c01f7083f007dc1e0c01f70517007dc158401f7049303f5403d60ad600f582aa803d602d200f5827c803d60c0200f582b6803d6028e00f58083803d6038600f5810e803d60f9600f580d9803d60e0600f58278803d60a4200f580bc803d6026600f580aa803d60ace00f58294803d607fa00f581fb803d6041a00f5828980b9a019f056d0067c15ac019f03e50067c1504019f00670067c1b24019f05470067c051c019f05490067c0074019f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf836b8033e0d9200cf82a18033e0a8a00cf82a38033e0a9200cf80a38033e019e017d82b7805f609ca017d8273805f60c02017d829a805f608a6017d807d805f6020a017d80e1805f6043a017d8085805f60aa2017d8064805f602ae017d8290805f602f2017d80aa805f60ace017d8294805f600c2017d83ab805f60fd6017d81e88158202af) (ReplayFast.packedGroup 1 0x67800e8019e07ca006782a08019e0a0e006782b58019e0a6e006780038019e0ab2006782a98019e0a5e006782b68019e00ce))))
def a6 : List (Nat × Nat) := [(14,0x10107983801900a1024010407601c), (26,0x1b70bc04702300f80798320130080038818409003c01d80e004001d), (51,0x2020f307803801900bc050812008203b), (53,0x36e0f306402a412208e03f81c40de048), (54,0xdb85f82e011c08c03f81fa0f307802f013008003f81c40dc06803080f8078038018008003a019), (55,0xa201f40e206d02a012008a004), (56,0xf807983c01d20c8), (76,0x14107c83cc1e00e0067832013008003e813c09004502080ec04001d), (89,0x4041f80f907983c01c00cf064028413004f024011408203b), (118,0x2820f907983c01c00cf05c02000e206102e013c060020), (120,0x798320170096024010407e03b), (122,0x5041fa0f3078038019e0c806282f013009104702000f204f024010404001d), (125,0x14007f83f41e60cf064030010004802080ec070020), (133,0x2820fd07983c01c00cf06403141780a104f8244100079027812008201d), (171,0xb805802200f0070033c12008003c81c80e206102e013c0900450180080024011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f82ac8053e0212014f80828053e020e014f80e18053e043a014f806b8053e0ade014f83e88053e0262014f827f8053e068a014f817c8053e0606014f82a88053e09e2014f8007800aa026306010098c15b40263056b0098c051c026300c30098c140c026305410098c141c026305530098c14bc026305550098c0d6c026301690098c05f4026307cb0098c1c0c026301750098c05c4026301790098c170c026301910098c1b64026306110098c07a40263015d03054035e043a00d780e18035e0ad600d780a38035e0a6e00d783608035e0d7e00d782988035e097a00d782b98035e03fa00d780cb8035e0e5600d780da8035e0a4e00d7828f81292016700670059c19d4016703e50059c1504016705070059c14dc016700070059c1564016704e90059c1394016700d70059c1e14016708850059c1b5c016706c90059c03c4016705430059c151c016705490059c0be4016500d781f28035e0a6e00d782728035e0a6200d782b58035e003a00d782b88035e02f600d782b68035e00ce00d7833e8035e0cea00d782838035e000e00d782ac8035e0d8200d7835f8035e0d6200d7835a8035e0d7200d7835b8035e0d7a00d780828035e038600d7810e8035e01ae0131827f804c6068a0131817c804c60aa2013180a9804c60192013180d9804c60e520131828f804c60a4601318252804c6060601318293804c609e20131823d804c604160131837f804c6005a01318154804c6054601318295804c60262014f80f58053e09ee014f83f08053e0dbe014f82b48053e0ace014f81f88104a01af0263006bc042401af056b006bc007401af0571006bc05ec01af03e5006bc14dc01af04e5006bc15b401af0067006bc140c01af0541006bc141c01af0603006bc155401af05dd006bc014401af0095006bc1b5c01af06c9006bc150c01af0547006bc02cc0a91009582b8802560a96009583bb802560ec20095836d8025604aa009580f68157a00cf001d0033c140c00cf03e50033c150400cf05070033c15ac00cf05370033c180c00cf00070033c156400cf06c30033c1afc00cf0067004ac025401af056f006bc180401af014f006bc14cc01af04bf006bc123401af0573006bc12b401af00ef006bc148401af083f006bc042401af0105006bc041c01af0111006bc045401af01c3006bc08fc01af0279006bc05f401af0551006bc0d6c01af02f9006bc02bc01af06c9006bc151c01af0197006bc05240e5100af827f802be0aa200af8077802be0ade00af8300802be0ad600af8301802be000e00af82ac802be0ab600af82a9802be0d8a00af8360802be0a5e00af829c802be0a7600af82a5802be0f1200af83be802be044a00af8343802be077a00af8285802be01ae00af80ca802be0fde00af82b0802be017200af838f802be040600af8102802be033200af80578066e0e02019b80c98066e031a019b80d88066e046a019b831e8066e0c76019b83088066e039606248057c14f4015f05030057c1d84015f00df0057c013c015f0027005740666036601998394806660f02019980b180666031a019983088066602b60199839e806660ba6019982e6800b2032b019700cac05241001017d8281805f60a0e017d82b5805f60ab2017d816e805f6068a017d82aa805f60bba017d80b4805f600a2017d8020805f60366017d80db805f60a02017d827e805f60a46017d809e805f60e16017d82a381b22029f009500a7c019c029f001d00a7c0f94029f050700a7c14dc029f000700a7c1564029f04eb00a7c1264029f00cf00a7c1554029f02f900a7c03f4029f088500a7c03a4029f00f100a7c1a1c0ac500fd8003803f60ab200fd8283803f607ca00fd800e803f6019e00fd82aa803f6068a00fd82a8803f60a6e00fd8275803f60a6a00fd82b7803f60ae200fd831c803f60ad600fd80bd803f60a8200fd8301803f60ab600fd82a9803f60a5e00fd8088803f6038600fd8131803f604ae00fd83bd803f604a600fd8123803f601fa014f836b8053e0d92014f82a18053e0a8e014f82a48053e0c56014f80a48053e0fb2014f80d98053e0e52014f83c08053e0fd6014f80b18053e0266014f809a8053e0a2e014f81e88053e079e014f83088053e0ac2014f82b18053e0396014f805c8053e0c4a014f8040802a201fb0535007ec14ec01fb077d007ec1a1c01fb07eb007ec148c01fb0453007ec200401fb014902b44033e0a6e00cf82758033e0a6a00cf82b58033e0ae200cf80bd8033e0ade00cf82818033e0a8200cf80038033e0ab200cf80b48033e0f6600cf82a58033e0d9200cf82a38033e0a9200cf83ec8033e0fd600cf828b8033e110a00cf80e18033e036600cf809e806da012b0067004ac0074012b03e5004ac1504012b0507004ac14dc012b0603004ac001c012b0559004ac1b14012b06c1004ac1afc012b0531004ac11fc012b04d1004ac1314012b0573004ac03bc012b00950067c0d14019f02f90067c1a54019f05510067c1294019f051f0067c0bf4019f06810067c033c01fb0791007ec03f4029f00b900a7c22240ac100cf83598033e0a0600cf83578033e0ad600cf82b88033e02f600cf82228033e048a00cf82a98033e0a5e00cf835b8033e021200cf80e18033e04c600cf84048033e036600cf80db8033e04ae00cf812a8033e008e00cf828e8033e029e00cf80a48033e032600cf82fa8033e0c8200cf831f8033e0a5200cf82b38033e0a8e00cf839a8033e0c2200cf83648033e09ea00cf80ae8033e0f6a00cf81ff8033e0caa06a8804ac019c012b04d1004ac15c4012b04c5004ac15cc012b0245004ac03bc012b056b004ac0074012b017b004ac11fc012b0531004ac0f94012b0507004ac14dc012b0603004ac1b04012b06bf004ac1554012b0881004ac1774012b05ff004ac017c012b04a5004ac1fc4012b053b004ac158c012b0677004ac0424012b0117004ac098c012b079d004ac179c012b0735004ac0954012b00e5004ac13d4012b0529004ac143c012b00950067c0e2c0abd) (ReplayFast.packedGroup 3 0x263007ec03f4029f053100a7c11fc029f04c500a7c1294029f057300a7c147c029f088100a7c0914029f01b300a7c06dc029f034500a7c095c029f013d00a7c1544029f05f500a7c151c029f073500a7c1b6c029f000f02af403f6016600fd81f2803f60a6e00fd807e8053e093204ea8059c019c0167067d0059c19d40167001d0059c0f94016705410059c141c016705370059c180c016700070059c15640167056d0059c02cc029f069b00a7c1a94029f053d00a7c157c029f054b00a7c030c029f06d700a7c1b24029f054300a7c151c029f054900a7c053c0333083f00ccc03e4033300f100ccc17fc033302f902aa4053e0ada014f82b58053e028e014f80618053e07ca014f82838053e0a6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14f83608053e0d7e014f82988053e08fe014f82628053e094a014f82b98053e0a3e014f80778053e048a014f80cb8053e0fe2014f80db8053e0bde014f81328095a01fb056b007ec007401fb0571007ec05ec01fb00b3007ec019c01fb0675007ec141c01fb0537007ec180c01fb0007007ec156401fb06c1007ec1afc01fb0109007ec070c01fb) (ReplayFast.packedGroup 1 0x14f81f28053e0a82014f829b8053e0a0e014f807e8053e0f0a014f83648053e0a8e014f82b58053e003a014f82b88053e02f6014f80598053e00ce014f833a8053e0c06))))
def a7 : List (Nat × Nat) := [(51,0x10107983801900bc050812008203b), (74,0xdb85f01f80f306402f410007102e012007801b), (87,0xdb85f82f016009b04b823811007c03cc1e20e0064026412c09004001fc0b804802080ec04001d), (89,0x10107983c01c00c8050812008203b), (103,0x10107e03e01e60ee070032018004801d808003a019), (107,0x14108083f41f20f307003201700710278120060020), (126,0x28210107e03cc1c00c8050812008203b), (152,0x2e016008e04601e60f0070033c1900c00508260100079027812008a04101e00b403c01d), (167,0x2020fc07c83cc1c00c8050812008203b), (190,0x1c00b004702300f3070032014209104001e40b804801e00e003c01d), (202,0x5801e60c805c01fc0c205c0278120040011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd80e5803f60a560198804cc098c01330117004cc042401330571004cc15b40133056b004cc14dc01330603004cc03f40133079d004cc04cc0133017b004cc026402d7054700b5c1b2402d7054100b5c0f8c02d703df00b5c132402d7057300b5c03bc02d7024500b5c095c02d7025500b5c17d402d705eb00b5c14a402d701ed00b5c1cd402d700e500b5c157c02d704f500b5c143c0719009982b58026602f60099836b802660a8600998298802660386009982b6802660a6e009982a9802660a5e009980a380266036600998394802660f020099828f802660c2a009980cb80266031600998308802660ae6009980b6802660992009980b5802660a820099827f802660d920099804c81522026700fd0099c1b5c026705450099c1e74026705310099c098c026701170099c15c40267056d0099c00740267056b0099c14dc026706030099c1b04026706bf0099c1abc026706b70099c155c0267013300cdc151c0337056900cdc1b24033707e700cdc1f240337054100cdc1aac033703e300cdc0f74033703df00cdc13240337057300cdc03bc0337024500cdc066c033f04a500cfc147c033f088100cfc19ac033f019f00d1c14840347085100d1c0c6c0347050100d1c0b04034700e300d1c157c034705eb03964067e04c6019f80e18067e0ae2019f82b58067e04aa019f80d98067e03da019f828e8067e02a6019f82af8067e103e055080cdc15c40337024500cdc09e40337026300cdc08740337011700cdc15b40337055b00cdc154c0337052f00cdc1ae4033706b700cdc149c0337047b00cdc216c0337019300cdc06340337016500cdc09540337025900cdc05cc033701af00cdc18fc0337061100cdc084c033701cb00cdc07ec033701f90312405960a52016580f6805960abe0165816081d42026700fd0099c09e4026705710099c15b40267001d0099c15ac026705370099c001c026705590099c04cc02cb04c900b2c15cc02cb00ef00b2c091402cb01fd00b2c065c04d9013382ab804ce0dae013382a2804ce043a013382b8804ce0ada013382b5804ce0a6e013382a0804ce09d201338364804ce0a92013380a7804ce0ac20133805d804ce110e013383ab804ce0a4e013380f6804ce0abe013380998059603d601658351805960cd60165834a805960ace016580768059605820165829080c6a026705570099c14c4026705710099c15ac026706c10099c1afc026708810099c04cc02cb052100b2c05dc02cb056700b2c129402cb067500b2c19e402cb02c1018d4053e08a6014f829a8053e0d86014f83608053e0926014f81e8812d2026708810099c15540267056d0099c15ac026701470099c0874026701c30099c15c4026705370099c156c026705530099c14bc026707290099c06cc026707810099c062c0267013300a7c0594029f061100a7c072c029f019900a7c1574029f069300a7c222c029f014f00cdc1a8c0abd0199806380666041601998106806660c4e019980e98066603c2062480a7c15ac029f056d00a7c051c029f01c300a7c1ca4029f013300a7c14c4029f021d00a7c1b04029f06bf00a7c1ae4029f06b700a7c1294029f00ed00a7c149c029f00c900a7c11ec029f021300a7c1544029f018f0024403f604c600fd8088803f6021200fd82b8803f60ada00fd800e803f60ad600fd829b803f60c0600fd8003803f60ab200fd829c803f60a7600fd82a5803f60efa00fd8074803f60eca00fd829e803f609d200fd829a803f6029e00fd8281803f602f600fd807e806660ad201998229806660fd601998295806660926019982b0806660176019980cc8066e00a2019b82fa8066e0bba019b812b8066e0aaa019b806f8066e05e2019b80558066e09ee033080ccc001c0333050100ccc0374016500fd829b803f60a7200fd829d803f60eca00fd8274803f60a6a00fd8344803f60eee00fd8298803f6043a00fd80e1803f60ada00fd82b5803f60d8200fd835f803f60d7600fd835c803f60d6e00fd83a6803f6028e00fd8394803f6036600fd8291803f60a3e00fd83f5803f6094a00fd8445803f601fa01998295806660a4e019982af80666092e019981098066608f60199836d806660ce2019981cd806660a52038e80a7c14dc029f053900a7c14ec029f076500a7c13a4029f054b00a7c14f4029f055900a7c1df4029f021d00a7c070c029f011100a7c15b4029f056b00a7c1b0c029f055700a7c1c64029f030f00a7c1a64029f050f00a7c02cc029f056900a7c051c029f00fd00a7c147c029f088100a7c06cc029f066b00a7c1484064100fd82a5803f60a7a00fd829d803f60d1200fd829c803f60eca00fd8298803f60d8200fd835f803f6094a00fd82938019a016705350059c1564016704530059c1fac016703330059c14ac016704930059c13dc016705610059c02ec0155006782b68019e0ad60067829b8019e1116006784438019e0abe006781bc81582003b056b000ec14dc003b0603000ec001c003b0559000ec141c003b03e5000ec1504003b001d0033c019c016706750059c19f4016700b3007ec03f4029f04bf00a7c1a6c029f04d100a7c1a94029f057300a7c14f4029f056f00a7c1f44029f055f00a7c03bc029f054b00a7c20fc029f06c900a7c0424029f010500a7c041c029f01c300a7c09e4029f054700a7c1524029f014f00ccc13fc0333034500ccc0be40333030300ccc1544033304f100ccc05240333000f00ccc03040055014f82b98053e0ad6014f80cb8053e0c02014f82818053e0a82014f82838053e0aa6014f82978053e0aaa014f81ad8053e0bba014f80b48053e0f96014f80be8053e0082014f80da8053e0b9a014f80ba8053e02e2014f827e8053e025a014f81358053e044a014f81118053e0072014f80ad8184201fb00b3007ec0f9401fb0541007ec141c01fb0537007ec001c01fb0559007ec1b0c01fb06c1007ec03f4029f078500a7c1b24029f054900a7c053c033304eb00ccc1f640333053500ccc12640333088500ccc145c0969) (ReplayFast.packedGroup 4 0x51c1abc014707970051c1534014705450051c1adc014706ab0051c14d4014706e90051c15bc014706010051c045c014701150051c04440147056d0051c180c014700070051c1564014706b50051c1af4014705570051c03f4014705690051c114c0147014f0051c1fac014705610051c14ac014700bb0051c03ac014708770051c13dc014703310051c0ccc014704fd0051c14040147030d0051c1b7c014702f50051c158c014705e70051c039c014700a3006a403f60aae00fd8357803f60f2e00fd82a6803f60a8a00fd835b803f60d5600fd82b7803f60c0200fd83e8803f6038600fd82b8803f60ada00fd82b5803f60c0600fd8003803f60ab200fd835a803f60d7a00fd80a3803f601fa013380b9804ce02de01338099805ae035a016b80b4805ae10d2016b82aa805ae0e4e016b8186805ae0cd6016b8182805ae0cae06de8099c051c026705710099c15bc026706390099c098c0267023f0099c070c0267055b0099c154c0267052f0099c1c0c026702330099c0644026701d10099c0754026701d70099c18440267055d0099c072c026701650099c189402670247012c403f60ae200fd831c803f604c600fd810e803f6038600fd82b6803f60ad600fd8301803f60ab600fd82a9803f60a5e00fd812b803f604a600fd80d9803f60e5200fd83c0803f6049200fd80b2803f602c600fd8291803f60c2200fd82ae803f60fd6))
def a8 : List (Nat × Nat) := [(14,0x8083cc1c00c8050812008203b), (51,0xb804041f80f307803801b00c806002ec1700ab034013c090041), (76,0xa084041f80f907983c01c00c80240104076020), (81,0x14107f83f01f00f307803801900c105f02f01700b0050021010004802080ec04001c), (89,0x25c0ff079833c1900be05002680e204802080f805401e), (167,0xff079833c15e09f), (178,0x1e60cd064030415209d03e81c40da048), (204,0xb805881e008003e81c80e206e0280104052022)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19b00d4c1aac035301a900d7c15a4035f01ad00d7c03bc035f00eb00d7c15cc035f014f02b0406b60d6a01ad835e806b60ff601ad8412806b60aba01ad82a8806b605a201ad821081ce2035306af00d4c14dc0353056b00d4c01dc0353078500d4c1b5c0353054500d4c1adc0353076900d4c1f9c035306ab00d4c001c0353055900d4c0f84035303dd00d4c066c035303e300d4c15c40353017b00d4c180c0353014700d4c068c035304c900d4c15bc035307d100d4c0364035304ff00d4c03c40353010300d4c0694035300bb02b0403c6000e00f182ac803c601d200f18078806a605e2056280d2c180c034b000700d2c1fec034b082500d2c1574034b055100d2c1fe4034b02c70408403660ae200d9831c80366000e00d982ac8036607c200d981ee80366033600d982b58036602f600d9803b803660a0600d9829b803660c0600d9835a803660d5e00d982aa803660bba00d980b48036605da00d983b380366036600d983eb80366037600d980e0803660a1200d980288036601b205f680d1c051c0347057300d1c03bc0347024500d1c07f40347019700d1c09b40347027b0394404ce003a013382b5804ce000e013382ac804ce0d6a01338357804ce0d6e0133835e804ce0aae013380998068e00fa01a3803d8068e0aa201a382aa8068e0cd601a380518068e0dae01a382a28068e031e01a380d1806960ed201a581f18069607be01a583f380696063601a58192806960d5601a581fa80696061a01a583fe80696059a06de80d1c001c0347055900d1c00740347056b00d1c04cc0347007d00d1c15440347055700d1c01ec0347055500d1c028c0347009900d1c15b40347053700d1c180c0347054100d1c13a4034704e500d1c1b240347069500d1c15240347014f00d1c1584034700bb00d1c03ac034700ff00d1c17e40347019b00d1c0f3c0ac5013382ab804ce0132013382b6804ce0a6e01338301804ce000e013382ac804ce0d5e0133835b804ce0f0a0133836b804ce0a8a01338066804ce0ed2013381f0804ce07c6013381ee804ce0fce01338355804ce026601a382b48068e033601a3842f8068e01de01a380758068e0ae601a380a781582033706c500cdc1b04033705f900cdc17fc0337056300cdc1554033702f101dc404ce0d5e0133829b804ce0132013383c2804ce0dae013382a2804ce0d6e01338066804ce0ed2013383f3804ce0d560133828d804ce07be013381ee804ce07c6013381f0804ce0a86013382ab804ce0ae2013382b6804ce003a013382b5804ce0c0601338003804ce0ab2013382ad804ce0aa601338297804ce028e013382a7804ce0266019b82b78066e0fa2019b82778066e0c02019b831c8066e0a6a019b80b68066e02d2019b80b58066e02e6019b80b78066e033601a382918068e0d9e01a383818068e03a201a380ea8068e03ae01a380dc8068e048201a381328068e0aba01a380cf8068e02ca01a383128068e048e025880cfc13fc033f01c700cfc072c033f060b00cfc1844033f05c700cfc225c0081019b83578066e0f0a019b836b8066e0a8a019b835b8066e0d56019b82b68066e000e019b82ac8066e0d8a019b83608066e0d76019b835a8066e0d72019b835e8066e0fd6019b82958066e092e019b80c88066e01d2019b80788066e0ac6019b81dd8066e05ea019b81ca8066e0dbe019b818680cca0323078500c8c1b5c0323054500c8c180c0323000700c8c1fec0323082500c8c040c0323055d00c8c1544032307f900c8c030c0323018f00c8c0fdc0323075102af405b60aae016d835a805b60d7a016d82aa805b60cd6016d83dc805b6060a016d832b805b60dbe016d8186805b60566032480b5c15c402d7056f00b5c18e402d7056b00b5c06cc02d7024100b5c099402d7023300b5c094c02d701d700b5c05940ab9013382b6804ce0ad6013380a3804ce0d5e0133829b804ce0132013383c2804ce0dae013382a2804ce0d6e01338066804ce0ed2013383f3804ce0d56013381f0804ce0ae201338301804ce0d820133835f804ce0a6201338264804ce0ae601338077804ce03fa013380cb804ce0ff601338447804ce0aba0133813d804ce04fa013380b2804ce036a01338109804ce0a3e0133829381292019b05370066c0264019b07850066c001c019b05590066c1504019b04e90066c1b24019b08850066c1524019b00eb0066c053c0ac10099800e802660ad600998003802660ab20099835a802660d5e0099835b802660d7a0099810e80266013200cd803e8033600ee00cd803d803360aa200cd82ab803360aaa00cd833580336014600cd836b803360a8a00cd80c780336019a013383b4804ce07c6013381ef804ce0fce0133818d804ce064a01338355804ce07ea01338186804ce0ffa0133816681b7a019b05570066c1544019b06d70066c1514019b018f0066c150c019b066b0066c15c4019b056d0066c15ac019b05370066c1ad4019b06bd0066c1504019b04e90066c1b24019b05470066c1524019b014f0066c0b44019b05610066c02ec019b07570066c07ac019b01ed0066c159c019b055f0066c0fbc019b04210066c1a8c019b02e90066c0c94019b02a10066c0c340dbd00a383358028e0d8600a383598028e0d5e00a382a58028e019a00a3838c8028e0a7a00a382908028e089200a381648028e077e00a381e080c9201330263004cc070c01330109004cc15c40133056d004cc00740133056b004cc14dc01330603004cc001c01330559004cc154c0133052f004cc1abc013306b7004cc02640147056f0051c1394014704ef0051c18e4014706f10051c1e5c014707690051c0f84014703e30051c0f74014703df0051c152c0147054d0051c1f9c014705430051c1514014706ab0051c028c0267017b0099c1dec026702530099c07b40267055f0099c03f40267013300b5c147402d7014700b5c054c02d7056900b5c154402d702d100b5c0af405c9013380d9804ce0f02013380b1804ce0c22013380ae801ba01fb05e1007ec17140e69) (ReplayFast.packedGroup 3 0x14700d7c070c035f055700d7c0264035f001d00d7c14dc035f000700d7c1564035f06c300d7c14e4035f053b00d7c152c035f077d00d7c1c64035f00e900d7c14f4035f03c100d7c0334035f013300d7c15bc035f01a900d7c1484035f079300d7c06cc035f052300d7c05a4035f033500d7c0bc40aa901a9810e806a6038601a982ab806a60d4e01a980aa806a6064201a98294806a60cd6003a8099c1a2401ad00cd806180336017600cd82af8033606f20560804cc15b40133001d004cc15ac01330537004cc180c01330007004cc1564013306af004cc1adc013300990066c04cc019b00770066c1e14019b00cd00d4c1b5c0353076900d4c0f84035303e300d4c0f740353054500d4c1f9c0353))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11b829b8046e0aa6011b82978046e0a62011b825e8046e0ae6011b80778046e03fa011b80cb8046e0d96011b81368046e0e52011b80da8046e0c32011b830e8046e0a42011b830b8046e0c22011b80aa8046e0312011b80ef8046e0a52011b80c18046e041a011b81098046e023601b18063806c60a4e01b1831780762035f056d00d7c15ac035f) (ReplayFast.packedGroup 1 0x11b82b68046e0ad6011b80a38046e04f2011b810e8046e0386011b804c8046e0aae011b83538046e0a66))))
def a9 : List (Nat × Nat) := [(76,0x10107e03cc1e00e0064012008203b), (81,0x6dc1f80f3070028013e09d04c824407601c), (102,0x7983201760ab0388120082031), (108,0x2020fc07983801900c104c02100f2050024010407601d), (120,0x798320170099024010407e03b), (126,0x8e01f40c204501e008003a005), (141,0x5042020f907983c01c00c8062813c09004502080ec04001c), (153,0x14108083f41f20f3070032016e0710278120060020), (181,0xfc07c03cc1c00cd064030413a08003881700b005002400f0070020), (182,0xf306c03341900c105e02e014009f0420120038018), (200,0x14007983341900c105802bc13a080038818409004101f00ec070020), (205,0x79832017c0b804f8120082039), (207,0x5e02c611807c02000f207403901900b405802a013009004501c0080032012), (209,0xfe079832010007d03881840b804f0240104076020), (210,0x2800f306c03341900c105802bc100071030812008203e01d80e0040018), (212,0x28210107e83cc1e00e006e03201800be05b828013405002400c004001c), (214,0x140079833c19a0c8058028013e080038818409004101f00f0070020), (215,0x36e14108083cc1e00e0064030009e04802080ec04001c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d7009ac14a4026b055d009ac06f4026b03cf009ac158c026b05e7009ac0704026b0691009a407060c0201c18084807060ad601c1803b807060aaa01c180df80706024207ac809ac158c026b0561009ac0414026b056b009ac01dc026b0533009ac154c026b06c3009ac1afc026b052f009ac13fc026b013500e0c1484038304ad00e0c19f4038306a500e0c0bfc0383055f00e0c13c4038302ab00e0c15440383000f0015404d60c02013580e1804d6022a01358088804d60f26013580d9804d60f02013580c5804d6026a01c180b180706046201c1830880706015201c180688070602b601c182ea81cf2037f01c300dfc041c037f056b00dfc154c037f052f00dfc1554037f05dd00dfc05a4037f078b00dfc00f4037f01b300dfc170c037f017500dfc05c4037f060b00dfc05740c2101bd82b0806f601d601bd80e1806f6022201bd8084806f60ad601bd803b806f60a0601bd8301806f6000e01bd82ac806f60aa601bd8361806f60d6601bd835a806f60a5e01bd8357806f60d6e01bd83f5806f6080e01bd8205806f6082201bd8199806f60a0201bd8189806f60cc601bd8321806f60d5601bd828d806f6080201bd8290806f60f2601bd80d9806f60f0201bd8028806f6031601bd809a806f602c601bd8377806f60c2201bd8055806f60c6a01bd81288093a0377056d00ddc15ac0377014700ddc0874037701c300ddc01dc0377053700ddc12f40377057300ddc07f40377019700ddc20340377072900ddc159c0377052100ddc06c4037700d700ddc08340377067500ddc14a402a901b18289806c6018e01b18064806c6018601b182ae806c60aa201b182af806c605a201b18375806c60d4a01b18338806c6057a0388801dc15ac0077011b001dc01dc00770099001dc15b40077001d001dc14dc00770603001dc001c00770559001dc1b14007706c1001dc1afc00770539001dc14ec0077054b001dc1ddc0077077d001dc1e14007700e9001dc17e400770765001dc14f400770109001dc041c00770111001dc070c0077021d001dc08fc00770279001dc1a6c007701a9001dc06bc007704bd001dc1f2400770133001dc15a40077003b00d8c13fc036302f100d8c0ef4036300ad00d8c19b40363068100d8c1924061100ad8285802b60ae600ad8003802b60ab200ad835e802b600da00ad8291802b605be00ad819c802b60e6e00ad81b2802b60ac200ad80ff802b6015a01b1806f809b200db03350036c0cc400db02d7039b400ee097a003b82b9800ee0eee003b83e4800ee0a62003b82a5800ee0a7a003b834d800ee0efa003b829d800ee0a06003b8299800ee0ada003b82b5800ee0a6e003b8361800ee0d82003b835f800ee0d72003b835b800ee0aaa003b8440800ee0bba003b8252800ee0a4e003b823d800ee00da003b80ff800ee0ac2003b816d800ee0e3a003b8035800ee0abe003b82a8800ee02a6003b8007800ee007601b18026806c60a5201b18290812b2035f054b00d7c14f4035f000700d7c1564035f077d00d7c14ec035f056b00d7c1b14035f06c300d7c1b04035f06b500d7c1af4035f07d100d7c00d4035f04ff00d7c1a1c035f02f100d7c0c04035f030500d7c0ef4035f064700d7c1964035f073700d7c1b7c035f03c300d7c199c067101a98063806a6019201a98061806a6017601a982ae806a60aa201a982af806a60ac201a9816781c7202370099008dc14cc0237056d008dc00740237056b008dc14dc02370603008dc001c02370559008dc1abc023706b7008dc155c023706a7008dc046c035306f100d4c1e5c0353076900d4c0f84035303e300d4c0f74035304c300d4c13540353054b00d4c1534035307e700d4c066c0353057300d4c15bc035307d100d4c01c40353054500d4c1aac035300ef00d4c11040353016d00d4c0554035304ff00d4c01ec0353016900d4c0ff4035303f700d4c21740353031b00d4c041c0353067f00d4c13ec0353003d00d4c13c40353079f00d4c15440353000500d4c0dc40ab9011b804c8046e0aae011b83538046e003a011b82b58046e0a6e011b80038046e0ab2011b83628046e0d86011b835f8046e0d5e011b835b8046e0a82011b808d806a600fa01a9803d806a60aa201a982aa806a60cd601a980c4806a60dae01a98364806a60a8a01a982a3806a60a9201a980c7806a605a201a9818d806a6064a01a98220806a60d5601a9832a806a60c9601a98340806a605d201a9834a806a6080a01a98203806a60fa201a98273806a6060e01a9829a806a6065207ea80c4c19ac0313053b00c4c152c0313077d00c4c1c64031302f100c4c14f4031303c100c4c0ce40313071300c4c0b840649011b82a08046e0132011b829b8046e000e011b82ac8046e02360189841f806260f0a018980778062601d601898364806260ae6018982b080626029e0548808dc150402370557008dc02640237056d008dc00740237056b008dc14dc02370603008dc001c02370559008dc1b0c0237010f008dc04440237011b00c4c151c0313056900c4c1b240313053900c4c14ec0313054b00c4c1df40313071900c4c03a40313053d00c4c143c031303c100c4c0334031300b300c4c15cc0313018300c4c159c0313014d00c4c06a40313052100c4c1e4c0313052300c4c0ccc031304f700c4c0b6c0313056100c4c07fc0155018382ab8060e0d4e018382208060e02aa0183818f8060e0a52018382438060e09ea0183804e8157a0237021d008dc070c02370541008dc026402370557008dc1a9c02370533008dc15b40237056b008dc14dc02370007008dc15640237055b008dc154c023706c3008dc1afc0237052f008dc051c023701af008dc1b5c023706c9008dc150c02370545008dc15240237011b00c1c15bc030704e700c1c053c0307056100c1c02ec030700eb00c1c221c0307075700c1c0744030701d500c1c14a4030704ad00c1c14840307044100c1c1e4c030701b300c1c1e040307056700c1c062c0307016300c1c1844030701e300c1c072c0c49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6650189404d604f2013580e1804d60ad60135808d804d600ee0135804c804d60ada0135829b804d6000e013582ac804d60d8a01358360804d6028e0135809a806f607c201bd81ee806f6098601bd826a806f60ae601bd82b7806f601de01bd80cb806f60d9601bd8381806f6044a01bd80b4806f60ac601bd82aa806f605e203b8809ac15b4026b056b009ac051c026b021d009ac00ec026b06d7009ac1514026b0543009ac1e74026b011b009ac0264026b0533009ac0074026b0537009ac001c026b0559009ac1504026b06c9009ac1524026b01bb009ac15bc026b07d1009ac139c026b0535009ac114c026b014f009ac1584026b00bb009ac03ac026b0887009ac0804026b0757009ac0754026b) (ReplayFast.packedGroup 2 0x1d382818074e0ab201d383598074e0d6a01d382aa8074e0bba01d380b48074e008201d3801e8074e09fa01d382788074e037a01d382918074e05be01d383818074e067201d3828e8074e02a601d382808074e062601d383318074e0f3e055080dec1acc037b06b500dec0cd4037b033100dec1404037b))))
def a10 : List (Nat × Nat) := [(29,0x1b708083cc1e00e0064012008203b), (54,0x1bc0cf05f02ec1440a004f825810801e), (86,0x5f825c0fe079833c1900be05d82dc14e0a004b021010007102400f8076030), (141,0x10107983c01c00c8024010407601c), (154,0x28210107983c01c00c8027812008203b), (193,0x9603f41e60cd064028013404801e00c005401c), (196,0xdb83e81780a004f827413209101d8078038018), (212,0xdb83cc19009f0388120082031), (215,0x36e17808e04601f00f307003201780a004001c409003c01d80e004001d), (216,0x7e83cc19e0cd064031414009f0388120082031), (221,0xa084041fa0f907983c01c00cf064031414009f027812008201d), (222,0xf306f02f81740a004f827012c01e), (223,0xa083cc1c00c804c02000f2064028013009004501c00dc04001d), (224,0x5041e60e0064026010007903681900a0048022810406e01d), (233,0x2c0118079833c1900be05d02c014009803c81c40c204801c008003c01d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d80e18023604c6008d813c802360126008d82818023602f6008d82228023601f6008d836b802360f3a008d82a1802360a8a008d808d802360ade008d83e8802360c02008d831c802360ef6008d81298023604ae008d8294802360c56008d812280236048e008d82b9802360932008d826680236019e008d82a0802360aaa008d8364802360a92008d83ec80236029e008d83f5802360ac2008d828b80236079e008d82b1802360bce008d804b80236026a008d8348802360aba008d805b8023600fe008d80698023601aa008d8113802360452008d827e802360c4a008d8183802360396008d80fb8023609e2008d830880236011a0119808c804860bca01f2804bc001c012f0559004bc0914012f0573004bc053c012f0529004bc05ec012f0503004bc1aec012f06af004bc1adc012f06bd004bc19f4012f067f004bc13ec012f066d004bc1cd4012f05f7004bc0144012f06ab004bc13d4012f0121004bc025c027b00db009ec107c027b0401009ec157c027b03f1009ec0dfc0715011b801d8046e0ad6011b829b8046e09be011b82628046e0a82011b82b98046e0d92011b80778046e0a8e011b82a48046e032e011b84478046e025a0728807dc15ac01f70571007dc05ec01f70503007dc14dc01f70007007dc156401f7053b007dc152c01f700fb008dc15bc023707d1008dc18e4023707b3008dc095c02370555008dc1d8402370687008dc0bc402370051008dc13ec060900fb8003803ee0ab200fb83be803ee0a7600fb82b5803ee02f600fb829b803ee098a00fb802f803ee0ae600fb828f803ee110200fb8404803ee036e00fb8178803ee0a0200fb829180cd2012702790049c098c0127023f0049c041c012705710049c00ec0127001d0049c15ac012705370049c180c012700070049c1564012705530049c1b14012706c10049c14bc012706af0049c1adc012700fb0049c1b5c012705430049c15140127011b0049c15bc012707d10049c1804012706390049c024c027b0769009ec0f84027b03dd009ec0f7c027b04cd009ec1f9c027b0573009ec1aac027b00ef009ec0914027b051b009ec05b4027b0821009ec1c24027b0259009ec13fc027b0169009ec05cc027b016f009ec0894027b0223009ec18ac027b0611009ec158c027b03b9009ec0574027b04fd009ec182c027b05c700204024e0ae20093807d8024e0236009383e88024e0dae009382a28024e0a86009383ce8024e0aae0093808b8024e0076009382968024e003a0093829b8024e0c06009380038024e0ab2009383578024e0d6e009382a08024e09d6009383648024e0a6a0093824c8024e0a8e009382a48024e0fb2009380a78024e0fd6009382b08024e0a2e009381e78024e0ac6009382f38024e0126013d82aa804f60cd6013d809a804f60cea013d833b804f60132013d8280804f60652013d8073804f6060e013d8287804f6011e013d8325804f60abe013d8355804f6090a013d816080e2a026b06b1009ac1ad4026b06b9009ac1abc026b06b7009ac1af4026b0305009ac0bfc026b032f009ac0bbc026b064b009ac1f84026b06df009ac1aac026b03f1009ac107c0835009382b08024e0ade0093831c8024e0c020093811f8024e0386009380888024e020e009382b58024e000e009382ac8024e0ab6009382a98024e0a5e009380b48024e04660093811a8024e0c5e009383148024e04520093809a8024e0a3a009380a48024e025a0093809e8024e0286009380978024e0aa2009380db8024e0ace009381688024e0576009380b98024e02de009381728024e033e009382898024e0c4a00938049802aa026b0629009ac149c026b01c3009ac0434026b01b5009ac06cc026b018b009ac05cc026b0177009ac1844026b015d009ac077c026b060b009ac076c026b05c3009ac1724026b050d009ac02dc026b007f00464046e0dae011b82a18046e0f3a011b813c8046e04c6011b80e18046e022e011b801d8046e003a011b82b58046e0a6e011b83018046e0d82011b835f8046e0a62011b826f8046e08fe011b82628046e0a82011b82b98046e0d92011b80778046e048a011b82a38046e0a92011b80cb8046e111e011b84308046e025a011b82b38046e036a011b828f8046e00be011b82528046e0ac6011b833a8046e0bce011b843d8046e0a0200e2807dc155c01f7023f007dc041c01f70571007dc00ec01f7001d007dc15ac01f70537007dc001c01f70559007dc1b0c01f70539007dc14ec01f7054b007dc1c6401f705f9007dc14f401f703bf007dc0f0401f70099007dc13ec01f7066b007dc155401f70881007dc017c01f7056f007dc18e401f70169007dc08d401f708290020402660d660099835780266064200998192802660a4200998164811220077056b001dc14dc00770603001dc1abc007706b7001dc15b400770099001dc046c00770077001dc00ec01f706d7007dc151401f70135007dc06f401f7056f007dc180401f700fb00e9c1da403a703e300e9c0f7c03a704c300e9c1f9c03a7057300e9c1aac03a700ef00e9c1fec03a7082500e9c040c03a7055d00e9c154403a700c300e9c157c03a7067100e9c0af403a7048701c4403ee013200fb82b5803ee023600fb803b803ee026a00fb80de803ee0ade00fb8300803ee007600fb829b803ee0a8200fb8273803ee0d9200fb807d81522037b053700dec1354037b04bd00dec20fc037b00ef02b9404d60076013583ce804d60ad60135808d804d600ee01358281804d60132013582b6804d6003a0135829b804d6000e013582ac804d6020e0135808a804d603860135813c804d6026a01bd82a3806f60ad201bd8364806f60a8201bd81f0806f607c601bd81ee806f6098601bd826a806f6033601bd82b9806f60ade01bd8077806f603a601bd80f1806f60ac601bd82f3806f6044a01bd8069806f601a201bd8285806f609fa01bd80de807a60a4601e9816f807a604d601e98295807a603fe01e983d28158203c706c500f1c1b0403c7077100f1c0bc40771) (ReplayFast.packedGroup 3 0x4fd0067c1b7c019f030d0067c0acc019f00990067c0c7c019f04fb0067c1484019f00410067c096c04ad009782b78025e0c020097829b8025e0f0a009782a08025e09d6009783c18025e0d92009782b08025e029e05488049c00ec0127001d0049c14dc012700070049c1564012704df0049c1314012705730049c03bc012707f10049c1e44012705150049c17e4012705fd0049c17fc0127019b0049c158c0127055d0049c1554012702fb0049c0f340127066b0049c1584012706e30049c02e40aa1008d82b8802360076008d829680236003a008d82b5802360a6e008d830180236000e008d82ac802360ab6008d82a9802360d66008d8297802360d5e008d808480236021a008d808980236022a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1835b802860d5600a182b7802860c7200a182ab802860f3a00a182b580286000e00a182ac802860aaa00a180b480286019e00a182b1802860bce00a1811280286046a00a1813f80286047a00a183d48028604e200a18072802860fde00a1805081582019f06c50067c1b04019f06b50067c1af4019f07710067c0eec019f03b90067c197c019f) (ReplayFast.packedGroup 0 0xa182b8802860ae600a18122802860d5e00a1836b802860a8a))))
def a11 : List (Nat × Nat) := [(29,0x8083cc1e00e0064012008203b), (70,0x28210107e03cc1c00c80240104076020), (73,0x5002020f9079838019009d0240104076020), (75,0x14008083f01f00f3070032018009f0240104078020), (76,0xfc07983801780a004e826812801c), (80,0xdb03f81f80f807983c41c00c806082f81780b8050026010808002400f807803b01c00c404001c), (103,0x1b607e03cc1c00cd06082f81780b805b828013e09d04c021010007d03d01d00b003c01c0080038019), (241,0xdb03cc1820be05c02dc13e099)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d80e28023606f2008d8312802360ac2008d80fd802360456008d804081c7a0077054b001dc14f400770539001dc03a400770571001dc007400770603001dc001c00770559001dc155c00770343001dc0c3c00770699001dc00ec011b04dd0046c132c011b04330046c15bc011b05730046c0914011b02250046c2084011b07430046c1484011b0523044a400ee0d86003b8003800ee0ab2003b82ab800ee0e32003b8287800ee0a96003b829e800ee0d32003b8187800ee003a003b81a1800ee0a72003b829d800ee0eca003b8074800ee0efa003b82b8800ee0a6e003b8301800ee0d76003b835c800ee0ada003b80d4800ee0052003b801d8023609da008d829a8023608a2008d8059802360fd6008d8199802360a56008d81c98125a0077056d001dc15c400770537001dc156c00770553001dc14bc007704c7001dc10e400770573001dc008c00770245001dc149c007707b7001dc0964007706ff001dc084400770255001dc19040077063f001dc1474007701fb001dc14840077061f001dc1f1c007705230368400a60aae002980f5800a603da002982b3800a60abe0029821e800a60582031e800ec001c003b0559000ec1b0c003b056b000ec007400530029001dc01f400770077001dc01ec00770551001dc155c00770555001dc00ec011b054b0046c1c64011b01890046c0efc0a79003b82b5800ee0052003b803d800ee0aaa003b803b800ee0aae003b803e800ee0076008d800e80236000e008d82ac802360d5e008d835b802360dae008d82a2802360112008d82a4802360d92008d83f3802360a82008d83558023607c2008d81ef8023609be008d83e8805b2011305510044c1b5c011305450044c063c0113079d0044c001c011305590044c1aec011306b50044c1abc011306b70044c1af4011304270044c0b44011302e90044c0b940113064b0044c0a84011303a50044c0ebc011306ab0044c1b7c011305610044c157c011304f30044c0c34011303f10044c023c011303830157400a600760029800e800a60a6e00298003800a60ab2002980148022609b20089825f80226091a00898268802260a82008982b9802260ade008983e88022601de0089830080226107e0089808380226021a0089808a8022603860089813c80226012e008982ab80226011a0089836b802260d92008982a1802260a8e008982a48022600720089827f80226011200a182908028602aa00a1833a802860cfa00a181828028609fa00a18178802860ac600a182f380286044a00d08044c13fc011305730044c15ac011301970044c001c011305590044c156c011305530044c1b14011306c10044c14bc011301b70044c1ca4011301630044c0584011301490044c04b4011305510044c09b40113026b0044c092c0113024d0044c0884011302250044c08c4011306110044c158c011301cb0044c1a1c011302f10044c1894011303010044c0edc0113062d0044c13c4011302ab0044c142c0113008902ae400e60ae6003982b5800e6032e00398300800e60aa600398297800e60aaa003982ee800e602d2003983e5800e6036e00398020800e6036a003982e6800e602ea003980b8800e609fa00398096800e604d600398112800e6044600398308800e602b600388046c155c011b00ef0046c20fc011b02790046c08fc011b01c30046c0454011b01110046c0414011b01090046c1f44011b056f0046c14cc011b056b0046c180c011b00070046c1564011b06c50046c1b0c011b06c10046c1ad4011b06b90046c1af4011b05390046c14ec011b054b0046c1df4011b02250046c14f4011b07f30046c1a6c011b05210046c0234014305550050c1a1c014302f10050c0c04014303050050c0ef4014300af0050c191c0143050b0050c1964014302ab0050c1cdc014306df0050c0da40143037d01e1402360bba008d8046802860a020050804bc03bc012f083f004bc070c012f0541004bc14cc012f056b004bc1b0c012f06bf004bc1a9c012f04ad004bc1484012f0441004bc159c012f0093004bc1b24012f0547004bc065c012f014303944024e01de009382b58024e0c06009380038024e0ab2009383618024e0a720093829d8024e0a96009383be8024e0e32009381128024e0a7a009381e08024e011a009382aa8024e0cd6009383438024e05e203048046c1804011b01690046c1e9c011b01b70046c13f4011b0523019a400a60076002982b5800a60a6e00298301800a6000e002982ac800a60ae200298046800a60f0a002983ce800a60126002980bd800a60142002982b7800a6012e00298300800a607c2002981ee800a6099a002982b9800a601de00298122800a6104200298140800a604be00298130800a6005200a580f1802960ac600a582f380296044a00a58072802960f5200a581388029601a600a58052803560fde05608014c180c005300a10014c15bc0053056b0014c15c4005300930014c05ec0053003b0014c001c005305590014c0234005300970014c1334005305730014c0914005308210014c096c0053025d0014c14dc005306010014c03bc005301030014c1e14005307690014c1f9c005303e30014c140c0053001d0014c1554005300d90014c1774005301690014c1f2c0053051d0014c0134005304f10014c00a401ab04f5006ac1e7c0aa100a182b5802860ae200a180498028602f600a1829b80286011a00a183c280286007600a18301802860d8200a1835f802860a6200a1826f8028608fe00a18262802860a8200a182b9802860d9200a1807780286048a00a182a3802860fe200a180cb802860a2a00a182f780286094a00a1812b802860a3e00a18132806da012705370049c0234012707850049c1b5c012705450049c00ec0127001d0049c180c012700070049c1564012706af0049c1adc012705570049c024c0143056f0050c1f44014306010050c025c014307690050c0f84014303dd0050c0f7c014304cd0050c1f9c014305730050c1aac014300ef0050c040c014300a1006ac13fc02d9) (ReplayFast.packedGroup 3 0x6b70052c131c014b07c90052c008c014b05730052c149c014b047b0052c0914014b008d0052c05fc014b00a10052c15a4014b01fd0052c052c0e5500a182b9802860ab200a182a9802860a5e00a183a680286012e00a183a78028604e200a1830d802860c2200a180d58069a012f074d004bc14ec012f06b1004bc1ae4012f052b004bc07fc012f0561004bc210c012f02db004bc0bd4012f07e1020a402360ae2008d8122802360a06008d82a5802360a7a008d8003802360ab2008d83be802360a72008d82ad802360aa6008d8362802360d86008d82978023604aa008d841680236009a008d83ba8023603da008d80f08023603ce008d828080236012a008d8006802360dba008d82af802360786))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6af0013c0bb4004f064d0013c190c004f06530013c0ffc004f04030013c14a4004f05190013c0964004f020d0013c1ab4004f07610013c037c004f014f0013c1c6c004f05610013c009c015500af8281802be04ae00af83b080142014b05030052c15c4014b077f0052c15b4014b07770052c14ec014b05250052c14dc014b00070052c1ae4014b) (ReplayFast.packedGroup 1 0x4f05670013c1554004f05dd0013c15b4004f05030013c14f4004f05710013c001c004f05590013c1aec004f06b30013c1ad4004f))))
def a12 : List (Nat × Nat) := [(14,0x4041e60e0064012008203b), (19,0x37617c0b804b82380ff07e03cc1e00dc068032013009504001d00dc04c02400f807803b018008003a011), (20,0x3cc1c20c805e028013407d03881b409001c), (28,0x2fc16008c03f81e60e0067832013008003c813c09004101f008003c01d), (29,0x36e17e0be05c027412e08083f01e60c8024010407601c), (68,0x6d81e60f1067832014009d04c8120076010), (70,0x6dc2fc17c09704701f80f3064030010007f038817009003e01e00ec06002000e8050022006), (73,0x1b70b003cc1c00d8064030014009d04001fc0f205c0240104076020), (75,0x1b707983781a00cf06402e015209f03f81c40de048), (80,0xdb85f81fc0f306f034019e0c805c02a410007d03d01c40c005a02a012007c01e), (82,0x6dc2fc17c0b804b823810107e03e41e60f007083781b00d0064030009003e01e00ec06002000e8050022006), (87,0xdd85f02380fc04001f40e805c01e008003a014)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42b03fc403ee003a00fb829b803ee0c0600fb8003803ee0ab200fb829a803ee08a200fb8267803ee110a00fb82a0803ee0f0600fb828b803ee0d9200fb82b0803ee0fd600fb824981522008705710021c03540087056f0021c18e4008706010021c15b4008700270021c1b5c008705430021c14dc008706030021c001c008705590021c156c008706c50021c1b040087052f0021c041c008702630021c03ec008705730021c13b4008700ef0021c0914008703e10021c0f74008700250021c0964008700d30021c0884008702250021c0784008701e70021c158c008703b90021c1894008701e30021c13f4008701c70021c15540087006f0021c171c008705c30021403ee047e00fb8087803ee0ae200fb806a803ee0ade00fb831c803ee0c0200fb82b6803ee004e00fb836b803ee0a8600fb800e803ee0a4a00fb829b803ee0c0600fb8003803ee0ab200fb835a803ee0d7a00fb8228803ee099e00fb82a0803ee0d9200fb82a3803ee0a9200fb80a7803ee0ac200fb805d803ee01d600fb8100803ee01be00fb8005803ee09f200fb81a5803ee084a00fb8168803ee01f6011382908044e03020113823a8044e0ace0113828f8044e0466011380eb8044e0aba0113839c8044e055a011381d38044e05d2011382af8044e09ea011380f68044e011e009c807dc001c01f70559007dc0b4401f704f9007dc140c01f70561007dc080401f70263007dc087401f70111007dc043401f70109007dc15c401f70639007dc095c01f70253007dc07ac01f701ed007dc159c01f7055f007dc0af401f702e5007dc0ba401f703a7007dc13c401f7055d007dc075c01f70085007dc1cac01f705f1007dc04bc01f70051007dc036c0155000b82b68002e0ac2000b81008002e043a000b80888002e020a000b82ad8002e0aa6000b82978002e0aa2000b80a58002e0042000b81058002e041a000b80178002e0152000b80168002e03a2000b80ea8002e03c2000b8005803ee001a00fb82e7803ee0c4a00fb80e281b7201bf0263006fc087401bf0571006fc15bc01bf0639006fc15b401bf0525006fc001c01bf0559006fc156c01bf052f006fc155c01bf0343006fc036401bf0259006fc094c01bf0211006fc1bd401bf0247006fc092401bf0521006fc185c01bf01d1006fc075401bf0185006fc07340c4900d982ab803660a4a00d98358803660d5e00d980f58036603da00d982b3803660abe00d9821e80366083a00d9835180366058200d9823a80366063600d9828f803660cd60436806ac15b401ab0027006ac1b5c01ab0543006ac15c401ab001d006ac14dc01ab0603006ac001c01ab0559006ac156c01ab0553006ac1b0401ab06bf006ac1ad401ab052f006ac1af401ab0531006ac138401ab04c7006ac10e401ab0541006ac15cc01ab06c9006ac03bc01ab0245006ac151c01ab0549006ac224c01ab01fd006ac087401ab0263006ac09e401ab088f006ac068401ab019d006ac04ac01ab00d3006ac184401ab01cb006ac066401ab055d006ac1a4c01ab04a5006ac149c01ab072b006ac084c01ab0513006ac032401ab01eb006ac154401ab0567006ac10ac01ab02d1006ac0d2c0e7100d383208034e0c2e02568013c15c4004f001d0013c1494004f05370013c180c004f00070013c154c004f052f0013c14e4004f07850013c03a4004f05f90013c0444004f01170013c0874004f023f0013c098c004f02790013c00ec004f00270069c137401a704cb0069c15bc01a705730069c18e401a702450069c089401a7077b0069c208401a707430069c1ea401a708490069c148c01a7083b0069c184401a701ab00d34009e0a6e002783c28009e02220027808b8009e043a002781318009e04f20027801d8009e0226002780868009e020e002780848009e0a720027829d8009e0eca002782fc8009e01d2002780038009e0ab2002783be8009e0f12002783bb8009e0a960027800e8009e0c06002783628009e0d82002782b68009e0352002780138034e01a600d58276803560a6a00d58228803560fd600d582958035601aa00d983438036605e200d981de80366066200d982858036609ee00d981ca8036601520560806ac15c401ab056f006ac18e401ab0071006ac140c01ab0525006ac1ac401ab06af006ac155401ab05dd006ac1d2401ab0731006ac02bc01ab0567006ac142401ab0521006ac035401b30475006cc147c086d00d58295803560ada00d5835d803560d7200d5828e80356083a00d5821580356041600d5810680356092e00d582a88035603ae00d580f680356016600d582af803560eb200d581b080356073603748069c15b401a700070069c156401a7077d0069c14ec01a705710069c14dc01a706b90069c1adc01a704c70069c10e401a700230069c15cc01a705270069c11ec01a700d3006ac029401ab082d006ac025401ab0501006ac155401ab02f1019a402960ada00a58292802960a4200a580c08029608ea00a582b3802960a3a00a5820e80296041600a580fe815a2012b0571004ac20b4012b009500524034e0ae600d382918034e089e00d383a78034e03fa05688052c1774014b05710052c0914014b05030052c14e4014b004d0052c0954014b04f50052c0124014b05510052c1eac0119002780038009e0ab2002782b68009e03520027829b8009e0f0a002780888009e022e0027810e8009e04c60027813c8009e0076002782818009e0226002780868009e020e002780848009e0a720027829d8009e0eca002782fc8009e01d2002783be8009e0f12002783bb8009e0a96002782b88009e003a002783018009e0d8a0027835f8009e08d6002782368009e08c2002781a38009e0696002782338009e0aaa002782a88009e0bba002783d58009e014a002782b78009e09da0027831c8009e0e92002783988009e0a6a002782848009e0fd6002782958009e004e00d380598034e0eb200d383408034e0db600d382af8034e03da00d383b58034e0ec202588059c1574016701d70059c00140f5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x52f0013c1ae4004f06af0013c1adc004f00270021c1b5c008705430021c010c01f704dd007dc138c01f704cb007dc10cc01f7056f007dc150401f70573007dc18e401f706c9007dc03bc01f70245007dc151c01f70549007dc224c01f707d9007dc044401f70263007dc09e401f70821007dc096401f700d3007dc1ea401f70521007dc049c01f7062b007dc169401f70221007dc089401f70223007dc16cc01f705b7007dc16a401f706e1007dc16d401f705b1007dc035401f70557007dc1dec01f705ad007dc184401f705af007dc057401f705ab007dc182c01f705a7007dc16e401f705bb007dc168c01f705a1007dc167c01f706c7007dc166c01f70599007dc165c01f70595007dc164c01f70591007dc163c01f7058d007dc162401f70587007dc161401f70583007dc15fc01f7057d007dc15ec01f70579007dc15dc01f7064502ba403560ac600d58077803560a4a00d58003803560ab200d58362803560d8200d58358803560d5e00d581a18035608ea00d5828f80356086e00d58044803560d0e00d58178803560fea00d581db803560ac200d5828580356040e00d5805c80356004200a88021c009c008706d70021c15140087001d0021c14dc008706030021c001c008706af0021c1adc0087056d0021c03540087056f0021c180400870043007dc03ec022705730089c13b4022700ef0089c1da4022703e30089c040c022708250089c1f9c022700bb0089c1544022706ab0089c15840227) (ReplayFast.packedGroup 1 0x13c15c4004f001d0013c14dc004f06030013c001c004f05590013c1af4004f055b0013c162c004f06b50013c154c004f05810013c1674004f06b30013c1ac4004f))))
def a13 : List (Nat × Nat) := [(5,0x5041e60f006402b812008003e81e409e04801f00c004001d), (19,0x8083f01e60c80240104076020), (74,0xdb85f82f812e08e04601f80f3064030015208003f81c40b804801f00f0076038018008003a019), (82,0xb803cc1e00e106f03601900a004001fc0fa06802e812006001d), (89,0x4a02300f306402dc15007903881200700370180080032011), (105,0xbe03f010007d03d015408a03c), (106,0x36c12e07c03cc1e20e106f03701a00cf06402740fe04f0240104076036), (108,0x7c03cc1c20de067832014007d03881b409001c), (111,0x2820fc07c03cc1e00e106f033c190080037013c09004501e00ec06001c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6010043c15b4010f003b0043c15c4010f05370043c180c010f00070043c1564010f0087008dc14d4023700ef008dc0914023704ed008dc0094023703e1008dc0f74023701e3008dc08940ac50087811f8021e021e008780138021e0052008780398021e0aaa0087803a8021e0aa2008782818021e0ae2008780418021e0ade0087831c8021e0c02008782b68021e00760087836b8021e0a8a008782a18021e0a0e0087800e8021e0a4a0087829b8021e0c06008780038021e0ab2008782b98021e08a2008782678021e0a82008783648021e0a92008780a78021e084a008781688021e0ac20087805d8021e010e011b823a8046e0a3e011b81198046e03ae011b82ae8046e0556011b81748046e05c6011b827a8046e058a011b82af8046e03da011b804780272010f02630043c08fc010f010d0043c1544010f05710043c15bc010f06390043c1b04010f06b30043c14bc010f06af0043c1484010f04430043c0fec010f02530043c0ba4010f04f10043c0aac010f055d0043c075c010f00850043c021c02370237008dc08cc023705c9008dc18c40237007f008dc186402370615008dc01bc0237022f0116400a60ae200298041800a60ade0029831c800a60c02002982b6800a600760029836b800a60a8a00298013800a60a0e0029800e800a60a6e00298301800a6000e002982ac800a60d5e0029835b800a60aae002980148046e01be011b82b98046e09da011b80778046e048a011b83b48046e07c2011b81f18046e07ba011b81ef8046e0fce011b83558046e087a011b808d8048600f2012182a880486031e0121802c8048608560121812180486065a02e4808dc1abc023706d7008dc1514023706b7008dc1aac02370557008dc1e7402370007008dc156402370555008dc05b4023701e3008dc21440237051f008dc158c02370501008dc179c02370225008dc038c0237023d03834037e003a00df829b8037e0c0600df80038037e0ab200df82678037e0a8200df83648037e0a9200df80a78037e0ac200df805d8037e01d600fe8014c155c005305710014c020c0053056f0014c18e40053056d0014c00ec0053079d0014c009c005305070014c0074005305370014c180c005301170014c098c005300df0014c15cc005304ed0014c09140053015f0014c0f8c005303df0014c0964005305670014c14a4005301ed0014c00a40237055f008dc1404023702c1008dc0e34023700ef008dc143c01c100df80418037e0ada00df801d8037e0dae00df82a18037e003a00df829b8037e0c0600df80038037e0ab200df82288037e099e00df82a08037e0d9200df82a38037e0a9200df80a78037e0ac200df805d8037e040200de8041c00ec010706d70041c1514010700270041c141c0107001d0041c001c010705590041c1b04010706bf0041c1ae4010706af0041c1adc010705310041c1384010704c70041c10e4010705410041c1b24010705490041c113c01070083008dc155c02370075008dc01cc02370551008dc15540237001f008dc1094023702d1008dc1a540237066d008dc1f1c023704a5008dc1aac023703fb008dc149c0237047b008dc0aac05d10083801d8020e003a008382708020e0a82008383648020e0a92008382638020e0ae6008380778020e08720083836b8020e0a8a008380138020e0a0e0083829b8020e0c06008380038020e0ab2008380418046e0226011b807f8046e0a26011b80188046e0aa2011b82128046e05a2011b80c780b92022705150089c17e4022705ff0089c066c022705630089c1554022702fb0089c19ac0609008382b68020e003a008382638020e0ae60083801d8020e09c2008382a08020e0d92008382a38020e03fa008382a48020e0ae2008381228020e01de0083821c8020e0a620083836b8020e0a86008380138020e0a6e008383018020e0ab6008382a98020e0d820083835f8020e0a5e0083810e8020e04c60083813c8020e01a6008384478020e0342008380ce8020e0256008383088020e0396008380cc8020e0aba008383498020e094a008382938020e0e56008381098020e0a26008380188020e01860083805d8020e03d6008382a88020e0abe008382b08020e0ace008383518020e087a07c4801dc009c00770507001dc15c40077001d001dc14dc00770603001dc001c00770559001dc1b14007706c1001dc14e40077053b001dc152c00770789001dc1df4007700e9001dc17e400770765001dc14f40077003b0041c1374010704cb0041c10cc0107056f0041c15cc010706390041c0894010700430041c03fc010700310041c1544010701130041c01cc010705550041c1a1c010702f10041c0ef4010701190041c148c0107045d0041c1d0c010703050041c0c04010702750041c09fc010702ab0041c08dc0107055d0041c020c023704fb0398404660a160119835c804660d7a0119819a8046606620119832e80466059e0119839b8046606d20119833681b8a022705710089c15cc022702450089c180c022700070089c1564022705570089c0c3c022706990089c03ec022702810089c1d0c022707a90089c148c022705690089c0b44066500fb82ab803ee0ae200fb831c803ee104200fb812c803ee0a4200fb8093803ee063e00fb815d8159a008702450021c18e4008705250021c180c0087023f0021c098c008702790021c08d4008708210021c1d0c0087051f0021c148400870523023a400ee0a72003b829d800ee0eca003b82fc800ee01d2003b8003800ee0ab2003b83be800ee004e003b8283800ee003a003b829b800ee0c06003b8362800ee0d82003b82b6800ee0352003b807f800ee0222003b808b800ee043a003b8131800ee04f2003b801d8010e00ea004380398010e0aa2004382aa8010e0d0e004381788010e077a004382858010e008600fb8276803ee0a6a00fb8228803ee0fd600fb8198803ee0a5600fb827b803ee072a00fb805481582008706870021c1ae4008706b70021c10e4008700230021c0c04008705270021c0aac08f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5370021c180c0087055b0021c154c0087052f0021c0444008701170021c098c008700430041c2084010702590041c034c010702210041c0894010702230041c14840107062b0041c0354010705570041c1dec0107004b0041c1844010700e10041c072c010706330312400a600760029836b800a60a8a00298013800a6003a0029829b800a6000e002982ac800a60d6a00298357800a60d6e0029835e800a60ada00298041800a60ade00298300800a600520087803a8021e00e6008782a88021e0aaa008780438037e01be011b82768046e0ed2011b81f18046e0fce011b83558046e0856011b83fe8046e059a011b816581b7a010f00270043c00a4010f00730043c1554010f00830043c15bc010f) (ReplayFast.packedGroup 2 0x8700070021c15640087001d0021c00a4008704e30021c13740087003b0021c1504008706c90021c1524008707d90021c151c008705710021c132c008705730021c0914008700ef0021c15bc008706390021c1804008704330021c1b5c008705430021c1e74008700270021c141c0087))))
def a14 : List (Nat × Nat) := [(20,0x8083f01e60f0064012008203b), (29,0xdb84041f80f3064012008203b), (33,0xa084041f80f3064012008203b), (125,0x5f01f80f306402f014009a04882000fe07a03c812007801c), (137,0xf306c032014009f04e8120082039), (140,0x3cc1bc0be05d829c14009f04c825812201e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x983ce800260d92000982a1800260a8a000982a3800260a92000980fe80026089e00098021800260032000982838002600ea000982a880026084a00098168800260012001b82898006e0186001b80d88006e05ca001b82af8006e056e06aa800cc14dc0033001d000cc009c0033044b000cc134c003304d7000cc0874003304db000cc150400330029000cc1b2400330547000cc15240033056d000cc130400330573000cc07f400330007000cc15640033044f000cc010c003306d7000cc151400330543000cc1e740033023f000cc045c00330111000cc043400330105000cc15bc00330601000cc03bc00330603000cc1abc003306b7000cc011400330019000dc144c003700c9000dc030c003701b1000dc15440037055f000dc1aac00370425000dc0b44003702b70172400660ada001980fe800660ade00198299800660ab6001982a9800660d860019835f800660a5e00198004800660aa2001980a580066041a00198105800660a52001983158006603a200198256800660d4a001982af80066001e001980f280066005e00198015800660c4a0019800d800660032005182e180146038a06dc8004c001c001305590004c113c0013056d0004c07f4001300710004c15bc001305330004c1494001305530004c1b0c001306bf0004c1ac40013052f0004c1abc001304f90004c1094001302d10004c11d40013051f0004c10dc001304ff0004c0144001305290004c12b4001306750004c19ec0013067d0004c1a940013055f0004c07bc001305670004c01640013055d0004c075c001305e50004c08cc001306fd0004c02140013008b0004c17ac0013063d0004c088c001304f10004c173c001305c30004c1e54001306110004c056400110059827c801660d6a0059835c801660d7a0059828680166055600598371801660e72005981b98016605e20059817780166073e0059828580d9a00a300070028c156400a302d10028c13e400a3056d0028c1ad400a306bd0028c084400a3020d0028c1bd400a301d70028c04bc00a305670028c157400a307390028c0e7c00a303a70028c158400a3055f0028c023c01550045829b80116003a00458013801160896004582698011609ae0045810e8011609b6004582a080116005200458364801160a8e004582a4801160ada00458260801160ae6004580fe80116000e004582ac80116089e00458021801160dae004582a180116020a004582b7801160c0200458077801160a6600458301801160ab6004582a9801160d860045835f801160a5e004581a3801160696004582aa801160aa2004582ee801160192004580a580116041a00458105801160a52004583158011603a200458256801160d4a004582af80116001e004580f2801160ed6004580178011600560045831280116008a0051800d801460b86005180e281b720087056d0021c155c008706a70021c0554008705290021c00ec008700c90021c030c008705510021c059c0abd003b82ab800ee0ada003b8106800ee0dea003b80a5800ee0ace003b802c815420053023f0014c043c0053010d0014c0074005300270014c134c0053056f0014c1804005304d70014c15b4005300710014c1304005305730014c112c005305370014c180c005300070014c1564005306c50014c1b04005305390014c14ec0053054b0014c1df4005301a90014c08940053053d0014c00a40077003b0021c01d4008700730021c141c008705510021c1554008706870021c0bc4008703bd0021c142c008701190021c21040087045d0021c1434008702ab0399400ee000e003b82ac800ee0c06003b800e800ee004e003b8225800ee09ae003b8087800ee0ada003b80d4800ee0052003b8297800ee0ab6003b829b800ee0982003b82b9800ee01de003b8269800ee0ade003b8300800ee047e003b829c800ee044a003b805e800ee0a96003b829e800ee0d36003b80aa800ee0a52003b802d800ee039a003b80e5800ee0efa003b810e800ee09b6003b8299800ee0a4a003b82a9800ee0d76003b835b800ee0086003b8041800ee0ad2003b8227800ee00a2003b82a8800ee00760087828e8021e083a008781068021e0dfe008782b38021e0912008782958021e03fe008780eb8021e0022008782b08021e0aba008783f18021e06f2008781cd80e5a0077044f001dc15cc0077056f001dc14e400770225001dc152c0077053b001dc08fc0077056d001dc149400770553001dc1ac40077052f001dc1abc00770475001dc147c00770437001dc1c1c007706fd001dc1a1c007705f5001dc075c0077003b0043c025c0ab90083813c8020e047e008380848020e03fa008383d48020e04d6008383a08020e0ec2008380d08020e1096008382f18184200a3077d0028c14ec00a305250028c1ac400a306af0028c109400a302d10028c11d400a303310028c147c00a302f1021b4010e0ae6004382b78010e0a72004381128010e0eee004382a58010e0a76004380868010e020e004382b68010e0a4a0043829b8010e0aa6004382978010e08da004382308010e068e004381a58010e0aaa004382a88010e0bba004380598010e0eb20043801d8010e03fa0043804b815a200770503001dc09e40077023f001dc087400770109001dc09c40077026b001dc083400770621001dc1d8400770151001dc212c00770051001dc183c030d002982a5800a60a7a0029834d800a602aa00298294800a60d860029835d800a60d6e002982ab800a606860029838c800a6061e00298287800a6063e002980c1800a6070e04888013c0074004f05370013c180c004f00070013c1564004f06b50013c1abc004f06b70013c1af4004f00270014c141c0053003b0014c1b5c005305450014c00a4008704dd0021c138c008704cb0021c10cc0087056f0021c1504008705730021c1804008706c90021c03bc008705490021c010c010700ff0041c144c010700310041c1544010702d10041c0b94010706510041c1aac010707390041c0af40107055d0041c02fc0abd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x70004c1564001306af0004c1adc001305370004c0074001300270004c136c001304c10004c134c001304d70004c1504001305730004c15bc0013056d0004c03bc001306010004c002400330893000cc03fc00330507000cc144c00330031000cc031c003300bb000cc06a400330551000cc157400330561000cc1b5c003306c9000cc0b3c00330545000cc1524003301b1000cc1094003306ab000cc0a9c05c50009800e80026004e00098269800260ade00098300800260982000982b98002601de0009826b800260ada0009826d800260a8200098225800260a6e0009830180026000e000982ac800260d5e0009835b80026021a0009808880026022e0009810e80026047e00098014800260dae) (ReplayFast.packedGroup 2 0x760ae6001d814f8007610d6001d80a7800760796001d82b0800760a82001d8443820aa00370881000dc147c0037056b000dc0d140037033d000dc154400370557000dc054c0037017b00d9400660a6200198360800660d7e0019835c800660d6e0019825580066094e00198293800660d26047a8004c180c0013))))
def a15 : List (Nat × Nat) := [(4,0x2020f3064012008203b), (12,0x2000f907983c01b00c8), (13,0xb003cc1c00d9064028413e08003e81c4090020), (14,0xb804001e60cf064027c0fc0710340184090041), (29,0xb803e01e60f007083781b80c805e02000dc06c027812006001c), (44,0xf3074034019a0b8054829014009f04c825012208e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8382ab8020e0146008383888020e00560083836b8020e05e2008381778020e0a86008382a28020e0ac6008382fc8020e0106008783cf8021e05d6008780228021e0a3a008782188021e0596008781f781b7a010705130041c0ec401fd005b83608016e0a62005b80048016e0d7e005b800c8016e1102005b81858016e0952005b835c8016e0d6e005b82938016e08f6005b81558016e000e005b82ac8016e068a005b80788016e0a3e005b80148016e0ae2005b82b68016e0ad6005b814f8016e0c06005b83c28016e10fa005b836b8016e0762005b82a28016e008a005b82b48016e028e005b80288016e059e005b82b08016e102a005b84438016e043e00428028c13e400a302eb0028c0b8c00a302c702184011609f200458357801160d6e004581688011605d600458171801160ca20045821081aaa005305710014c15ac0053056d0014c0024005306030014c001c005305590014c156c005305530014c1b0c005306c10014c1aec0053052f0014c1ae40053021d0014c00a4008b056f0022c0144008b05730022c011400b70507002dc01f400b70077002dc01ec00b70551002dc155c00b70555002dc016c010700a30041c1524010700850041c1b240107033b0041c1504010704b90041c1a7c0107068d0041c14ac010703ed0041c0e84092d00458297801160aa6004582ad801160ada004582b5801160ae200458014801160ade00458028801160ae60045810e8011603860045808280116053e00458004801160c0600458003801160ab200458361801160d82004580228020e0aa2008380a98020e0192008380418021e010a008782918021e0676008783818021e0e520087825c8021e02c6008783668021e0a56008780e58021e0416008781068021e03a2008780ea8021e03c206248041c15ac0107056d0041c1544010701530041c15cc010705710041c18e4010705530041c1b0c010706c10041c14bc0107086b0041c114c0107077d0041c0f2c010704bb0041c1b5c010705410041c14ac010705430041c20ac010708ad0041c055c010705670041c148400c100458003801160c06004580048011602120045808280116020e004580e180116043a00458014801160ade00458297801160aa6004582ad801160ada004582b5801160ae20045802880116008a008382b98020e047e0083814f8020e0ab20083802d8020e0a92008382b48020e028e008380428020e0a46008383818020e0e52008380b48020e02f6008382aa8020e0fa2008382b78020e0aae008380418021e03ae008782ae8021e0eb2008783358021e055602fe8042c1b0c010b06c10042c1aec010b06b90042c12dc010b04bb0042c0f44010b052b024b4020e0aae008382b58020e028e008382b98020e0ae2008382b78020e0c72008383008020e053e008380048020e000e008382ac8020e0d86008383608020e0466008384438020e02d2008382b08020e0aaa008381e88020e0cd6008380518020e096e0083836b8020e0d92008382918020e0a8a008382a08020e0e52008380c78020e0d3e0083829080c6a00b704f9002dc15cc00b70571002dc18e400b7056d002dc0a7c00b706c3002dc1b0400b706b5002dc1af400b702d1002dc007400b7086b002dc114c00b7014f002dc075c00b703cb002dc12ec00b70561002dc157400b70541002dc14ac00b700bb002dc20ac00b708ad002dc101c00b70757002dc159c00b701ed002dc1ce400b703a702af401160ae600458300801160ae2004582b6801160ad60045814f801160ab200458361801160d820045835d801160d7200458018801160aa2004580a980116008a005b82a48016e00b6008382ab8020e02f6008383948020e0a460083825b8020e0976008381e88020e0a560496802dc15cc00b7056b002dc1b0c00b706c1002dc0d0400b7033d002dc150400b70555002dc1b2400b70169002dc1df400b701b5002dc148c096d0051831c801460c020051813180146053e00518301801460a6a0051807780146048a005184108014604b2005180128014602e6005180b78014603c2005180f380146044200518111801460c22005180e581892008b056d0022c1544008b00c90022c15ac008b01530022c15c4008b06390022c0a7c008b05530022c1b0c008b06c10022c14bc008b05730022c21ac008b04530022c1df4008b03db0022c12ec008b06d70022c1504008b052b0022c150c008b082b0022c22b4008b01570022c159c008b05210030400c60ad6003182ac800c606920031819f800c60a82003182ab800c602f6017c8014c0874005305710014c15b40053056b0014c0a7c005300090014c001c005305590014c1b04005306bf0014c1ae4005306b70014c14c4005300190014c22040053030b0014c12a4005305270014c11ec005300310014c141c0053007d0014c01dc005305510014c155c005302ab0014c028c0053002b0014c00a4008b05490022c15a4008b06c90022c221c008b05410022c1584008b069f0022c0ec4008b03c901f6400c611020031828f800c6043a003180e1800c60ae2003182b5800c6053e00318004800c60c0600318003800c60ab2003182ad800c60aa600318297800c6003600318013800c6048a00318021800c60ad200318018801160aa2004580a9801160192004580da8011603660045837f801160e56004580c980116031a004580b98011603c2004580f38011603f60045830880116039606248018c0874006305710018c0aac0063003100144010e028e004380cb806d2005302d10014400c604c600318084800c60ae20031827a800c60056003182ab800c602f60031839a800c60bea02568015c13fc005706b50015c1af4005707110015c0ac4005702b50015c0bbc0dbd0029827c800a605d600298174800a60a260029828e800a608420029837f800a603d605668013c0874004f01c30013c15ac004f029f0013c1b0c004f06c10013c15cc004f001d0013c15a4004f01470013c221c004f01b50013c1584004f05230013c0f44096d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x56b0045c0a7c011700290045c1e140117005b0045c15bc011706010045c021c011705490045c1b24011705410045c0d24011705690045c051c011706d70045c1514011704f90045c15c4011706390045c1f44011700090045c180c011706c30045c1b04011706bb0045c1ae4011705730045c0f2c011700850045c12e4011705230045c14ac011708a90045c125c011705670045c0b3c011703a10045c1fe4011700510045c0b1c011703f50045c13c40117008b004bc13fc012f068d004bc03c40349008b83008022e0aaa008b80b48022e0e06008b80dc8022e0f96008b801e8022e0aae008b827d8022e0d3e031a8043c0a7c010f07850043c1b5c010f05450043c0024010f06030043c001c010f05590043c1abc010f06b70043c020c010f087d0043c040c010f03490043c144c010f00450043c06b4010f064b03554020e00120083828b8020e01de00838435815ca00b70029002dc15b400b7056b002dc0a7c00b70009002dc180c00b70007002dc156400b70019002dc220400b7030b002dc03c400b7005b0041c15440107007d0041c20940107087d0041c17e40107019b0041c0f140ac5005b83608016e0a62005b80048016e0d7e005b800c8016e1102005b81858016e0952005b835c8016e0d6e005b82938016e08f6005b80788016e09fe005b80148016e0ada005b82b58016e053e005b83018016e000e005b82ac8016e0d6a005b835e8016e09f2005b81a28016e0556005b802d8020e00ee) (ReplayFast.packedGroup 0 0x45c001c011705590045c15b40117))))
def a16 : List (Nat × Nat) := [(19,0x14108003cc1c00c804f81f80e206802c0120082020), (20,0x14107e03cc1e00e0064012008203b), (21,0xf305c028013e09d04c824411a088), (24,0x58023811807983801900a104882000fa07902400f007001e), (33,0x16007002000fe071030816009e020), (34,0xf3067832018a0b0050027c122088), (40,0x1e00e006703201600a00488238110050), (45,0xfc07c83cc1e00e0064012008203b), (65,0x3cc19e0c8024010407e03b), (66,0x8003fc1e60f006f033813e07e), (67,0xa003cc19e0c804881c40c204802080ec070020), (69,0x3f01e60f0070032012207e0240104076020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5210035c02cc00d7016900d94016e0012005b82b68016e0ad6005b814f8016e0052005b80e18016e043a005b800e8016e0aa2005b803e8016e02a6005b80648016e00b2005b83e88016e0ade005b80828016e0a66005b80038016e0ab2005b83618016e0d7e005b82a08016e00d6005b82a58016e0e9a005b829e8016e1056005b834d8016e0e2a005b802d8022e1032008b82908024a00d7056d0035c15ac00d705510035c054c00d700590035c15bc00d705330035c154c00d706c30035c1afc00d7052f0035c1b5c00d706c90035c150c00d705470035c055c00d705210035c12bc00d704b30035c1a9c00d706a50035c14a400d705570035c157c00d7020d0035c003c00d7013700174016e0a66005b82b58016e0d86005b835f8016e0d36005b838a8016e1032005b82908016e067a005b80d98016e02d20554802cc14cc00b306c3002cc1b0400b306bf002cc14c400b30019002cc147c00b30881002cc0c2c00b301b3002cc12a400b30521002cc149c00b304b3002cc14a40dfd001d810e800760052001d8299800760ad6001d82b6800760012001d8003800760ab2001d8361800760d7e001d835d800760d5e001d835b80076003a005982a4801660ad2005980a380166004e0059836b801660d92005982a2801660a820059835080166103200598407801660962005980c780166086200598355801660a5200598325801660912005981a4801660756079e8013c14cc004f056d0013c15ac004f029f0013c1b0c004f06bf0013c1aec004f06b70013c152c004f01a90013c14f4004f069b0013c1c5c004f08190013c203c004f05290013c1c64004f04890013c1d5c004f037902b040076043a001d8014800760a66001d82b6800760ad6001d814f800760012001d8003800760ab2001d8362800760d86001d835f800760d5e001d835b80076003a002782838009e00ee0027803d8009e0aae002782aa8009e0d4e002780c48009e0cd6002784078009e09620027836b8009e0ace002782948009e0a8a002780a68009e012e002783558009e0dfe0027832a8009e0d020027834a8009e0d22002782b78009e03ae055c800ec070c003b0029000ec14cc003b056d000ec15ac003b029f000ec0024003b0007000ec1564003b06c3000ec1afc003b005b000ec009c003b056f000ec1f44003b0071000ec007400b30797002cc1a8400b3054d002cc206400b304af002cc203c00b30545002cc140c00b30521002cc159c00b300b3002cc053400b3016900d9400760fa2001d82b7800760106001d8003800760ab2001d81688007604f2001d810e800760386001d82b580076053e001d8004800760a82001d800e801660a6a0059802c801ae00d6008b836b8022e0d92008b82a28022e0a8e008b804b8022e028e008b80218022e03fa008b83658022e0462072a8035c13fc00d700830035c09e400d701110035c001c00d705590035c1b1400d706c10035c14ec00d7054b0035c1df400d701a90035c1a1c00d702f10035c14f400d703bd0035c02b400d702a50180401660a82005982b7801660c020059811f80166038600598083801660212005982b580166053e0059830180166000e005982ac801660aaa005980b4801660086005982a3801660d920059829c801660a96005983be80166006a00598112801660a7a005982ab801660f4e005981878016609fa0338800ec0b44003b021d000ec14cc003b056b000ec0a7c003b06c3000ec1b04003b06bf000ec1acc003b06af000ec15cc003b082b000ec007400b3086b002cc114c00b3014f002cc051c00b3074d002cc075400b301d7002cc0f3c00b304bb002cc158400b306d7002cc157400b30563002cc101c00b300bb002cc1d5c00b30543002cc14a400b307cf002cc12cc00b30675002cc19ec00b3067d002cc1a9c00b30521002cc111c00b30557002cc01640381002781688009e043a002780e18009e0ada002782b58009e053e002783608009e0d7e0027835c8009e0d6e002782988009e00320027828f8009e1102002781858009e0952002782938009e08f600278013801ae0556006b8021801ae0a8e006b80358022e0dae008b83648022e0a8a008b82a08022e076200448035c14cc00d7056d0035c1b0c00d706bf0035c152c00d701a90035c01ac0117053d0045c084401170529038b4016e047e005b810e8016e0386005b80838016e0212005b80148016e0a66005b82b68016e0ad6005b814f8016e0012005b83018016e000e005b82ac8016e068a005b81a48016e067e005b82aa8016e1102005b82a08016e0aae005b840c8016e0bfe005b800c8016e006a005b83528016e0ade005b836b8016e0d92005b82af8016e0a86005b80988151a0053056d0014c15ac0053029f0014c0024005306030014c001c005305590014c1b14005306c10014c15c400530029002dc016c0117056f0045c1804011706390045c022c01ab0551006ac01f401ab0153006ac032401ab0825006ac03e401ab0517006ac03a401ab00ef006ac03ac01ab0083006ac158c01ab0573006ac158401ab0683006ac021401ab00f1006ac0eec01ab0523006ac155401ab0361006ac05a401ab055d006ac075c0d9d008b802d8022e0ade008b83008022e0fa2008b80148022e0ada008b82b58022e053e008b83018022e000e008b82ac8022e011600d582838035600ee00d5803d803560aae00d582aa80356014600d5836b803560a8a00d58059803560a8200d58364803560a9200d5804180356012e00fe8059c1554016705570059c1abc016706b70059c1ee40167069f0059c1a340167064b0059c05b40d55009782898025e018e009780228025e0556055c8045c016c0117056f0045c1804011700290045c15c40117056d0045c15ac0117029f0045c180c011707850045c021c011705490045c15a4011706c90045c15040117008b004bc14d4012f00ef004bc0914012f0197004bc068c012f0103004bc2284012f017b004bc144c012f00bb004bc159c012f0557004bc06440ac1) (ReplayFast.packedGroup 4 0x4f001d0013c00a4004f05330013c15b4004f056b0013c0a7c004f00090013c180c004f00070013c1564004f06c50013c1b0c004f06bf0013c1abc004f06b70013c009c00b30507002cc01dc00b3007b002cc155c00b30555002cc1a9c00b3066b002cc203c00b30189002cc1b5c00b30545002cc1aac00b30655002cc1a0400b30515002cc1a3400b30687002cc1a4400b30563002cc157400b300e9002cc031c01fd0027800e8009e0052002782998009e0ada002782b58009e053e002780048009e000e002782ac8009e0d860027835f8009e0d76002783578009e0d6e002783c28009e0dae002782a28009e004e005982a4801660ad20059836480166028e005982a08016606920059835080166103200598407801660962005980c780166086200598355801660a5200598325801660912005981d581e7a004f029f0013c001c004f05590013c020c004f00870013c20fc004f05150013c17e4004f019b0013c0f140ac5001d8014800760ada001d82b580076053e001d800480076000e001d82ac800760386001d810e80076003a002782a88009e00fa002780a98009e01920027802c8009e0ade002783e88009e00d6002782a08009e00b6002782a48009e0ad20027801381b2200d705330035c15b400d7056b0035c0a7c00d706c30035c1afc00d707970035c1a8400d7054d0035c206400d704af0035c151400d705030035c0d0400d7))
def a17 : List (Nat × Nat) := [(14,0xa083cc1e00e0064012008203b), (19,0x7983c01c00c8048812008203b), (20,0x7e03cc1e00e0064012008203b), (75,0x79833c1900c5050027c1320910388120082031), (89,0x1e60d806403141820a004f8120038018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0050c01840143056f0050c1194003100958361802560d82009582958025603fa0095825d815ca011b05710046c020c011b056d0046c0024011b06030046c14e4011b089b0046c1d34011b05f90046c20ac011b05350046c0914011b008d004ac14c4012b02250012402360a72008d829d802360eca008d82fc802360eee008d82b8802360106008d8043802360aa2008d82b6802360012008d830180236015a008d829380236011a009582b38025603d6074a8046c0024011b07770046c02b4011b06b90046c1adc011b05270046c11ec011b056f0046c0074011b089d0046c10d4011b05550046c0234012b089b004ac1d34012b082b004ac14e4012b053b004ac1d94012b05f9004ac020c012b0007004ac1564012b044f004ac15b4012b0087004ac1544012b00c9004ac09e4012b0263004ac0444012b0107004ac0424012b0525004ac180c012b041d004ac11cc012b0521004ac10f4012b009502ab402360ae2008d8004802361136008d83a6802361056008d8122802360a6a008d829c802360a76008d83b2802360bf2008d804180236003a008d8003802360ab2008d8227802360ada008d8043802360aa2008d80648023604f2008d8131802360222008d8083802360212008d8292802360c06008d8358802360d5e008d81a180236068e008d82ab802360aaa008d82ee802360efe008d83d580236011a00a182908028602fe00a180c0802860ace00a1820e8028608ee00a1828f80286086e00a1802d802860d1200a18002802860142055c8043c0424010f001d0043c15b4010f00090043c180c010f00070043c1564010f0087006fc029c01bf0295006fc0a2c01bf029b006fc155c01bf0571006fc035401bf056f006fc038401bf0019006fc01cc01bf043502aa4021e043a0087800e8021e0ada008780048021e000e008782ac8021e0d860087835f8021e010e00df80868037e0a9200df82b48037e01aa00df80fe8037e01be00f18299803c601e2011b83648046e0a82011b83508046e01ee011b84078046e0962011b82b38046e0a5206f4806fc15b401bf0007006fc002401bf001d006fc021c01bf010d006fc15a401bf0559006fc035401bf01fd006fc03bc01bf0549006fc0d2c01bf0279006fc098c01bf021d006fc149401bf0603006fc15c401bf00df008dc09140237088f008dc1b2402370523008dc150402370093008dc057c02370821008dc159c02370521008dc10ac08e5010d82ac804360696010d827c804360a4a010d8357804360d6e010d822780436084a010d81688043608e2010d82398043601f2010d836b804360a8a010d8035804360876010d8355804360c96010d832880ba201f30559007cc14ec01f3054b007cc1df401f3053d007cc0cc401f30333007cc0bc401f3030f007cc155401f3007302ab4021e043a008780848021e003a008782b68021e0012008783018021e000e008782ac8021e0d8a008783618021e0d7e008783578021e0d6e00878043803e60a6600f98070803e60a9200f982b4803e601aa00f980fe803e601e200f9836b803e60d9200f982a2803e60a8200f98350803e6101e00f98258803e60ace00f98355803e60a5200f9832a803e60ca600f9837a803e60d0200f98063803e60d16055c8078c14cc01e306c30078c1afc01e3054b0078c06a401e3053d0078c1a6c01e307170078c203c01e305290078c1bd40acd00e1829980386006600e182ab803860ab200e181a58038609f200e18292803860d5e00e1835b80386089e00e182128038605a200e1823980386087600e18070803c60dae00f182a2803c60d5600f18325803c60ca202e88070c156401c3053b0070c152c01c3077d0070c14f401c303330070c140410890087800e8021e000e008782ac8021e06960087813c8021e04c60087810e8021e0a4a008782b68021e0012008783018021e0ae200878043803860a9200e182b48038601aa00e1829a80386048a00e180fe8038601be00e180778038604da00e18364803860a4600e182a080386012600e180af80386104200e182b3803860a4200e18215811ca0127056d0049c15bc012700ad0049c1a3c012700930070c030c01c300bb0070c157c01c305610070c1b6c01c303c903b94037e0ae200df81228037e0a6a00df810e8037e0ada00df80048037e0c0600df80038037e0ab200df829c8037e035200df80748037e0bf200df80498037e015a00df82988037e044a0024806ac15cc01ab04510042402b60d8200ad835f802b60ade00ad83e4812a20127056d0049c1ae4012706b70049c149c0127047b0049c022c012701eb0049c07b4012705670049c157c012702bd0049c1b6c0091008b837f8022e027e02108043c15c4010f001d0043c001c010f05590043c0d2c010f01090043c1494010f056d0043c0024010f044f0043c1094010f02d10043c020c010f04730043c11c4010f05210043c01ac010f05450043c1534010f06d70043c1e5c004d006b828f801ae0a42006b82b8801ae09f2006b811f801ae020e006b8359801ae0d5e006b8014801ae0aae006b8221801ae07f6006b8172801ae05d2006b8278801ae055a006b82ae801ae0bfa006b802d801ae086a006b82b7801ae0c72006b80eb808ca00b707cb02aa400a609f200298357800a60d6e002980c7800a6087a00298174800a60c9606aa8013c1504004f00070013c1564004f054b0013c1df4004f074d0013c14f4004f03330013c20ac004f05010013c0c3c004f082d02ab400760ada001d800480076000e001d82ac800760d8a001d8361800760d82001d82b580076053e001d801480076003a002780138016e0aa2005b803e8016e0f0a005b802c8016e0a2e005b80748016e01de005b80758016e0106005b82b18016e0ae6005b82b08016e0a92005b80428016e0972005b83648016e0a82005b83508016e0d06005b840b8016e0776005b81938016e072203ec802cc180c00b30007002cc156400b30825002cc20fc00b30515002cc17e400b3019b002cc0f140ac5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7f800e801fe000e007f82ac801fe089e007f82b6801fe010e007f82a8801fe0192007f813c801fe04c6007f810e801fe0a4a007f8004801fe0c06007f82ad801fe0aa6007f8297801fe0a82007f8364801fe0a8e007f80a5801fe012a007f8395801fe041a007f8313801fe03d6007f80f0801fe0ace007f820e801fe0142007f8239801fe087a007f82ab801fe00fe00df829a8037e048a00df84478037e01a600df83698037e034200df80ce8037e0c4a00df80e58184200ff021d003fc15b400ff0551003fc052c00ff072b003fc149c00ff0111003fc1b0400ff06bf003fc15cc00ff014f003fc21ac00ff0561003fc002c00ff03cf003fc008400ff00a9003fc15bc00ff0563003fc01fc01bf04a9006fc1a4c0ab900a182b680286010e00a182a880286019200a1810e80286011a00a182a0802860d9200a182a380286029600a1800480286003a00a18003802860ab200a1822780286012a00a18106802860dae00a182a1802860ae200a180418028604f200a1813180286021200a18301802860aa600a1829780286068600a181a3802860aae00a182aa802860bba00a182ff802860efe00a180508037e0a6a00df81228037e0dca00df84478037e01a600df80068037e034200df80378037e02ba06108050c0d0c014305570050c15b40143021d0050c15440143014b0050c113c014300950050c0834014301eb0050c159c014301050050c1b0c014306c10050c15cc0143014f0050c12ec0143) (ReplayFast.packedGroup 0 0x1fe011a007f836b801fe0a86007f82b8801fe0106))))
def a18 : List (Nat × Nat) := [(14,0x3cc1e00e0064012008203b), (19,0xdb84702000f306f033c1900c005002380fa05c02400f8076020), (20,0x1e60e106e83401900c5050027412208e), (44,0xa003f41e60c804001c409004101f00ec040011), (45,0x2300f306402600b004802080e003a008), (53,0xa083f01e60e106e83641a00c8062828012208e04001c4090041), (63,0xa083f01e60f006783201800800240104076020), (67,0xa083cc1e00c8048812008203b), (69,0xb803c010007103601a009e030), (70,0xdb85041f80f3078033c1900800240104076020), (73,0xe705c02000f307803841900c104f824410007d03c013c090041), (74,0x8003cc1bc0c803881bc09e048), (86,0x7382000f307403200f0048), (106,0x10007983c01c20ce064027c0fc048), (112,0x8e04001fa0f3070833c19009102400f004001e), (124,0x36e0f306f032014008e024010404201e), (134,0x14108003cc1c20cf0640244100071024010404201e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1982b68006600120019830180066000e001982ac8006601060019800c80166014e0059814580166053600598065801660aae005982b9801660142005982b78016610660059806f801660202005980398155200330083000cc007400330007000cc15640033044f000cc000400330525000cc15b400330009000cc180c003306c5000cc1afc003306af000cc1adc00330047000cc1b5c00330545000cc006400b30533002cc00cc00b30557002cc016400eb0507003ac01d400ff0073003fc154400ff0555003fc109400ff0097003fc037c00ff0473003fc15bc00ff043b003fc180400ff06ab003fc03fc00ff0655003fc194c00ff06a1003fc1a340d010059800c801660a6600598003801660ab200598301801660ada0059800080166010600598023801660dae005982a2801660a860059800e80166089e00598004801660d860059835f8016600b2007f843e801fe0aa2007f8350801fe069a007f8050801fe0a9e007f8212801fe05a2007f8070801fe095e007f8407801fe0962007f810b801fe104e081a800cc001c00330559000cc180c0033056d000cc000400330083000cc011c003306d7000cc15140033001d000cc113c00330525000cc0024003306c5000cc1afc003306af000cc1adc00330019003fc141c00ff0003003fc032400ff0075003fc01e400ff0557003fc155400ff066b003fc037c00ff056f003fc180400ff00ff003fc1a7c00ff068d003fc1a0400ff0655003fc1aac00ff041d003fc10f408e5000382838000e0ada000380238000e0dae000382a28000e0a86000382278000e0a4a000383598000e0d5e000382a88000e0006007f8212801fe05a2007f82a7801fe08e6007f8290801fe0052007f8221801fe0aae007f81fd801fe00e6007f8172801fe0aaa007f8289801fe01be007f807f801fe0c02056e8023c14e4008f053b0023c06a4008f05f90023c1d9401fd001980418006600020019800e800660ada00198004800660c0600198003800660ab2001983c28006610fa0019836b800660ed2001981a6800660a8a001983d180066000600198412800660a2a001982fc800660336001981e28158a0007044f0001c1494000706b30001c1ac4000706b90001c1abc000705510001c1094000702d10001c11cc000705210001c00a4000704430001c0fcc000703fb0001c1064000702e90001c196c0fc10001800e800060ada0001800480006000e000182ac800060ab6000182a9800060d860001836080006020e0001808880006043a00018043800060aa20001806480006008e0001805380006052a00018145800060536000182ab800060ae2000182b98000601aa00018050800060ade000180788000608a20001841980006029e0001843580006097600018041800060a820001800c8000601be000182b0800060efa000181e7800060a5600018415800060a3e000182aa8000600b60001801080006015200018055800060dae000182b18000602960001800180006000a00018000801fe0102007f8048801fe0a86007f8107801fe0dba007f8293801fe0c52007f80ee80762008f056d0023c021c008f05510023c0324008f02790023c098c008f021d0023c0074008f00090023c180c008f00070023c1564008f055b0023c154c008f052f0023c011c00ff0549003fc15a400ff00d5003fc052c00ff01fd003fc14d400ff00ef003fc083400ff072b003fc03c400ff0527003fc189c00ff0571003fc02b400ff0245003fc223c00ff01e1003fc074400ff07a9003fc208400ff01a1003fc067400ff0625003fc089400ff01cb003fc14e400ff0611003fc1b5c00ff061702a14011e0ada004780438011e0aa2004780648011e043a004780828011e003a004780048011e000e004782ac8011e0d76004783598011e0d620047835c8011e0d5e0047835b8011e089e0047803f8011e0a66004780198011e0aae0047803a8011e008e0121836b804860a8a01218078804860236012182a3804860d92012182a0804860d4201218407804860ace01218355804860f86012180a88048600220121832180486041a01218017804860eb6012182958048609ee0412808dc15b40237014b008dc0254041900f18299803c60d8600f1835f803c60a5200f183e7803c6096600f18352803c6087600f182af803c603de05668023c021c008f05510023c0024008f001d0023c01fc008f05330023c00cc008f05570023c01d4008f00830023c15b4008f00c90023c0874008f01290023c0414008f01090023c180c008f055b0023c1b0c008f06bf0023c14bc008f05390023c14ec008f054b0023c226c008f074d0023c17e4008f07650023c14f4008f082b0023c1a6c008f07150023c1c5c008f080f0023c1484008f05290023c159c008f01510023c1d2c008f00110023c0834008f002f0023c013c008f01250023c048c008f01cf0023c07e4008f05d90023c011c01e306290078c189401e301c9037c401fe003a007f8003801fe0ab2007f8227801fe010e007f82a8801fe04c6007f8292801fe0ada007f8004801fe0c06007f8361801fe0d82007f82b8801fe00fe00f18283803c600ea00f1803c803c60aaa00f1806f803c60ade00f1806c803c60c7200f1812c803c604a600f18122803c60a4200f182b9803c6014200f18239803c6097600f182a0803c6080e082a806fc10d40031008d829d802360a96008d83be802360e32008d8178802360a7a008d81e080cd200ff0571003fc007400ff0007003fc156400ff044f003fc15b400ff0087003fc154400ff00c9003fc098c00ff021d003fc002400ff0603003fc023400ff06d7003fc151400ff007f006fc1da401bf034d006fc028401bf0245006fc037c01e305670078c07ac01e301510078c057c01e306ff0078c149c015900df82b88037e0a4a00df82b68037e0d7200df835b8037e083a00df82398037e0a4200df81fc8037e07f600df812a8037e104200df80f68037e015a00df82af8037e0ea200df8293811ea014305730050c0f2c10d5) (ReplayFast.packedGroup 3 0x4b80238012e0d92004b82a08012e0f3a004b829a8012e0ad2004b80398012e0aaa004b806f8012e0ade004b80438012e0ac6004b82f38012e044a004b83d48012e04ee004b81408012e01c6004b802582082010f068d0043c0f1403c5008182b8802060d5e0081835b802060aae008180c7802060d3e0081803f802060ace008183558020603d60081837a802060ca600818133802060636008182908095200ff0525003fc10ac00ff043d0239401d6008e00758364801d60a820075802c801d6104a00758081801d60aa200758063801d601860075805d801d60aba007582af801d60ac2007583ac801d60db6007581e481dca00b30515002cc17e400b3019b002cc0f140ac50019800080066003a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75001bc03dc006f034d001bc1b5c006f0545001bc15a4006f01fd001bc0204006f0523001bc223c006f027d001bc0a04006f0093001bc2084006f015f001bc14c4006f0521001bc00dc0acd004b80038012e0ab2004b80048012e003a004b800c8012e01aa004b81228012e0c06004b82b68012e0002004b82a48012e0516004b80778012e00ea) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x603001bc15b4006f0001001bc0024006f001d001bc0354006f00ef001bc0a2c006f0047001bc1b24006f0541001bc15c4006f004b001bc155c006f069f001bc0914006f) (ReplayFast.packedGroup 0 0x6f0019001bc1524006f0007001bc1564006f))))))
def a19 : List (Nat × Nat) := [(0,0x5041e60f0064012008203b), (1,0xa004001f80f3078038419e0c804f820009004101f00f0042010), (12,0x3cc1e00cf064012008203b), (27,0x7e03cc1e00c8048812008203b), (35,0x6dc2800f3064027c100071024010407c03c), (37,0x7983c019007d024010407601d), (44,0x3cc1900c104f8120082039), (58,0x39c14008003cc1c20c804f82000e204802080f8078020), (63,0x4001c20de066828013a091), (67,0x36c0f306082dc13e099), (70,0x1b707d037814009f04e826407601e), (80,0x8003cc19e0c8060827c0fc048), (111,0x4001f20f30780384190099), (141,0xb804001e60f006f032010006c0278120060011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56b0009c0004002700090009c001c002705590009c1b0c002706c10009c0074002705330009c01cc002700130016c1524005b05690016c1b24005b054b0016c1df4005b053d0016c1a6c005b080f0016c159c005b01430016c1ca4005b05230016c065c005b04b702b94004e0012001380008004e0ad6001380398004e0386001380038004e0ab20013800c8004e0026002d8364800b60a8e002d80cb800b6005a007580a481ca200e705330039c1b0c00e706bf0039c148400e704af0039c12cc00e706a70039c120400e705570039c05e40acd002d8004800b60002002d80e1800b6000e002d82ac800b60032002d82b5800b6032e002d8039800b60a3e002d8009800b60dae002d82a2800b60a6a002d8041800b6022a002d82a8800b605a2002d8213800b6005a007582ab801d600960075833a801d60cfa0075801c801d609fe007581a2801d6060a00758441801d609fa00758178801d60c02007582b1801d60bce007581128034200e705330039c15ac00e706c30039c1afc00e701b50039c06dc00e701430039c148400e705670039c120409650039813c800e6038600398083800e611020039801c8220a009705330025c1b0c009706bf0025c1acc009706af0025c12bc0097080f0025c1484088d002d82a8800b60a66002d8357800b60d6e002d8353800b6031e002d819f800b6101e002d8174800b60c9606aa8009c14cc002700010009c0024002700070009c1564002706c30009c1afc002706bb0009c1acc002706af0009c1af4002705390009c152c0027077d0009c1d34002705f90009c14f4002707ef0009c1fcc0027069b0009c1c5c002705610009c14840027080f0009c14a4002704830009c159c002704470009c157c002705030009c1c640027030f0009c1e3c0027008f0009c004c005b03810016c1544005b02d50016c012c005b033f0016c148c0665001d8131800760386001d82a0800760ad6001d8000800760012001d830180076000e001d82ac800760d82001d82b880076003a002d82a4800b60ad2002d8364800b60a72002d829d800b60a96002d8074800b60bf2002d829e800b6005a00738122801ce032e0073801b801ce0ade0073844e801ce0d1200738440801ce0f0e007380bd8011a005b05390016c17e4005b05590016c1df4005b05690016c1524005b05710016c070c005b01410016c0444005b01050016c15ac005b055b0016c154c005b06c30016c1b04005b05730016c12dc005b04b90016c148c005b052b0016c1244005b05610016c01cc005b05510016c0524005b00b90016c0084005b07290016c00b400eb013b003ac04e400eb00ab003ac00bc00eb0177003ac05bc00eb05bd003ac146400eb05d7003ac18dc00eb060d003ac174400eb011d036e401ce0a960073829d801ce0ae200738131801ce038600738083801ce0212007382b5801ce0ab200738025801ce02f6007380db801ce0a3e0073844e801ce0c7200738018801ce02d200738057801ce0aaa0073827d801ce0d0e0073817880c120097054b0025c14f4009706c30025c1aec009706bd0025c155c0097033f0025c1c64009706990025c0c3c0097087f0025c143c009702b10025c0ae40701001d82b88007604f2001d8131800760386001d82a0800760ad6001d8000800760012001d830180076000e001d82ac800760ab6001d82a9800760a5e001d8041800760032001d829a80076048a001d800e8012e00960073836b801ce0d92007382a1801ce0a8e00738069801ce0292007380cb801ce0f5200738394801ce111e007380da801ce02de0073830c801ce0c22007380e5801ce0e0a00738315801ce0c7e02588025c0064009705710025c098c0097056b0025c14e40097054b0025c1ddc0097074d0025c17e40097053d0025c1fbc009705610025c02e4009700370025c15bc0097089d0025c02b4009708810025c149c009704790025c1574009700470025c1e640097017b0025c17cc04ad004782ab8011e0d32004781878011e0cd60047819e80262006f0279001bc098c006f023f001bc18e4006f0821001bc08940e11001d82b880076000e001d82ac800760012001d8000800760032001d8122800760106001d813c8007604c6001d80e1800760a82001d82b5800760a5a001d8301800760aa2001d816880076084e001d800e800de0dae00378364800de0a86003782a2800de0a8e003780cb800de111e00378430800de0a5600378096800de040e003782b3800de0e52003782b0800de02f6003781d2800de0aae00378251800de067e06ea800ec001c003b0559000ec0b44003b0571000ec0024003b0001000ec0064003b0245000ec020c003b0263000ec070c003b0109000ec15ac003b0603000ec1b04003b053b000ec1ddc003b001d001bc05ec006f0821001bc15bc006f089d001bc1a24006f0881001bc1e1c006f0345001bc148c004d001d82a5800760a7a001d83bb800760ae2001d8122800760012001d830180076000e001d82ac800760aae001d819f800760d32001d8187800760146001d807d800761102089c800cc1b0c003306c1000cc15cc0033048f000cc114c097500018004800060c0600018003800060ab200018362800060d7e00018357800060d6e000182b680006003a00018000800660032003782a4800de01aa00378145800de01de00378023800de0dae00378364800de0a8a003782a0800de00ea0037801b8012e0a66004b83508012e0066004b84078012e0aae004b83558012e00e6004b832a8012e0ca6004b82aa8012e0d1a0680801bc001c006f0559001bc180c006f0009001bc15b4006f001d001bc0004006f0019001bc1524006f00d5001bc0a2c006f00ef001bc01d4006f0047001bc1b24006f0541001bc0164006f034d001bc1b5c006f0545001bc14d4006f0569001bc15c4006f0245001bc012c006f0037003cc154400f300790040c1554010300b30040c037c010300870040c147c0103056f0040c158c010306390040c0894010307a90040c09fc0e0d) (ReplayFast.packedGroup 3 0x2d800c800b60ae2002d8122800b60106002d8131800b6022e002d83b4800b60dd2002d8301800b61042002d812b800b6113a002d82f5800b61102002d8071800b60cd6002d828080262003b0571000ec098c003b0109000ec1544003b0349000ec0ecc003b02d1000ec109c003b02e5000ec13d4003b018f000ec155c003b017b000ec1cd4003b05f5012b4004e0ad6001380048004e0a820013800e8004e0026002d843e800b60f0a002d8041800b60a9206c8800ec0004003b0007000ec1564003b06c3000ec141c003b007d000ec01dc003b007b000ec1544003b0557000ec1554003b001d0016c152c005b07190016c0624005b03bf029e400760d92001d804481522002701c30009c15040027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7980bb801e60ace007981f7801e600ea00798043801e610a2007982b1801e60a02007982f38038a00eb0557003ac1a7c00eb0341003ac15c400eb056b003ac155400eb0881003ac227400eb0639003ac05a400eb0037003ac158c00eb0683003ac0f14019d002d8009800b60aae002d834f800b6000e002d82ac800b60682002d8004800b60002) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d808b800b60026002d83cb800b60a9a002d82a2800b60a86002d8378800b60a96002d802c800b60ed2002d8374800b60ad6002d8301800b60aae002d8016801e60a42) (ReplayFast.packedGroup 0 0x2d8003800b60ab2002d8004800b60002002d800c800b60ae2002d8122800b60106))))))
def a20 : List (Nat × Nat) := [(0,0x1e60f0064012008203b), (9,0x7983801900c0040012008203b), (12,0x8003cc1e20cf064027c0fc048), (14,0xa083f01e60f1067832018a0c104f82000f406102400f0040010), (22,0xa083f01e60e0067832010004802080ec04001c), (27,0x28207f03e81e80f206101f00f0070037), (28,0x14108003f81e60e00678320170098040013c09004101f008003c01d), (35,0xfc07983801900bb04f826409001c), (37,0x8003f41e60e006402f0138048), (57,0x8003f41e60f106401840ba048), (58,0x39c1b60a084001f80f307003341900c104f826010808003f81e809003e01e00e004001c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54b0013c1c64004f08290013c17e4004f02250013c14f4004f03bf0013c0f04004f056f0013c2274004f04350013c147c004f05550013c0104004f04fb0013c17d4004f03210013c148404ad001d8003800760ab2001d81a5800760a4a001d82278007605a2001d8239800760a42001d801480076004e001d82a281b5a002f06c3000bc1b04002f0573000bc20d4002f0451000bc1524002f04b7000bc1df40d91001380008004e000e001382ac8004e0d8a0013835f8004e0d5e0013835b8004e0ad6001380098005e0f2e001782a68005e0a8a0017800b800760a0e001d803e8007600ee001d803d800760aa2001d82ab800760aaa001d81d980076031e001d834f800760d1a001d833580076005e001d8340800760caa06aa800bc004c002f0797000bc1534002f0545000bc001c002f0559000bc0164002f0001000bc0024002f0603000bc1b14002f06c3000bc1afc002f06af000bc1adc002f0017000ec00b4003b00ef000ec040c003b001d0039c14cc00e706a10039c1fdc00e704b10039c1aac00e704830039c195400e706530039c157c00e706810039c02fc00e7068b02ae400760c06001d800b80076000e001d82ac800760026001d802c80076005a001d8077800760206001d8004800760ad6001d800e801ce0ad200738010801ce0ed200738000801ce0ae200738122801ce00e6007580bd801d600ea007980a4801e6018a00798394801e60aba00798132801e61042007982b7801e608f200ac803ac15ac00eb0571003ac001c00eb0559003ac002400eb0001003ac004c00eb0603003ac005c00eb0059003ac00b400eb00ef003ac040c00eb0073003ac05ec00eb0513003ac007400eb0569003ac008400eb0797003ac153400eb0545003ac1abc00eb06b7003ac154400eb0349003ac01d400f30567003cc1aac00f30143003cc192c00f30651003cc1ca400f302eb003cc09ec00f302cf003cc223c00f3020702b0401d6000e007582ac801d60aa2007581a4801d60a26007583cb801d60a9a00758000801d6085a00758017801d60ff20075815e801d60ac20075805a8157a00e705130039c1e5c00e7054d0039c1da400e705570039c0d0400e7069f0039c01cc00eb00b9003ac031400eb0561003ac157400eb03c9003ac1d6407d9007382ab801ce0ae2007382a2801ce0ad600738359801ce0d5e0073835b801ce0aa2007380c7801ce005e007382b3801ce0d5600738329801ce02ee0073822480c6a005f05450017c150c005f06b50017c1af4005f03ef0017c10b4005f02e50017c0b34005f02cb036f400b6000e002d82ac800b600b2002d83b4800b60002002d8004800b60c06002d82b9800b61026002d81e5800b60ac2002d8075800b60206002d8289800b60172002d805b800b6016a002d82a8800b60aba002d82af800b60692002d83ac800b60db603ec800ec1e5c003b054d000ec1514003b0543000ec001c003b0559000ec0164003b0001000ec180c003b06b5000ec1abc003b06b7000ec1af4003b0083000ec153c003b0103000ec1fbc003b0513000ec1584003b00b9000ec02dc003b0551000ec1574003b0349000ec0b44003b0427000ec0114003b0739000ec192c0d55001780098005e0ad6001780008005e0012001780038005e0ab2001780e18005e003a001782b48005e00420017800b800b60a66002d8039800b60fee002d8394800b6028605668010c1b0c004306c10010c148c004301970010c15cc004303cb025b4005e0c06001782b58005e0ae2001780848005e0026001783cb8005e0a9a001782a18005e002e0021807e8008602f60021800e800860ad200218131800860386002183b4800860012002182a9800860a5e0021839480086036e002180a1800860a3e0021830a80086113a0021831c8008602c200218129800860ef600218308800860c56002180ae8182a002f0571000bc0074002f0569000bc09e4002f0263000bc070c002f0013000bc1e5c002f054d000bc1514002f0543000bc1bc4002f054b000bc001c002f0559000bc0164002f0769000bc15ac002f0001000bc0024002f0603000bc155c002f0341000bc1a7c002f00170010c03bc004301970010c09140043088f0010c2184004302070010c159c004305610010c0fbc004303c90010c0e8c004300750010c1a3407d9001782b88005e003a001782b48005e0386001780a08005e0222001780828005e0026001783cb8005e0a9a001782a28005e0a86001782b58005e0002001780048005e000e001782ac8005e0d86001783608005e0ae6001784098005e0796001782b08005e096e0017825c8005e01d6001782918005e0a56001780168005e09f2001780a48005e0172001780108005e0e520017809d8005e005e001780558005e02ee001780b78005e0a32001782eb8005e0c6e001783068005e09ea001782e28005e011e0017808f8005a005b06c10016c1b0c005b05730016c0f2c005b04b70016c148c005b05570016c1a7c005b03410016c1acc005b06af0016c1544005b03b30016c063c005b03ed0016c21fc005b06790016c0cb4005b031b0016c0b94005b05210016c10b40891001d808b80076021e001d8009800760f2e001d82a6800760a8a001d82a1800760dd2001d8000800760012001d830180076000e001d82ac800760d86001d835f800760d5e001d835b800760106001d82a7800760fde001d82b080076003a002d8299800b60d42002d8405800b60fee002d8258800b60096002d8355800b60a52002d8241800b60682002d842c800b60abe002d8280800b6016a002d8047800b601ce002d82f48027a003b0007000ec1564003b0009000ec0004003b0019000ec020c003b0263000ec070c003b0117000ec0424003b0013000ec1e5c003b054d000ec1514003b0769000ec1ba4003b056b000ec180c003b0571000ec0914003b001d0016c00b400f3017b003cc208400f30257003cc227400f305f5003cc17ac00f3051f003cc1cd400f300e5003cc06cc00f3000f003cc143c100d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5550016c177400810027800e8009e0002002780098009e085e002780038009e0ab2002781a58009e0012002782a08009e002e002782b88009e048a002781318009e020e002780848009e01de002782928009e0c06002782278009e05a2002782388009e08e60027828f8009e0a42002784108009e04ae002784168009e0ade002782f78009e0bea002782808009e086a0027819b8009e0aaa0027827e80102003b0001000ec004c003b042f000ec001c003b0559000ec0d2c003b0009000ec1504003b0017000ec15c4003b0245000ec09e4003b0263000ec041c003b0109000ec03bc003b0535000ec180c003b06c3000ec155c003b001d0013c1524004f05690013c1b24004f07a90013c14e4004f) (ReplayFast.packedGroup 2 0xec001c003b0559000ec0024003b0001000ec004c003b0541000ec005c003b0571000ec0914003b0279000ec041c003b00ef000ec14d4003b001d0013c009c005b05490016c15a4005b06c90016c1ea4005b05390016c20a4005b05f90016c0894005b056f0016c2274005b04350016c147c005b))))
def a21 : List (Nat × Nat) := [(9,0x3cc1c00c8040012008203b), (11,0x1c008003cc1e20e1064027c0fc048), (14,0x5041f80f306403001220800240104076020), (16,0x100079832018209f030817c09e048), (23,0x38a0f307883341600a004f8244118010)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd808480036021e000d811f80036001a00158299800560066001582ab80056002a001d829e800760a96001d836b800760d92001d82a2800760a8e001d82a480076089e001d8070800760846001d82a880076001e001d8008800760e36001d8026800760a42001d8257800760966001d8239800760d4a001d8294800760902001d81a3800760abe001d82b3800760aaa001d806080076028a001d82ff800760dca001d806d80272002305330008c00cc002305570008c1494002306af0008c1adc002305ed0008c13ec002305f50008c1774002305550008c0d1c002304710008c11cc0023051f0008c10d40023043b0008c15bc002306ab0008c08d40023064b0008c0894002305630008c1a1c002302f103914003e0a66000f80088003e001e001d82b3800760abe001d83528203a002b0009000ac14cc002b0033000ac155c002b0001000ac180c002b06c3000ac1afc002b07f3000ac1c5c002b0521000ac10ec002b0529000ac120c002b0567000ac157c002b0015000ec0134003b004f000ec17c4003b00dd004d4003604c6000d8003800360ab2000d8004800360002000d8009800360a82000d800b8003601de000d8292800360c06000d82b880036048a000d800e800360aa2000d801680036089e000d821180036001a003f81a3800fe08e2003f8239800fe086a003f8290800fe1042056e8006c001c001b05590006c180c001b00090006c0004001b00130006c005c001b05710006c0914001b00ef0006c00b4001b00270006c155c001b04230006c113c001b01070006c1494001b06c10006c1afc001b06b10006c1abc001b05550006c17fc001b05dd0006c0034007f0521001fc11dc007f051f001fc10dc007f07cb001fc14c4007f0005001fc1574007f0693001fc11e40951000d8003800360ab2000d8301800360012000d8000800360026000d800b800360ae2000d81228003601de000d801680036004e000d82ab8003604c6000d808b800360212000d8296800361042000d812a8003604ae000d8026800360a52000d82f9800360bd6000d8320800360c7e000d800880036001e000d8006800fe0ace003f801f801060eee0041836b801060f3a004182a18010601ca00418305801060c66004180fa807ca007f055f001fc15bc007f06c9001fc02b4007f06db001fc1f7c007f0527001fc11e4007f0561001fc1574007f00b903cc400b604f2002d8083800b60a6a002d82a4800b60ad2002d8364800b60f52002d829c800b61052002d82fc800b6044a002d82b7800b6113a002d8056800b6086a002d828f800b608f2002d82aa800b60aba002d8002800fa004f03430013c15c4004f02630013c041c004f05250013c14b4004f044f0013c108c004f04710013c11cc004f051f0013c1484004f043d0013c2084004f02550013c095c004f05670013c15bc004f05290013c07c4004f05ef0013c17d4004f04350013c157c004f05550013c00f4004f00050013c1574004f03a90013c11e40941) (ReplayFast.packedGroup 3 0x3c8016c001c005b05590016c0024005b00150016c14d4005b07970016c1534005b05450016c0d34005b05250016c0004005b052d0016c1aec005b06b90016c1abc005b06b70016c1544005b042f0016c0ecc005b001d0016c1944005b06ab0016c0fec005b07f90016c0ff4005b04730016c128c005b044f0016c14ac0929001d82a2800760d5e001d835b800760f3e001d8017800760c9606aa800ac1b0c002b06c1000ac15cc002b0451000ac0f2c096d000d8009800360002000d800480036000e000d82ac800360a82000d800b8003601de000d843e80036000e000d82ac800360012000d8000800360026000d82a080036002e000d8077800360a6a000d8292800360c06000d8361800360d7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x107001ec03bc007b034d001ec1ba4007b0525001ec10a4007b0473001ec11bc007b0523001ec219c007b088f001ec1404007b032b001ec081c007b00e3001ec1584007b05e703e9400160ae20005813180016020e000584108001604ae000582b780016113a00058056800160bea0005821a8001608f20005828f800160aaa000582ae80016000a) (ReplayFast.packedGroup 1 0x13c0054004f05710013c0914004f002d0013c155c004f0027001ec15a4007b0769001ec0164007b0005001ec1484007b0279001ec045c007b))))
def a22 : List (Nat × Nat) := [(2,0x1ce0a084001f80f3078838419008003f81e80b804801e00e0040011), (6,0x7983201800800240104076020), (7,0x8003f41e60c8024007402200d), (8,0x2f010007e83cc1c20de068032018a09f04001fc090015), (10,0x8003cc1c20c8060827c0fc048), (14,0x7141e60f106803201600a004f8244118010), (19,0x14108003f01e60f107083341900c104f820009004101e00ec04001c), (22,0x7983841900c10240104076010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1112 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1112 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1112 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 42, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1112 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<234) : outRef i%2≠0 → outRef i/2<1112 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<234 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<234 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<234 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<234 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<234 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<234 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<234 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<234 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<234 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<234 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<234 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<234 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<234 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<234 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<234 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<234 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<234 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 24, newAt (1088+i.val)<234 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1112) : newAt i<234 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he9_13 : i<832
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
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
    · by_cases he13_15 : i<960
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6118 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6118 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6118 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 42, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<6118 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<234) : outRef i%2=0 → outRef i/2<6118 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.H2 := by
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
