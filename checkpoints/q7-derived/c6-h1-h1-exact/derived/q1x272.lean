import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1b5840620884101b4424e099025909442a80aac2a30abc5a50a907310aa41e314a41f9061873306fc72c04b051e04c8598169c10616641210764129055415808600b40ac80fc03ec1b406cc29b0a680f706b803d00fc088086808502101a8069416a057c15b056807e01e80f303c00ec else 0x332490f245890c24689145f617cd5dd473d2dd07381cdd7d715dc5b32a345ac362ca8a5f2d7b45e6178a5dcd75609dca5909f427a0ae02bb2a0c2b55ecd772289820407fc2325d141892dac1c92d9c1c72d941c62d917715d5013c04f4a1e050017203481112a1c10f2a0010c29f4416) else (if page < 3 then 0x309d16d30a91a160bd81d5cf4adf2ce0b3f3f08b3b45a8b3d3f0117b60e582e40b492524a092a60b573b3fb47cf20e083a60b0f8119b86ef3ee98195d257395c9839c10c44363ec97dc0a2c2c13f582c55fe0fb6051c17805d8f2b029cf353ccd7ee5f997d95f397b75e6d78d5dd9759 else 0x5f817d55ef57a25df0e5b3960e57395910b443110e610d83e43bcdf738e4e3b38f4e3a38f0e3e43f51a661457fd5f7d7d45ef17a15decdbb4318d9b36750d33670d9e5ff17de5f4d7bb5e8177a5d78cdb3368cd733550a2463974f31c0cbf331d075330d07145f8cc541cd1a32f0cc2c)) else (if page < 6 then (if page < 5 then 0x4db55764da4b212c6ca714be1546258896125813ef52293e62034816204480f20414ac4d806b81b206ba1b052ed51b52e815383e90fa83ee4e553934e213844ab13514d3932d4c7531e4c652a04a7d2cf036406a615d856614d7ff5f857d65ef97a35df576139dce7139c112361497fe else 0x415d0564059012405501458c567a4dbd668599d65e3e84fa24bf92fd591563b58e8f4a4b10f505898ee33bbcee954015cd57314a63870e253884e1f3910e473904e4a390ce46392146535d4d8035e8d783680daa3688da53390ce0338cce24ff94024fed55b3008c073010c0554dcb59) else (if page < 7 then 0x4a292874a19285586d71949f527c49ed27a49e56db498d261497d26048e15f357d95f257d55f748b922d48a96c25c5d5d057495d65ae55d5575d6965a6159556496845a1d18855ad56855b566055bd66345d91615a3d69153394cb59f94cc5a014a059694a4431d40c504164f5a4d053 else (if page < 8 then 0xf083ca0f003b60e883930e1c3680d603470f243320c302f50f202de363d61f3ca1283499d23b48c9219483d20547d51c746e91a7465918245cd12644450fe43b50d643110a540acfe13f0cf6e30b4b792d00a922938a1b260892d20f07421bcc5b9159051a10e42cf08fc17f046c0ae else 0x27b8ebb2794e0032109c52f7c9b82c089aa1fa47e81f9c7ed1f987db1ee878f1e0076f1fb07601a5c6961a5069a1a4468419c865f191063418946111a645fc173c50844f450744e450544d050a13e8f8813b0eb9138cdff1368c83130cbde12d84a8281c5091fac4881a604770f183c3)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x44f1137450d13344fd13244ed03340c4f873e18f853e0cf793ae0eb73ad8ebc3ad4ea63a4ce0137ecddc3738d5734c4d263208c8131f8c8531f0c6e3170c5030d0bdd2f70bdb2f80bd92f38bb72eacb802c04b002bf8b032bc4adc2b48aab2a6ca0644f8a0544e8a0444d4a0827f0f89 else 0x63018e03500d80198e2f20c0c1b38b4b341b84d8c1b8cb313624563293455c3724a4834400a329180a129080a029009b0268899f025855b0250556024c47e11ac46a06d41ac06a81a7068c10803f40fa03c80ef03ac08c0228087020808001f4077127c0f5024406b62e18b462a98a5) else (if page < 12 then 0x57055384af553454c9521548151e547545a4ad5454508141f50b92d94aa10bf4309171430517048351ff47e91f92ddd1a446891a02a44a9045fca8f45f117a3d1d16e292d16b284518028247413f750f943dd0f543450ce433056015890bb42e450343f050243510cf14050c042f10b8 else (if page < 13 then 0x30196520714cad036cc1448a4afd15b4cd831f4078079125a1af46be07f0a5a39c8db8493d25636dc66008081fa51989344f912902d08e5a00056ee5ac16ed5c555c65c4d71254f16eb546d52b54a96f254a56ec5ba56e5520148150716b553294c957b94c8563944d518953f516d539 else 0x62998a2628189f627589c626d89762598926245889622003909acd91521852b1b3c51d3ea45270fb55f836e881538c891802e4db209840b132e02734c315da54695f4297141b1c3810050d46d8386c4385a141232c813df040452c15a902e1bf452e49903ff365457248a0a271dec77a))) else (if page < 16 then (if page < 15 then 0x117845d118045b00c803000b402b00a0024007c01e0074b562d34b4c2d5cb5029a0a35150853914f4ca932a0b223bc0e26267099b26690ee454d15542990cb457917745e516545910f242d90b542d02d011a4468467919d0100faa47dd1f83bcceaf57a8e295720d8549998b962d58a7 else 0x106809e505cb98023c5a00dc80140054ba706b40170044a2502401f4545d41620846fa544552e38d8eba30853751ad4b6c256c14141bd297202c03e494d2b91b40a1c392cc224de534a261444f007099926609972658994264c9922644990263c98d263098a261c98600684661188461) else (if page < 17 then 0x41906ed302c57314c41bb38acccb11002b000e090a001c27402e00c303001810940bda1c2c0c51be00c926800bf15d8a5615d4ac11c3056e0914339003c0c4268425e004825f0998a530a18706001126e49aceda2e986f7060925502d82a600d800a36282a503d8c17003818031fcc3f else (if page < 18 then 0x4a113782be4cde3374242509d18d46ad24b40d123d30052682f5cbcd09041da0a5c280159c2540958be32f84285011868e1a6cc13333041f3060b2b622d886080cc29296d8ab466cc090d64bfe2c7033d0a0498409c8cac01142872db95140f1c7ea011115d0a2098309c02714360edb else 0x18bc244491209bca5d294057e09d958f3309197244c13010613404935376559cccd1b5505210093db)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x3600cc03c81e1029a034c013832300aa01cc316892f019e00b401e813700620184068804902e601ac149811d02d20a9c00f80ef01b6044c002800900da047c04c8151007604ac0e5809d02ee01dc08c82e500de02c4046809b010a005c012811501ae024c09880f902de00ac00e8013008600d40078019 else 0x185031e133c065812700c600bc005812f068600e402b8359007e03ec020805d027e0be405d82bd02da071c0388015008e0afc49c8011025a000c05c813d02a6051c01b80d501460aa40b88091004624ec0a28089022e039403e80d90306019c0068001000e011403280f1011e056406680a1)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1f404d01f403d005807d00d8065004c01f00a807d012804501dc02e01f406c01f407d01c403701f407d01f407d01f402c018c046000c06d01bc031006c072016400200f802f01d8032001807d00e400d014c07d009400500fc00000380640010060000404901d4020011c0210178048 else 0x1f407d01b800801f407d01f4044009007d01f407d01f404e01f407d01f407d008c04c002c05800e802d00cc04101e407d01f407d01f407d01f407d01a405d01f407d01f401201f407d01f407d01f407d015c04001f4018004001d01f407d0028054010c01101f405001f400f01f407d) else (if page < 3 then 0x1f407d01f407d005c07d00ac055001c06701f402701f407d01f407d01f407d01f404201f407d016c01c01f403b01f407d016805101f407d01ac05c01f407d00c007d01f400901d005f006807d01e007d01f407d007802801f4015013c00c008807d01f407d01f407d01f407d01f407d else 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f403c01f407d01f407d01f407d01f407d01f407d006407d019807d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01ec07d01f407d01f407c012c07d)) else (if page < 6 then (if page < 5 then 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d else 0x1f407d01f406a01f407d01f407d01f407d01f407d01f401401f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d018806801f407d01f407d01f407d01f407d01f4056009807d01f407d01f407d01f407d01f407d00a407d01f407d01f407d01f407d01f407d) else (if page < 7 then 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407001f407d01f407d01f407d01f407d01f407d01cc07d01f407d01f407d01f407d01f407d01f407d01f407d01f407d00e007d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d else (if page < 8 then 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d else 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01e807d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d else 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d) else (if page < 12 then 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d else (if page < 13 then 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f403501f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d else 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d))) else (if page < 16 then (if page < 15 then 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d else 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d) else (if page < 17 then 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d else (if page < 18 then 0x1f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d else 0x7d014806101f407d01f407d00d007d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x10404201f00cc201f00c80460808403e01d8403e01d008c201f00e80663c09e01f008003e01a00b003a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3c09e02f00f803e01a00b003af807c02e00fbe01f00d803fe01b00b803ef808403e00fbe02100f805e100f805c01f7c04201f00dc201f00d803e3809c01e008003a01a00a00323809c02e00f004001d00d00523809c02e00f004001d00d00323409a02d00e803801b009002ad80ec03e01bec03e01b005f601f00e806e3009801c008003201600a00223009802c00e004001900b00523009802c00e004001900b0022100f806402f5c06e01f00bee01f00b801f700f806402f1004801400600110070030011100480140060020008803801910048014006002000880380114402200d004d1008803c0134402200f006c3811c04e017004001e00a0034f017807c01f3c03e00f003de01f007801e7807c01e00bbc03e00f005cf00f804401f7807c02200ff804401e007f804401e00b86023009801c008003401400486023009802c00e0034014004b403a00d002da01d0088036d008803400bd008803400b6807401a00bb402200d005c9014806401324052011004c900c804401348064022009a4032009002e4022009002c9014802400f48064012007c8044012007,0xef50ec70e9a0e6c0e3f0e120dae0d4a0ce60c820c540c260bfa0bcc0b9e0b710b430b160ab20a4e09ea09860958092b08fe089a083607d207a50777074a071d06b9065505f105c305950567050304d504a7047a044c041f03f103c40398036c030802a40277024a021d01f101c401970169013b010d00e000b300870059002c0000) else (0xa0030010004101f00f0070030fe03f017807ff80fc06e01ffc06e02f00fff01f80ec03ff80ec06e01f9d84be7612d9d8466ec0f603b00ddd81ec07602bbb01d80ac037ec07602b00dcdc25f3603b00f8070037019009802d6e07701b805edc0ee037013db80dc04e017b703b80e406f6e03901b809e5e12d9784a65e11f9784765e1199784465c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003b780bc04e00fde02f015803f780bc056027bc056027007cb42532d08ccb015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00c005a0240066d01680ac01b2b087ca815406a01700b00560220056b01d80bc057d80bc05600bd603b01680afb01680ac017ac05e02d015de02d015802fb01780b40572908cca42232803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a00700300148090011a4052027004c9814c06601b00a004e0220036701b809c00f9c06e02f013ee02f013801f380dc052027bc052027003ee02f014809e0808403e011,0xd400cdc0cae0c800c530c250bf80be20bcc0bb60b870b580b290afb0ae50a810a520a2309f409c509960980096a0954093e0928091208ae084a07e607820754072606f806cb06b5069f063b05d705730545052f04cb049d04700442041503e703ba038d0377036102fd0299023501d101a3013f011100e300b60088005b002e0000)) else (if page < 3 then (0x3881b40ca02dfa0710368197881b40d602dfa07103681aed2151b4852ed210db403a00f00690330190090028e206902480a7c81c40d2029f20710348127881a40ca029f20710348197881a40ce029e20690338127c81c40d2067af8576be151af03780fc06002f81680ac04efe05f027807ff817c0ae01ffe05f02d807eba151ae8436b80dc03e01800ba05a02a0132b80dc03001740b40540260073e81740aa01dfa05d02d8076b2151ac03600f006002c81580a8048ac03600c005902b0150090018f205902a8067c81640ae049a8852ea210fa88436a2109a803400c00510270130090010e205102480478814409e011e205102781269e12fa701b80bc050027812808c00ea204f023803f3c0a204f025d1027812c01f490a0f103481440934806401a00a00490230110011a4092045004d10248114013a4092047022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111,0xb420b140ae60ab80a8a0a740a5e0a4809e409b60988095a092c08fe08d008a20874085e084807e407b60788075a0744072e06ca06660638060a05f40590052c04fe04d004ba04a4048e0478041403e603b8038a0374031002e202b30285026f024101dd01af01810153012400f500c600b0009a0084006e00580042002c00160000) else (0xbe84befa12dbe84a6fa11fbe8466f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3e81d40da05dfa07b0368177e81ec0ea05dbd857ef615dbd03e80fc07c03d81c80d405abd03e80f807b03901a80b403af606b02d80eff81ec0b603bfe07b03580efe81ec0b603bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bbc85c6f2141bc84bef212dbc84a6f211fbc8466f00f804001e40ec07403400e2ec0f603f01e00ee072033015bf81dc0ae037fe07703380dff81dc0ce057f207703380dff81e40ee037b88506e212fb884b6e2129b8847ee2119b88446e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3881bc0da051e206f03681a6de10fb703b80fc06f035019809c02ee206f02780bff81c40de02ffe071037813f881bc0ce02fe206f033813ff81c40de067e206f03580bf881bc0d604ffe07103781aed80ec03e01b40d406402600b3e81c40da02d,0xc640c4e0c380c220c0c0bf60b920b2e0aca0a660a380a0a09dc09c609b0094c08e808ba088c085e0830080207d407a607780762074c07360720070a06f406de067a061605e805ba058c055e0530051a050404ee04d804c204ac0496043203ce036a030602d802aa02940230020201d401a60178014a011c00ee00c00092002e0000))) else (if page < 6 then (if page < 5 then (0x1d60bb055822fac1760ad055dd82b415608be805c02c01520a605200a3a01700a90530290110028e605702a014e0a2043009b9c16e0a7043f382dc1520a7e0060028413c09c04c0083801800a104f0270120020e0060028413c09804800830414209d048e0828413a099a104e8264123780a004e826812808c00e6e02f014009d04d0250039b80bc050027413408c00e6e02f013a09a04a0230039b80bc050027412808c00e6d82ec13a09bbb04e826c117700a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031ae0b704b821f5c16e09904bdb826412e087d404e026012a0920420053401400910470230110010d0058024411c08c0440043401600a00488238118010dd066827411b9a0ad04e82373415a091046e6827412208dcd048823410b9a09d046822f3412208d045ec8324132089b10548244113920a90488226a4132091044d4824411208599048822410b32091044821f1814c096047022010e006c405202501180880428012fe17dbf85e6fe171bf8506fe12fbf84b6fe129bf847efe119bf8446fc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81ec0ee05fbe85c6fa141,0xe650e360e070dd80d820d2c0cd60ca70c780c220bcc0b760b470b180ae90a930a3d09e70991093b090c08dd0887083107db07850756072706f806a2064c05f605a005710542051304e404b504860457042803f903ca039b036c033d030e02b80262024c02360220020a01f401de01c801b2019c0186012200be005a002c00160000) else (0x1dc0de068033c19408e0277703781a00cf063023809dd80dc06803341940c402676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099da0dd0668317b41ba0d1066e7833419608beb0678334197b60cf066832fe41d20d9064ec03401920c60620220091d00d0064831818808802473833c18e087d7067831c10fce0d7067831f9c19e0c9063eb833c1920c7cd062821408bca0cd06282175419a0c5022f283341920c5c105f02f01700b00500102000c105f02f01700b00204001820be05e02e01400408083041620a1ff05f82ec16f820bf05d82dfe817c0bc05d82c815409abe05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760b204d00ebe817c0bc05d82a813403afb05d826c077f60bb05580eeec15609b01dfd82fc17603bbf05d826c0777e0bb05580eefc17a0bb01dfb02f81700b7059029812d7c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02f81700b7053025806d6e0a704b80dfdc17e0b701bdf82dc12e037bf05b829c06fe00c005882b81580a80187802c415c0ac0540240061e00c005882b81580900187803001620ae0540240061820b10548247041620ad048d882b4152091c105882b4153780b005682a814808c0167602f01600ad0550230059d80bc05682a814808c0167602f01600ad0520230059da0b10568297a815c0ac055828811402a,0x10550fff0fa90f530efd0ea70e510e220df30dc40d950d660d370ce10c8b0c5c0c2d0bfe0bcf0ba00b710b420b130ae40a8e0a3709e009b00981095208fc08a6085007fa07a407750746071706e806b9068a065b060505af0559050304ad047e044f042003f1039b034502ef0299026a023b020c01dd0187013100db008500560000)) else (if page < 7 then (0x8083f81f80f807803801010107f03f01e00e00600202020fe07c03c01c00c00404041f80f807803801800808083f41f20c18083fc1fa0f98003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fa020ff077837e000fd07d03d01d80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7f03f01f60f207503680f5fe0fb06d82effc1f60eb05dfe83ec1b60bbfd07d83ac177fe0fd07d82ee000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2020f90748366020ff07c83dfdc1ce0d705bff83dc1ae0b7ff07b839c16ffe0f7073835fe41ee0e705bff83e41ee0b7ff077839c19ffe0ef075833ff41da0cd056f6839419a0adfd076839419bfa0ed0758337e01e00e90730390190068f90748324153d20e506482a7e41d20e5054fc83a41ca0c9f9074839c153f20e90738327d81dc0e8073831814c066f407603a01ca0c40520193fc1be0d7067ff837c1b60cffd06e833413bba0d50668277f41ba0d5066ee836c19a09dfd06e836c19bf20d90648267e41b20d5064fc83641ae099f606f03601ae0c604b015b4419a0c9048e8833c19a091d10678334193fe0ef06f833f781a00cf065031811c04e,0xf2c0ed50e7e0e270dd00da00d700d190cc20c6b0c140bbe0b8e0b370ae00a8a0a3309dd09ae097f0950092108f2089b084407ee07be078e075f0730070106d206a306740645061605e705b80589055a050404d504a604770448041903ea0394033e030f02e002b102820253022401f501c601970168011200e300b4008500560000) else (if page < 8 then (0xf807002400f00600087983801200600087002400e60600087003381200600270043801900900300120021c00c00480180080010e005d02400c003a0087002b812006001700438015809003000b0021c00a80480180050010e005182400c0010e00480180046010e004e02400c001c00870026012006000c0043801260900300043801200600098043141760b702280ec06fc5062714089fe07ffd03efd81efe40f3ee077f503af981cfc40e3de06fed036f581afa40d3ce067e5032ef817f740bbb605bd902ceb815f540aba2051cd026e5812f240938e047ad016d580aea40534e027a5012d1808e840433e01f9d00ecd806e640332e0179500ac9804e440231e00f8d006c480261c00f0a005,0x868081f07e307a7075e071506cc0683063a05f105a8056c053004e7049e0462042603dd03c703b1039c03870372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1c00c80300120047c00c00518180081c00c00300100047c00ba0518180075c00ae051818005dc00ae03000b8047c00ac0518180059c00ac03000b0047c00a80518180051c00a803000a0047fc0e004e01f80c001cfc07002700f806000e7c03801380780300073cc1c009c03000738013807303000738019c09c0300138039c00c004e018008001ce005702700c002e00e7002b013806001600738015009c03000a0039c00a304e0180039c009c030008c039fc0e004c01f80c0018fc07002600f806000c7c03801300780300063cc1c009803000638013007303000638019c0980300138031c00c804c0180090018e006002600c004000c7002d813006001b00638015c09803000b8031c00ac04c0180058018e005402600c002800c70028c13006000c7002600c002300c70027013006000e0063f81c007e030004ff01c009303e0183f01c007c030004fe01c009303c0183e01c0078030004f801260730307983800c0013e0067018009c013e0064024c0c0048e00640180090013e0060024c0c0040e00600180080013e005d024c0c003ae005d0180074013e0057024c0c002ee0057018005c013e0056024c0c002ce00560180058013e00540180050013e00498180047c00a3030004f8013809303000738013806000e004f8013009303000638013006000c004ff81c009003f0180021f80e004801f00c0010,0xfdd0fa10f650f290eed0eb10e750e390dfd0dc10d850d3c0cf30caa0c6e0c320be90ba00b570b0e0ac50a890a4d0a0409bb0972093608fa08b10868081f07d6078d074406fb06bf0683063a05fe05c20586054a050e04df04b00474043803fc03c003840348030c02d002940258021c01e001b101820146010a00ce009200490000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0xfe07e03800fc07c0307e03e01c007c03c0183f81e60e003f0183f81c007e0398183f01e60e003e0183f01c007c0398183e01e60e003c0183f01c00ce03e018009dc00ce039818009dfc0e006401f80c0048fc07003200f80600247c038019007803001238019007303001238019c0c80300138091fc0e006001f80c0040fc07003000f80600207c03801800780300103cc1c00c003001038018007303001038019c0c00300138081c00c80600180090040f307002e80c003ae005d01cc0c003ae006402e80c004801d70030017406002000ebcc1c00b603000db801900b6030012006dc00c005b0180080036fe07002b80fc0600177e038015c07c03000bbe01c00ae03c018005de60e0057018005dc00ae039818005dc00ce057018009c02ee006402b80c004801770030015c06002000bb8016c0ae03000d805dfc0e005601f80c002cfc07002b00f80600167c038015807803000b3cc1c00ac03000b38015807303000b38019c0ac0300138059c00c8056018009002ce006002b00c00400167002b815806001700b3f81c00a803f0180051f80e005401f00c0028f807002a00f006001479838015006001470033815006002700a3801900a80300120051c00c00540180080028e005702a00c002e0147002b015006001600a3f81c007e030008ff01c00a303e0183f01c007c030008fe01c00a303c0183e01c0078030008f801460730307983800c0023e0067018009c023e0064028c0c0048,0x10d4108b104210060fca0f8e0f520f160ecd0e910e480dff0db60d7a0d310ce80c9f0c560c1a0bde0b950b4c0b100ad40a8b0a420a0609bd0974092b08e20899085d082107d8078f074606fd06b4066b062205e605aa0561051804cf0486043d03f403ab036f032602dd0294024b020201c6018a014e011200d600a70078003c0000) else (0x52819405a027013009600aa503280d405a026012c01546063015809c048023801a8c0c6033015809c047003510188054026012008a004fa03d01dfa03b00efa03b016c101e80efc80e4053c80a4033e4072037e406e019e406e0298203901bf500af5012ca015ea039e404bd80dc0679404a005ca02d012da025002e5014809690128016d0148096b011ce023940475402a005aa01d00af402a005aa01900ae402a005d804ee013a804eb007802e5803401758034017b006802fc01a00b9c02e0079c01e007b803c00f3802400f7004801fc0120078a00d002ca00d002d401a0058a009002ca009002d4012005d00480163009d801e6005e005e8072de2c703d846afd30685,0x82b07d4077d072606cf067806570637061705f605d505b50594057405540533051f050b04f804e404d104b10490046f044f042e040e03ee03db03c803b503940373035403330314030202f002de02be029d027d025e02400220020001e101c101a20184016301430124010300e300c400a600930082007000600048003000180000)) else (if page < 12 then (0x1760b7059f282b414b5a0a5042f282a414b5a0a9052d9828eac1474e0a3a5051ea827412b3a095042ce826412b2e09395049d1824e2c10f16085ea06502afd03a8157e81d40cbe40ea055f2075032fd03c81d7d81cfb81cfa81cf781ac057ec0de06bf606d035ef03681afb819c04fbc0ce027ee06f033e9033809fb81a40cfbc0d2067da065022f503681974819404bd40d2065e6023e6067ca023f605b00dfb02d812fd817c0b7ec0ba05bbe05d02df702f815fb81640af7c0b2057aa04500add02a8057a81640ab740b2055b6013e605bae013e6057b6057aa013e6055b6055ae055,0x71906f706d506b30691066f065a06450630061b05f905d705b505a0058b05760561054c052b050a04e904c804a704860472045e044a0429040803e703c603a50384036303420321030002df02be029d027c026802540240021f01fe01dd01bc019b017a01590138011700f600d500b400a0008c007800640050003c002800140000) else (if page < 13 then (0x76030415a0a904600b38a0cd064cb815c06e01f00c005e026005dc0100071034013c092030017e7832416e0a604c82381100870035c010007f03e81c40a003001780b6000f907b03d01920b803c4041820a803e01e00c00288f017807c02000f806802d7004001c40dc06802800c2020c105701f00f00600175c02200f00480163803c01000740340140064001fa0fa07a03b017607cb705002741320960440062e014009d04c82581100189600f006002d01500900192e03700f806002f015009afc07f03d01d80e206f02f00faf007903b01d00e205801c4001fa0f406e03341780ad03e4001fa0f4076037017607cbc02000f20760340160071f20d906483000c004000c4b007803b01800bc05a02900656020008203c01d80e006002f016809004000cd60518278130097fe04001fc0f406e02f010407c03c01c00c0041520a004c8258128091a2049022810c0849783f015808003e81e80d803c01800b40557c07e02000fa07a03881a40ca03cfd07a8357f41ea0e5f907a8357e41ea0e5fd07c83d7cc167f60f3f7079f2831414bea0ed072f903a81cc0e405175828f9c147d60e7e5051f98397ac1cbce0e5d7063825f641ae097f206d03581a8092db06bfe82f413b820bd04efe82f41777a0bb04ede82ec15be80bc05c02c8148094f504afa82969412b660a5,0xf530f0a0ee70e830e1f0daf0d3e0ce70c900c390be20b8b0b520afb0aa40a4e09f809a1094a08e6088f082b07d4077d072706c3062c05f00559051004d4044903d803b6039403720350032e0319030402ef02cd02ab026f025a02450230021b020601f101dc01ba0198015c01470125010300e100bf009d0054003f002a00150000) else (0xd5c687d1065fd0c65dd0865bcbc637cb8635cb4633c685f9c645f7bf05d1bec5cfb4c57fb4857daa808604200180096e0ae04f017808203701800bc04001f0075f810007f03e81b80bc03b01bee030413a09a04cc7013805c01e00ec04001f00e80523c09e02f00f806e02000f80680331804c012407002000c8058029e60c80244e02000fe05c02080e006e0300100074034014d006403141820a004c025c12208e0460043f41e60ec06e02f2f00f804001e40ec07103280e37019a0c105e027413409100e5f810007f03e81b80bc03e01ddf810007f03e81c409e03e01d807f901680ac02200e805402400a0035e01f008003c81d80ba05501c4b823c0b705701b807c03701800bc04001f00d003a3807d03901580780220100074034012006002800d7e03f81f40f407102f00f805f2e03700f805e0230075c02c01520a60520222000f907b039418a0b8ff07903bc1c80cf0514001fa0fa07c83701772e038819c07c03b01800bc05a026ff079037c1a80cf0494e80f403e01e00ec05401a8c00e006e02000c8050022007fa06082f81760aa049e002a00d004902080f807803801800a404c01f00cff03f017c0bc05d824c075c00c804981c40a2011e2839419b80090028010407c03c01c00c00400110060022a0126028dc05e027412609197010407c03701780a80220078e02700fa05b01e00ec04001d00a47809e03e010007c034016af03780fc06002f81740ac04e8f01640ae03e010007c0351c04e01ec0b603c0100074029fa0fa07c837018207c8002080f8078038016808003a01a00a00470416e04101bc780bc05b01f00ec04001f00b7c83d81ca0d806482e00f12c03881b007803b01780b40490107603701820bb056827411803b0160073b01b80bc05d82c015a09d04600ec05801c,0x148c1474145c1444142c141413fc13e413cc13b4139c1384136c13541315128b122711eb117a110910a510830fec0f620f260ec20e5f0dfb0d8a0d1b0cb70c120b6d0b090abf0a760a2c09e30999092808df0888082407db073706e10698067505de05bc0580051c04ab045403f00399033502ec0262023301cf01790115008a0000)))) else (if page < 16 then (if page < 15 then (0xa881c80b405602a004a9607202d01580a8012ae81c80b405602a004a8a07202d01580a8012bd808802400a0030012de022009002800c004af808802400a0030012b2022009002800c004a3808802400a003001256022009002800c00487808802400a00300121a022009002800c00484808802400a0030012fa0ea03d01b80d806b02500aa5e0ea03d01b80d806b02500aa5a0ea03d01b80d806b02500aafe0ea03d01b80d806b02500aa820ea03d01b80d806b02500aa820e603b01b80d0067023009afa0e403a01b00d00650220092fa07401e00e006402400a4b40e803c01c00c8048014a081d007803801900900298d8bf20ae0176342fb82b805d7e0b9e0a801465c3198300081970c660ba01d5d02d38288045738b4a0a20115cc2d18288045c10db20e006d01800b5c10db60e003070237683800c1b68d5e0d606a01580a9b60d860d602b72e38183981c806603272e38283980cdcb0e2e0e603372e38283900c9cb0e060e40326ec36183680b5b68d620d402a6d835783500a9b08d320d402a57e2a9824812001200857e2aa82480255f0aa609200975639683a80d5d00e2e0ea0355540450210014004d0c65b0640123b51d041e4072eae0f203971419c040e28138081c405d710075c405b71006ddac1f807ceac72fe58705d60689,0xf040eba0e700e260ddc0d920d480cfe0cb40c6a0c200bd60b8c0b420ade0a7a0a1609b2094e08ea0886082f07d80781074f071d06eb06b906870655062305f105a50573054104f504c304770445041303e103af037d034b031902e7029b02690237020501d3019401620130010b00e800c500af00990083006d0048003000180000) else (0x5c02580f005602000e206e03600f006002d01500840232c05600f006002d015007400bc407f83c81be0d405f02e014c09b0495e01f00e005602000ec071032818007002c8e027007802000e8068022005bf02dc0fe07a03700f806e01f00d805ee015007802000e206e036018009c04c0180042580ac03901c40de03c01800bc05a02a01100480140060024b015807203881a80cc03c01800b4054022009002800c004bf03f81c00ac04001e80ec06e03000f80592f04f02400e407102600f807603701800a804001f00e804802200e005f203881b40cc02d01100480140060024b80e407103200f807603001780b404c022009002800c004f805602000f2076038819407803801800b40540249602b007803001680a802200596047015803c01800b405402000e8068019e40ed073033415a0a2f206682ec1700b705802b41520a204c824b801a00cd06002e016e0b005482440c0040010807c03b1e04f01fc09e03e017808003e01af2077839c1c80b805802ac1520a405173831c1700b005482938a0bb02000efc81c00c806002f81740b804f0180081d58e5a0e0068033c18009d04601c40da060026010005ba00cd05482881400920488238119700b7054828013a0990438063ab1cb419a0bc056829011803b01780af801a00c0058027813809104702300412805401a00600290130023ab1c0c1c8071037819009f9e0a2049024411e084bb050027412809104580721804c016004001a00a0027e83e41e60e0066830417607cdc06682f013a09a042c7809e04101b808003e01a00cca015004901c00c00520260127141800bb01ddc01e008003e81c40d005002080b7f419a0ad0518233a81b40ce065822bd00f807803a81c80d40660320150045c80d406603201680ac054011004b901a80cc06401100480140060025ec0e406a03301900457703901a80cc0640115bc0e406a03301900456d03901a80cc06401157c0e406a03301900455d03901a80cc0640115640e406a03301900455103901a80cc06401152c0e406a03301900454703901a80cc0640114ac0e406a03301900452703901a80cc06401146c0e406a03301900450d03901a80cc0640114240e406a0330190045c80b405602a008802400a0030012f607202d01580a8012b481c80b405602a004abe07202d01580a8012,0x1a7319c1195d18df185417f0177216da161b155c14d113eb136f12b0120c11a8111d10d4104a0f990f280eab0e620e320db50d010c910c2e0bae0b310ada0a810a3809e2098b092808df087b081707e70776073a06fe0681061205a30559050f04c5047b043103e7039d0353030902bf0275022b01e10197014d00de0094004a0000)) else (if page < 17 then (0xe006402400e2060028813ef007d03c81c4092019cd05e02c015a0aa05482440595007603400f806e03201800a404c02400b7c038015c08003b01d00d006001e00e006402e01200538015c0ac03d018007c03b01800b804001d00d002ef808003e81d00e206b01e00ee000fa07a03a01c40dc06c03400f00617e0be02a00fe07d03901c407603701800bc05202200f8074025c00cd06002ec15c0a804f027010007f03d01c40c004001d80c005e01f007de02e012807c03801800a804001f40e206e035018008003701800980300100030012020e006683001760b805702a013c09c03f81c40c004001d80c005e01f9802c011004802000d00500180095c0a803400f807603801800bc05a029013003b8019e0cd06002ec15c0a8050027013208e04001c40dc06002000f8076030017806802000a0037903341780ad055028811807203500b005202501100480140068e03e813807e03e01ec0e406a0330190078022010007402400a00344012007d03901c40da0690330190098030016008804001c00880380153608f02780fe07b01f00e006e032013007c0340160074041c00c105601f00f00600167e02000fa07a03a01b007c03c01d80a8035c80d40660168094044012005001b880ae04f02000fe04f01d80bc04001f00d70032018a0ac03501980c004501600880140069404041c00c105401f00e206001c00c0052026011c7013807d03901a80cc06402d0158076022010007c03a012005001a000fe07a03b01b807c03801b80c804c016bc04a01f00a804001e40ec07101c00c0052026f804001e40ec07403400f8070037019009802d7e080830415007f03701800bc03e01d80dc0510007f03d01d80dc03e01e00ec05401a80830415007f03701800be03e01e00ec06e03001780a805002600d005adc15c0ac04f027007603701800bc05a02000f807402200ebc04a01f00e00540240100076038818007003001480980211c04e01f40e405a02b00ec04402000f807402400a0030013901a80cc029012808802400a0034a01f00e005401c40c003801800a404c023e202b813c07f03e81c4076030017809804001f00d003b901c40d4069014808802400a0030013880ae04f02000fe07a03700f806002f013008003e01a0075701e807c03c01d80c005e02a013006801d5008003e81e80e206501e00e00600290134b815c07103580f8076030017803bd01b807c03c01d80c005e02a013006a1004800c00400120060024001fe0fd07903b819e0cd05f02f01760b704901fa000ff07903901a80cf05f02dc14409203f6082f81760b80548280122040e0066830017c0bb05c02a412206002000ec0595c09e03f813c07c03001780a804001f00d4001c00cd06002700fe07b038818008003b01b80c005e02d010007c03a010007802a000fd07d03e419a0bb03e7e83d01780b704e02000fe07b03901c40c004e02600ec06e03001780b404402000f807402c012008002800d7e05b82000fe07a01f00dc03e017007c6021009801c00a004001900b00500200060024001fc0e4071035018009c04c01f00f007603801b80c005e02d0110058024010005001800901070030413007c03000e406f6e08003f81b807c03701800bc05401f00b803eb813c03e01b80c005e02a010007c03400e003df025808003e81e80e203c01d80bc05b3808003e81c80d805a02b00f004402000e806802400a00300123807d03900f006e022010007c03a01a00b804801800a80038019e0cd05f02f01760b705701f80f80600175e01f00e005702000ec074034018007002e,0x2880282a27e0277d26f32642259e253a24bd23f122ff21f2210c209d20061ed31e081d2f1c491b971b331aa91a3a19af19181873179a1710167815e1154914cc13e61328126911aa113b10b00ffe0f820ec30e390daf0d3e0cc20c6b0bc60b3b0ad80a4109b708aa085306f9067b05e304bd045903c2032b02ad01e20130008b0000) else (if page < 18 then (0x2020fe07903c01c00cd05e02e016e0a004e8264118080d506682f014009d0467903901c00a804901a80cc06403000a3880fc07983c01c00be05e02e01620ae050027413209204800c38810107f03c81e00e006683041700b1057028814009d04c82401000308c03e01c00ae05402600f006e03000f806e0300178080032016008803b341780a004e824fab1c0c1c807903881a80d3c40be03fc1e40e406a033c19a0be051027412408003f01f40e806c8003fc1fa0ec06682f017609d03e7f83f01e40ef07203800f80600277102000ff07e83c81dc0e4067833417c0bc05c02740fc07cec05e02b414608c0167102000ff07903b81d40e4067833417c0bc051027412408c03f7903901c00ac03501980c80600167102000ff07903901c00cd05f02f015807e03e018009c02c8c02b813007103701b00a203e01d80e006002f0168080032016008803ab80dc03e01e00ec06002f016809001c00ce2026010007d03c81c40c005102600c005e02d011008003e019009004001f5c08003e81c40dc05001f00ec06002f016803a300f907b03a017009803c01d407002000c805a320bb05702780dc03e01d80c005e02000f805801d760ae04f02000fa07403701b0076030017808003e0160077e03c81e00e607203341780bb05802b413a06c0165f807002b00c002cae04001f40e807103580f8076030017803aa202f011007c02400f00272038013006a03301900c0018ba00e004c01800310007903881b80d806501d80c005e02de006682f81700ae04f02700e206002000c2a010007103701240600290130047ab1c0c2e00e404001c40dc05002480c005b760a804001fc0f207101d80dc06002f014da2aa5d58e060e404001fc0f207603881b80cc03e01e00ec06002d0150033ab1c0c1c8071036819805b0007d03d01c40dc03e01e00ec06002f016809b761abffc1dc0eb06783341760ad0357583341780bb05802b411802ce006683041460600160043341780bb05802b41520a204902441120840167382e01600a90520220051e40e6072038019a0c105d828812006001600a00212e079035017c0bc05d82e016e0ae04c82480dc03e01d00d806002f00755307e03c81c80e006a01f00e406a03301900c00540114041c00c104001f00dc060027812407c030017808c01d70080830415008003e01c40c004f02480c005f54c2e20f207203801a80c105f02ec15c0ac05402000fe07c03901b80d406403001780a803e01d00c005e0220070012b810007f03881ac0bc04f02480f806002f0074001fc0e206e03581780a003e01800afc81cc0e406683041760ad054828abf154c1c00920480180021740aa60e0051027012406000e57e0880248120084027812406002d010004801c004eac70307201a80cc064ae04001fc0dc069033817807c030017803bc01c80d406903301900900280115c41c00c805f02f01760ae04f01fc0fa07103701800bc04801d00c005e01f0075c417c0bc05d82b813c07f03e81c40dc05e02480e806002f00f803af00f804001e40ec06802c4001820be05e02e0122040,0x230222502207218a20be1fd81ef21eb61e5d1d841d131ca31be41b9b1acf1a5f19a018ba1830173d16a6160e156914ab140713c8133e12e71284124511c8113e10ce10410fb70fac0fa10ec60e6d0dd60dbe0d5b0cf80ca20c0b0bb50b110a2b097708c5082d06b6061f05a2053204d9047303cc038002f60287018700ae00570000) else (0xfd07b03b81ce0d606a834019e0bc05c02c81520a604f026012e094049024411c08c0330058021c80e0066830017c0b805702a413a08003f01f00e206f030010006001fe4070033417c0b8057027810007e03e81c40c0040018007e5c0ae03700dc06002f014807c01d0007d03a01c40dc06b01f00ec06002f0137d03881b807c03b01800bc05a02901371034819c07c03b01c00dc06002f016805aec15c0a804001f40e206501f00ec07003001780a404c00eff07703ac19e0cd05d82b7ab1c0c1c8071037819005fd58e060e405e02ec15a0a404601f40e206d0357003341820be05c02b813c08003f01c40c0040018007fab1c5c3880ea07302a010007d03c81c407c030014808003201600472838019a0c105c02b815809e04e826010007d03c81c40c0030017007c023d00cd06483101700b7054829014409d049022a000fd072833417809d03e6082741340990467a03b01ca0c906202a7880f207803341820be05c02b81580a204e826412004001871023c0ff07903b81a00cf066832418c0bc04f027412408e046013804001f00cff83c81dc0dd068033c19a0c904e824811c04ee4070032018a0a804c02000e206e035018008a0300178060023e40d406683201820ba05c02b41500a004f0274132090,0xea00d6d0c880bca0b590acf0a5309ca090c08b6085d07c307120637054504ae0457041b03d203130213017c00b10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1175 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6332 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank) i else 0x2040408000618000110402404196500000000040000000000000000000410000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6333 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6333 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6333 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6333 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6333 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6333 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6333 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6333 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6333 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6333 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6333 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6333 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6333 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6333 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6333 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6333 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6333 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6333 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 23, refAt (1152+i.val)<6333 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1175) : refAt i<6333 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6333, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1175) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6333, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1175
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70d00bbc0f2c02ef03af00bbc0e2402ef003300bbc009c02ef04d900bbc0fd402ef023900bbc207c02ef030700bbc1f3402ef018100bbc0e6c02ef026500bbc111402ef056700bbc010c02ef01770264c022c099306b30264c2484099301b100d2405de030201778013805de0066017780e3805de0e1a017781e5805de0e660177838f805de03ae0177815f805de034a017783f9805de0346017781e1805de0242017780bb8132611b60170815fc15d4057f01af015fc080c101101c780c48071e031e01c7838f81cca027f0917009fc12e4027f08c3009fc24a4027f04e1009fc0afc027f00f9009fc04fc038f049700e3c020c038f056500e3c071c099307110264c19f4099300330264c0654099304d70264c03140993012f0264c05bc099301b103364071e117201c7824b8071e09c201c7818d8071e0c2601c7823d8071e08fa01c782108071e083e01c783908071e0dce01c783a28071e0dd601c783778071e0e9601c7837d8071e0dfe01c784588071e0e7a01c7826e8071e09b601c7838a8071e09c601c7825c8071e072e01c783868071e0e1e01c781aa8071e038e04c982648133e09b204cf80198133e018a04cf806b8133e099e07b3825381ece047a07b3819c81ece06c607b3830281ece0c0e07b3814381ece056e025c8267c0e9c099f05710267c027c099f08650267c152c099f00b70267c0594116904c9838681326092e04c9827081326063604c983098132609c604c9825c81326084204c9826e8132608fa04c9835b8132611d204c981ba8132609be04c980b681326068604c9825381326013e04c982a581326019204c9806a80252068706b701a1c1c3c0687035501a1c1c2c0687033901a1c24740687036301a1c18ac0687063f01a1c0d14068706b101b54071e117201c782708071e09c601c783878071e06aa01c783868071e092e01c7818d8071e0c2601c7823d8071e08fa01c782108071e083e01c783908071e0dce01c783a28071e0dd601c783778071e0e9601c7837d8071e0dfe01c784588071e0e7a01c7826e8071e09b601c7838a8071e079201c780ca8071e123601c7826c8071e02d201c782a78071e11d201c7804a8071e06ea01c7805d8071e038e0343826f80d0e0d9e0343849c80d0e07a20343825380d0e06d60343819c80d0e0d620343831f80d8a057f0613015fc138c057f0421015fc1374057f047d015fc1c24057f04c9015fc0f6c057f03dd015fc1c4c057f067d015fc0b54057f06b7015fc1ac4057f07d1015fc1ecc057f0355015fc17fc057f036b015fc0afc0687034701a1c09640c2d013f845c804fe1186013f848b804fe1252013f8495804fe09c2013f823d804fe08fa013f8210804fe083e013f8390804fe0dce013f83a2804fe0dd6013f8377804fe0e96013f837d804fe0dfe013f8458804fe0e7a013f826e804fe09b6013f838a804fe0e0a013f8271804fe0972013f807c804fe11da013f8386804fe099e013f81ed804fe07ba013f8388804fe0e26013f833e804fe06aa013f816a804fe0066013f835b804fe0d62013f826b804fe06d6013f81b7804fe025e013f8089804fe022a013f81e8804fe0696013f8398804fe09be013f839f804fe02d6013f8336804fe0362013f80e7804fe018a013f8441804fe0116013f809f80d0e0e6e034381a181cea11db09170476c137411db08ed0498c19f4126307d303e8423b6117208ed848b823b6097208ed807c823b6118608ed8494823b6125608ed8270823b6063608ed8309823b608f608ed823e823b6084208ed820f823b60e4208ed8373823b60e8a08ed8375823b60dde08ed83a5823b60df608ed837f823b6116208ed839e823b609ba08ed826d823b60e2a08ed8271823b60e1608ed8387823b606aa08ed8498823b6126e08ed82b8823b6013e08ed8063823b6036208ed806b823b6039608ed849c823b6126a08ed849d823b6078208ed8315823b6066608ed8476824f606c6093d81ba824f6079e093d826f824f60ad2093d80b0824f6036e01c0849dc0e9c127703a3049dc1c14127703cb049dc22d412770737049dc24cc127701a5049dc02dc12770271049dc08bc127703c3049dc0e7c04ed093982b8824e60aa6093980bf81a12126b08b9049ac0f2c126b04e1049ac0d54126b0937049ac0e9c126b0297049ac12e4126b009f049ac031c126b00d7049ac06c4126b0571049ac0c6c126b0613049ac11ec126b047d049ac1084126b041f049ac1c84126b06e7049ac1d14126b06eb049ac1bbc126b074b049ac1bec126b06ff049ac22c4126b073d049ac1374126b04db049ac1c54126b0933049ac0f04126b062b049ac0ccc126b08ed049ac0dd4126b0935026f424de09c20937818d824de0c26093781cb824de094e0937811e824de0672093782fb824de06c609378143824de0c0e0937815b80972126b0569049ac0f2c126b03a7049ac15c4126b009f049ac0a5c126b00c7049ac06c4126b00d7049ac072c126b0933049ac0f04126b0161049ac06dc126b062b049ac0704126b0333049ac0f3c06c5093381d3824ce074609338382824ce07960933845a824ce0e6e093380d2824ce016e09338138824ce0786093381cf809e2126308b90498c1c3c1263070b0498c155c126309170498c12e4126300f90498c230c126309290498c24ac126304e10498c184c1263047b0498c11f4126304210498c107c126307210498c1b9c126307450498c1bac126306ef0498c1d2c126306fb0498c1bfc126308b10498c1cf4126304dd0498c136c126307150498c1c14126304e30498c0e24126300330498c009c126304d90498c0fd4126306b70498c2094126302390498c0c1c1263081f0498c0dd4126307cd0498c027c126304df0498c0994126304450498c010c1263092f0498c22d4126308c50496424be0ad2092f8045824be036e092f8064824be01ca00e28496c1c3c125b03550496c1c2c125b05ff0496c184c125b07370496c0d14125b02710496c0dac125b02ad0496c1ac4125b031f0496c17b41259) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c980e3813260e1204c9807c813260e1604c981e581326075e04c981d381326030204c9804f8132611b204c9806381326076204c980d88132601ae04c980ff813260c8604c980d2813260d0a04c9805a8132603ae04c981e181326024204c982ac813260abe04c981c3813260e3e04c9826b8132603de04c983998132605a604c981dd81326124204c980b08132605ea04c980218132609be04c98316813260ca204c9819f80d3a02ef08b900bbc0e8c02ef04dd00bbc136c02ef071500bbc11ec02ef047d00bbc108402ef041f00bbc1c8402ef06e700bbc1d1402ef06eb00bbc1bbc02ef074b00bbc1bec02ef06ff00bbc22c402ef073d00bbc141402ef01c700bbc1c2402ef00f900bbc1c3c02ef) (ReplayFast.packedGroup 2 0x4c9845c813260d4604c98386813260aea04c981eb81326097204c9826e8132609b604c9838a8132608f604c9823e81326084204c9820f813260e4204c98373813260e8a04c98375813260dde04c983a5813260df604c9837f81326116204c9839e813260a0a04c9830e813260c3e))))
def a0 : List (Nat × Nat) := [(159,0x1c80e006682f81700ae04f02000fc071030010006001f), (187,0xe203a81cc0e0066830017c0b8054827410007d03881900c004001800bc03e00f), (227,0x1d58e2e0ea07301c40de02f), (351,0xb882000fa07a03880ec05e02d), (417,0x7101fe0fd07903901b80cf06682f81780ad05102480fc07c), (612,0x7f83941c00cd06002e015c08003e81c40c004001800b403e00e), (1174,0x72e38187101fe0fd07903b81c80d006782f81700a904f0274130092048823811807e033019002c010), (1175,0x2b80f206e03380f806e03201800bc054016), (1177,0xeac7030b804b01c80b805b82c015208003881b80cc06401e00c005a02a), (1179,0x7d038019a0c005d82a413a07c030010007602c), (1180,0x25807103280ec05e02d), (1181,0xeac7030b804b01c80b805b82a412208003881b80cc06401e00c005a02a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f980ab80be60f4e02f983d480be60a7a06ac80b9c22e402e7070d00b9c035c02e7093900b9c039402e701b100b9c085c02e7009f00b9c15c402e703a700b9c1c3c02e7070900b9c064c02e700fd00b9c0f6402e7039700b9c0f2c02e703af00b9c0fac02e703e300b9c224c02e703fd00b9c0fec02e703e900b9c100402e706e900b9c242402e7071500b9c0c6c02e7074700b9c0f9402e706ed00b9c159c02e7004300b9c1bc402e706f500b9c1bec02e706ff00b9c22c402e7073d00b9c18b402e708b500b9c0be402e7088d00b9c069402e701a300b9c1a1402e700b500b9c189402e701db00b9c1d8c02e703c300b9c048402e7055100b9c0e1c02e7020b00b9c14c402e7002100b9c06d402e7017300b8418b60e12062d8386818b60aae062d80dd818b6011600e2828ac1c340a2b009f028ac0e9c0a2b070f028ac03e40a2b0709028ac155c0a2b070b028ac064c0a2b00fd028ac0f2c0a2b03af028ac009c0a2b080d028ac0fac0a2b03fd028ac10040a2b0909028ac0c6c0a2b03e5028ac159c0a2b05150316c19740c5b00e50316c038c0c5b03d10316c06d40c5b01bb0316c0ffc0c5b02f90316c0ddc0c5b06370316c0c9c06a50515845c81456004e051581f58145607d2051581f181456112605158374814560e8e05158376814560de20515837a814560df60515837f8145611620515839e814560ace051581fe8145607f60515838a8145607c20515807e81456013e051580c981456101a0515801781456005605158019814560ae2051582ab814560796051580458145601be0515845a8145605f2051583128145609920515840881456111a0515842a814560a760515849c814560eaa051580d7814560b6201a48264c009c0993002b0264c00cc0993009f0264c15c4099301930264c03f4099303d90264c0f2c099301db0264c082c099308430264c086c0993075f0264c0154099307f30264c0eb40993013d02bf40be6117202f981f580be607d202f981f180be6112602f9837480be60e8e02f9837680be60de202f9837a80be60df602f9837f80be6116202f9839e80be607fa02f981fd80be60e2a02f9845a80be60e0a02f9820080be60c5602f9839b80be606ae02f9846280be60d1e03fe8174c230c05d3070f0174c03e405d3070b0174c001405d300fd0174c184405d303d90174c0f2c05d303d70174c004405d3013f0174c009c05d302f90174c12bc05d304ad0174c0ba409930715038240be601fa02f9800880be60e1a02f982ba80be603aa02f981eb80be60e1202f980c980be6074602f9830880be607b202f981e580be6047a02f9814680be60cfe02f982fb80be6059e02f9816880be6078e02f9814580be606fe02f981cd80be6074a02f981e980be602ee02f9810b80be6036202f9807980be603fe02f9810580be60dc202f980d280be6034602f9835780be603ea02f982e780be6037a02f980dd80be602aa02f981e180be60c8202f9809080be60a7202f982ed80be60f0601708174c0f2c05d300050174c0f6405d308c30174c184405d3070b0174c1c3c05d300f90174c0f5c05d300fd0174c004405d3013f0174c009c05d3070d0174c075405d307090174c064c05d308cf0174c12bc05d304730174c242405d306f10174c10fc05d306f50174c01f405d305670174c010c05d306fb0174c235405d306ff0174c22c405d3073d0174c05dc05d302170174c082c05d303d10174c06d405d301bb0174c12c405d302e50174c1cdc05d308e30174c0c9c05d308d7046640b960e1e02e5838680b9602fa02e582ec8234a02ef070f00bbc1c3402ef070b00bbc1c2402ef00fd00bbc0f6402ef00c500bbc031c02ef00df00bbc03a402ef020b00bbc08440d85013f81d1804fe1156013f81fe804fe07de013f8452804fe051a013f82fb804fe04e2013f8167804fe04f2013f819380dfa01f302690410400460e1a001182ba8004603aa00118385800460e12001180c98004607b2001184598004601be0011810580046042a0011810f82022000b08b90002c230c000b03cb0002c0ebc000b09170002c11f4000b04dd0002c1084000b04db0002c11ec000b041f0002c12e4000b04e30002c1c54000b07210002c1b9c000b07450002c1bac000b06ef0002c1d2c000b06fb0002c1bfc000b08b10002c1cf4000b05050002c04fc000b061d0002c187c000b06a30002c1c24000b070b0002c1c34000b070f0002c03e4000b060d0002c17fc000b01c70002c1324000b03d70002c05dc000b04970002c020c000b05650002c248c000b04a70002c08f4000b03370002c17f4000b02870002c0a14000b03a50002c0ae4000b027b0002c0a54000b00c90002c0e2c000b01b10002c0354000b01cb0002c184c000b01a50002c0684000b07c50002c0254000b01790002c0ec4000b03850002c1454000b00050008c135c002302d30008c0be4002302f50008c0c64002300110172c0c540f5900118175800460c2e0011835880046068e0011816d8004606e2001181728004605ce0011817480de2000b04970002c0044000b00050316c11140c5b086b0316c17a40c5b063903044184e077e061381e18184e02da061380b78184e09be0613826b8184e0c720613816980c82099306a30264c1c3c0993060d0264c13840993031b0264c0cd40993063d0264c0d5406c50177845c805de0bf20177825c805de09ba0177826d805de0e2a0177823d805de08fa01778210805de083e01778390805de0dce017783a2805de0dd601778377805de0e960177837d805de0dfe01778458805de0e7a01778282805de0c3a0177830f805de038e01778351805de0e1e01778306805de0e120177807c805de0e1a017781df805de0796017780bb813260992061382538184e103e0613811e8184e066e061381438184e07ea061381d28184e04f6061380638184e0362061382678184e09ae061380998184e0cda061380d18184e02c6061380bc8184e0e3e07328267c17e4099f06a30267c1c2c099f02d30267c0cb41221) (ReplayFast.packedGroup 3 0x42f81bb810be079e042f831f810be0c2e042f8245810be0496042f80da810be0cb2042f81db8094a04ff08c3013fc0c6c04ff03a7013fc1c3404ff0571013fc1f8c04ff070b013fc1c3c04ff05ff013fc1c2404ff0557013fc184404ff03cb013fc18a404ff03c5013fc0d5c04ff0909013fc232404ff068f013fc01f404ff0043013fc01d404ff00e3013fc0e5404ff0539013fc014c04ff05cf013fc06d404ff07b9013fc0b1404ff0489013fc10bc04ff027f0320c1fbc0c830383032240be60e1a02f9838480be601fa02f9827a80be6091a02f9821880be6091e02f9848480be60c5602f9822880be6078a02f9803e80be60ace02f9802180be600ea02f9803880be60c5a02f9802a80be600a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x709013fc1c3404ff0557013fc09fc06a3062b01a8c17c406a3042f01a8c0e4c06a3004301a8c038c06a303d101a8c06d406a302ad01a8c122c06a3064b01a8c186406a3037701a8c18dc06a1042f82f7810be0bc6042f8385810be0e1e042f82ff810be0e12042f8308810be0876042f8133810be0bd2042f836f810be059a042f8304810be04b2) (ReplayFast.packedGroup 0 0x13fc230c04ff031b013fc1c2c04ff070f013fc17fc04ff))))
def a1 : List (Nat × Nat) := [(2,0xe006682f81700ae04f02000fc071030010006001f), (8,0x1c404001fc0fa07101f00c005e02d), (124,0x6082f81760b80548274122040), (159,0x3f81f80f0072038019a0c105f02f01760b805b82a41200800300100058010), (185,0x71025e0e407003341820be05c02b813a09004001fc0f8071030010006002f01680a003e010), (187,0xe204b815c08003f81e80dc030017808003e00e), (319,0x1c40bc04d825811e07e83c81cc0e407003341820be05c02b813c09003f81f00e2066032018008003e01c00c005a02a013007c02200e), (370,0x3880ae04f02000fa071037019406002f010007c02c00e), (372,0x3880e407003341820be05c02b815209e04001f40e206002000c005e01f), (380,0x38813608f04601f80f207803981c80e0066830417c0b805702b013c09d04801fc0f8064030010006002f00f804401c004), (535,0x1c40bc03f41e40e006e030417c0b805182740fe0710300100070018), (612,0x3a810007f03b01c40d806b030013007603001780b403e00f), (615,0xe506683241700a9051027412408a), (650,0x1c4072038019a0c105f02e015c0a904e82000fe07c038818008003001780b403e00f), (777,0x3b01ca0e006683001480710348180080029), (790,0xe204d80fe06701f00e005e016)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32380d180c8e0cda0323805880c8e00820323808e80c8e0a2e0323827380c8e084607a68174c22e405d304f50174c13ac05d301150174c044c11410293845c80a4e10fe029380c980a4e07b2029381fe80a4e07d2029381f580a4e07c60293844980a4e07f6029381fb80a4e0e2a0293837480a4e022a0293844c80a4e0e8e0293837680a4e0de20293837a80a4e0df60293837f80a4e11620293839e80a4e111a0293845f80a4e0436029380d880a4e040e029382e18031200af0193002bc03f400af03d9002bc19d400af08d9002bc06ac00af021b002bc06c400af02f9002bc081c00af0209002bc1af400af00c5002bc031c00af05c3002bc074400af01d3002bc028400af0173002bc106c00af04d1002bc045400af0117002bc1e3400af07a7002bc14a400af006f002bc0e5400ad017380c9805ce110a0886809fc1844027f0269009fc0a4c05a100f98461803e605d200f980b9803e601f2013f8257804fe09ee013f811e804fe0672067e807cc0f2c01f308c3007cc001401f303d9007cc1c2c01f3070f007cc05cc01f3013f007cc009c01f302e9007cc064c01f300fd007cc184401f301cb007cc034c01f30217007cc06c401f300f90191c08f40647028d0191c19fc064705f70191c0b3c0647028b0191c0f1c064703390191c17cc064701a50191c23440647037f0191c1f5c064703c30191c0f04064702710191c1f54064703410191403e607b200f98385803e60e1e00f9809f803e601f2035f838680d7e0e12035f823980d7e0966035f848480d7e0636035f821f80d7e00fa035f802180d7e00ea035f807680d7e0416035f81e880d7e036a035f842c80d7e0962035f835a80d7e0c6e035f81ab80d7e06a6035f8193818aa0397070f00e5c1c340397070b00e5c1c240397019300e5c03f4039703d900e5c0314039700c700e5c20ac0397008b00e5c037c039700d900e5c03ac0397020b00e5c05dc0397021d00e5c0e6c039702d100e5c0b340397028d00e5c2164039708e300e5c0f4c0d9d013f807c804fe0c22013f81f7804fe027e01cb811e8072e0672067e80b9c0ba402e708c300b9c1c3c02e700f900b9c1c3402e7070900b9c001402e7019300b9c03f402e703a300b9c184402e703d900b9c0f2c02e703a700b9c15c402e7009f00b9c145402e700c700b9c085c02e701b100b9c035c02e7093900b9c05cc039707e300e5c0be4039701cb01afc10a406bf048501afc13dc06bf031b01afc1b4406bf07bb01afc0f1c06bf04f301afc1ffc06bf01a501afc02d406bf01b501afc058406bf001301afc082c06bf01db01afc03b406bf080b03d34072e000a01cb807e8072e032601cb83868072e013e01cb84618072e05d201cb828a8072e018e01cb810b8072e05f201cb838a8072a05f303d9017cc173c05f305d101054072e074e01cb80028072e032601cb83868072e013e01cb807e8072e118601cb81748072e0a2a01cb80638072e01ae01cb82b88072e074601cb83878072e01f201cb80b98072e0fc601cb849c8072e042e01cb80698072e019e01cb83858072e0bfe01cb83848072e0c2201cb81ec8072e079601cb81d78072e0e0a01cb80e580be60c4e02f9831280be6078202f9813880be6121202f9817c80d7e0636035f81a880d7e111a035f846480d7e0e7a035f803e80d7e0086035f845880d7e00ea035f837f80d7e072a035f829c80d7e01da035f802980d7e0df6035f810580d7e04fe035f837a80d7e07a2035f80da80d7e0de2035f815680d7e0dda035f82f380d7e0e46035f837480d7e0e8e035f824480d7e06ee035f831b80d7e064e035281a8c0f0406a3062501a8c1c3406a300d701a8c24e406a301b101a8c085c06a3009f01a8c15c406a303a701a8c1c2406a3019301a8c03f406a303d901a8c0f2c06a301db01a8c05ec06a3076301a8c082c06a3020901a8c069406a301a301a8c02d406a303ad01a8c14c406a301b501a8c056406a3015501a8c0f0c06a3012101a8c15fc06a3017500b840be6117202f982ff80be607b202f9821980be60e0e02f9827a80be6091a02f9821880be608a202f9839080be60e2e02f9803e80be60ace02f9802180be60dce02f9828380be600e202f9803a80be60e8a02f9839780be602aa02f981ca80be601da02f9802980be60dd602f9839e80be6041602f9837780be6116202f981e880be60de602f9837f80be6055a02f9837c80be60df602f9828080be60dea02f9837880be60dda02f983a380be60dd202f9839180be604fe02f9818a80be6063202f981af80be60c2e02f9839680be6058a02f9812680be60e4e02f9814080be60a7a02f982ef80be60d5a06e4813fc159c04ff0397013fc1ee404ff071b013fc178404ff0235013fc1b9404ff025d013fc0e3c0d5901cb81d38072e000a01cb80c98072e0e1a01cb804f8072e01fa01cb80638072e01ae01cb82b88072e0fc601cb849c8072e0396027f8072809fe042e027f8069809fe019e027f8384809fe07b2027f8461809fe0796027f817c809fe0636027f813f80d4603760351810580d4607aa0351834780d4606a2042f82b3810be0ad2042f8227810be0916090881a8c0c6c06a3068f01a8c1c2406a301bb01a8c03f406a3061101a8c0f2c06a3062d01a8c010c06a3042f01a8c242406a3062b01a8c113c06a3033301a8c058406a3036301a8c0f3c0381027f8461809fe0796027f8002809fe074e027f80c9809fe0e1a027f804f809fe01fa027f8063809fe019e027f8069809fe01ca027f806b809fe1272027f82b8809fe0fc6027f817c809fe0636027f80e5809fe042e027f8387809fe0e16027f8384809fe0c22027f81ec809fe0e6e027f839e809fe1162027f837f809fe0df6027f837a809fe0de2027f8376809fe06a2027f813f8156601ba0559806f815660416055980768156600ea055981cd8156600fa0559816881566059a0559846381566085e08f681a8c184406a3039701a8c156406a3056701a8c197c06a308c701a8c0e1c06a3026701a8c17a404b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5ff0058c081c016303d101544023e074a008f81d08023e0c22008f81ec8023e0162008f817c8023e0412008f83c78023e07aa008f804780af60d5602bd816080af6057a032381c180c8e0bea0323812b81912016303cb0058c08340163021b0058c0c8c016301a30058c148c016300b1002040d7e0142035f805180d7e05aa035f80c980d7e07b2035f81e580d7e0116035f804480d7e05d2035f818d80d7e06be042f80bf810be022a042f80d1810be0436042f8103810be0412042f80da810be07aa042f8347813a206bf03d901afc0c8c06bf02f901afc081c06bf020901afc1e9406bf01b501afc0f5406bf01e101afc1a3c06bf059101afc13a406bf011703d340c8e07960323810680c8e0436) (ReplayFast.packedGroup 2 0x8f816c8023e0326008f83088023e0d7a008f80628023e018e008f81d08023e074a008f80518023e0142008f81548023e057a008f81af8023e0162008e815ec18cc057b0635016040aa6032602a981ec80aa6079602a9844580aa60b8602a980d080aa6043602068058c0f64016303cb0058c05fc016301150058c068c016304cb0058c086c0163))))
def a2 : List (Nat × Nat) := [(43,0xe0064031417c0bc057027810007f03e81c40c005e028011406002f016807c03800e), (71,0x12e072038019a0c8062830417c0bb05c02b813a09004001fc0f807103001780a004501f00e806002f01680a002200e), (124,0x1c4072038019a0c105f02e015c0a904f02000e206002000c005e01f), (159,0x30417c0b80548274122040), (185,0x2e20e006402f81780bb05702780fe07d03881800bc03a01800bc03e00e), (229,0x38812e07903901c00c105f02f01700ae05482000fe07c038818008003001780b003e00e), (319,0x55408c037019a0bc04e826806e02000c8044014004), (329,0x3901c00c806282b812008003f81c40c005e027811407c03001780b402000e), (340,0x5702000fe07103381780a003e01800bc04e00e), (350,0x1e60be05e02ec15403a), (372,0xfc07903901c00d406403140f806a033018008a022), (380,0x2fc08003f81cc0dc03e), (424,0x1c4097839c10007f03881ac09803001780b405001f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a9838680aa60e1e02a9800880aa6101e02a9804f80aa6018e02a9806780aa601a602a9810b80aa601aa02a9815380aa6055202fb81bb80bee05f60323821e80c8e117a044e817dc03f405f703d9017dc010c05f708f5017dc01d405f701b5017dc03b4041502a9825080aa608a202a9804180aa60a9602a980058025a054f03ed0153c1004054f08bd0153c0ddc07fd00f9807e803e6006600f98013803e60e2200f981f6803e60e1200f98386803e60e1e00f98008803e6117a00f98200803e606ee03fe8000c0e9c000300050000c064c000300fd0000c230c000306110000c0f64000303cb0000c04fc000300a10000c188c000306210000c1a8c000305f90000c1c240003070d0000c2424000300110000c15c40003009f0000c03e4000300c70000c085c000300e50000c0004054f01bb0153c082c054f03d50153c0784054f04510153c0c6c054f03350153c18f406c501e183848078601fa01e182b3807860086062c8000c1884000300fd0000c064c000306a30000c1c340003009f0000c031c000302170000c0be4000307150000c035c000301b10000c0334000300d30000c15c4000300110000c1c3c000307090000c0efc0003061f0000c1874000306230000c0e9c000303cb0000c0ebc000301e10000c068c000303c70000c05ec0003071f0000c1ccc000305050000c1cf4000308b10000c1bfc000306fb0000c1bd4000306f10000c1bb4000308c70000c0474000300430000c1f8c0003007d0000c04640003003d0000c01d4000301590000c0034000300010153c14e4054f00530153c1e9c054f040f0153c1234054f04830153c11fc054f04cf0153c0c6c054f02d30153c0c14054f02ef017d4078601fa01e180c9807860d4601e1838680786013e01e1806380786042e01e1817c8078601ae01e1806980786019e01e18008807860e1e01e18384807860c3a01e183118078607b201e181d88078604fe01e18399807860a0a01e1839e80786116201e1837f807860df601e1837a807860de201e1837680786118e01e1808e8078603c202a782b380a9e008602a7803e80a9e05a602a7803a80a9e11be02a7807680a9e078e02a7810580a9e121602a780da80a9e0c7a02a7831c813f204ff0621013fc1c5404ff00d7013fc1a8c04ff070d013fc15c404ff061f013fc0e9c04ff03af013fc141c04ff071f013fc1c5c04ff01db013fc05ec04ff0763013fc1c1c04ff00b5013fc0eb404ff031b013fc0cd404ff0387017b407860ae201e181d380786118e01e1802180786023a01e183f180786026601e183528078600fa01e1823f80786084601e182758078600ea01e183a380786063601e181ca8078600a601e18374807860e46027e808ec22e4023b03e9008ec0f8c023b0893008ec1d1c0dd1011981ec80466041201198076801ba01f308b9007cc1a8c01f3070f007cc1c2c01f305ff007cc1c3401f30709007cc155c01f30621007cc187401f30623007cc03f401f30611007cc0f6401f30027007cc203401f303e9007cc0f8c01f30893007cc0fec01f303e5007cc100401f306e9007cc1c5401f30567007cc0c6c01f30335007cc18f401f3090f007cc1d1c01f30705007cc0d8c01f30609007cc0ddc01f306ed007cc0f5401f30359007cc0e3c01f305ed007cc0ffc01f306f1007cc06d401f3092f007cc1bd401f30843007cc082c01f30735007cc1bec01f30055007cc017c01f3020f007cc1bfc01f30741007cc013401f30141039440286118600a1809f80286000a00a181ec80286079600a1807e80286032600a1807c8028607b600a181ee802860e2200a1833e80286006600a180ac8028610fe00a1805080466023a0119809580466023201e1806380786042e01e180d880786041201e180d180786078e01e182e380786025a01e182578238a025b023d033f40466074a0119844b804660232012d82578238a025701930095c0f2c0257088b0095c0aa4025701a10095c06c40189011d81e5804760b6e011d808a804760346011d8254804760362011d808c80476074a00c6808cc18440233023d008cc0a34023305f701454028601f200a1833e802860e2200a1846180286027e00a1843f80286000a00a180ac80286006600a181ee8028607b600a180c98028601fa00a183088028607b200a181cb80286079600a181d78028600ae00a181498028601420119805880466042e01198066804660362011980968046605f201198104804660346011983368046607aa011981e38046602fe011980bd804661116011980b580466023a011980ee804660b4e01198268804660232012a80b5c184402d7048d00b5c11fc02d7031b00b5c227c06c9011d845c804760f2a011d808e805ae0902016b8212805ae0846016b8390805ae0dce016b83a2805ae0dd6016b836b805ae0dde016b838a805ae0de6016b8446805ae0e32016b839e805ae116206fe808ec047402d7011900b5c010402d7012b00b5c004c02d703ad02be402c6117200b180c9802c60d7a00b18062802c6018e00b18154802c6013e00b18051802c608f200b1820d802c609a600b18268802c609aa00b1820e802c6022a00b1838a802c60e4200b18446802c60dce00b1839e802c60e8a00b18458802c60dd600b1837f802c60dde00b1837d81d22014300050050c230c0143013f0050c03f4014300f90050c0f6c014303dd0050c1c440143067d0050c00cc014301590050c0a4c014303970050c18440143087f0050c015c014301930050c0e8c014303d90050c0f2c014307d30050c023c014300d30050c085c014301b10050c04b4014302f90050c081c014302090050c068c0143066d0050c0f44014303d50050c0f1c0143017f0050c05ec0143088b0050c0284016301b50058c05ac0163047f0058c132c016307a50058c17fc016302a70058c0784016303910058c16a400dd00a181ea802860c2200a18050802c6091a00b18244802c6063600b181bb80d92014303d50050c1e94014308890050c0784014301190050c169c0255) (ReplayFast.packedGroup 3 0x17b04194023e10fe008f80958023e0526008f816a8023e0326008f83088023e0d7a008f80638023e0162008f81d28023e0146008f80478026e057a009b84818026e05d2009b82a58026e0ad6009b80058026e06ee009b801e8026e0136032380d380c8e01260323844e80c8e02da04e8817dc03f405f703db017dc0f7405f70711017dc03e405f70159017dc0a4c05f7087f017dc0e9c05f70193017dc0f6405f707d3017dc15c405f7009f017dc02c405f7081d017dc034c05f70217017dc033405f701b1017dc035c05f70539017dc014c05f70071017dc0be405f70209017dc00f405f7089d017dc19b405f707e3017dc076c05f70521017dc126405f7047f041940aa6032602a9807e80aa60e12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39b0038c099c00e300f90038c0aa400e303db0038c0f7400e307110038c19f400e301590038c21fc00e302930038c015c00e302fb0038c023c00e300d30038c085c00e300cd0038c06c400e307d90038c01c4013702f9004dc00f40137003f004dc2274013701a3004dc19b401370539004dc14b401370521004dc144401370499004dc11fc0137) (ReplayFast.packedGroup 1 0xe300010038c0e9c00e300050038c064c00e300fd0038c230c00e306110038c0e5c00e303cb0038c0a6400e302cf0038c0b4400e3))))
def a3 : List (Nat × Nat) := [(0,0x7003341820be05c02b815209e04001c40c004001800bc05a01f), (56,0xe407003341820be05c02b813c09004001c40c004001800bc05a01f), (80,0x72038019a0c105f02e015c0a904f02000e206002000c005e01f), (88,0x4b81c80e006403141740ae04001fc0e206002f014008a03e01800bc05a00e), (124,0x4041c00c1054024010007f038818008003001780b403e00f), (140,0x17e08f02ec13c08003f81b80bc03e01d807c02c00e), (142,0xba00e005102400c0010), (149,0x2b810007f038819c0bc05001f00c005e00e), (150,0x3b019a0c105682a413a02c), (181,0xfa076038019a0c8060827410007c037018009e03e01800bc04600e), (240,0x71026c07f03380bc03e019), (319,0xe5a12f072834019a09d03f81f00e407103700c005a02a), (339,0x8083801820bb054024010007f03e01c40c003b01b80c005e010), (340,0x7102020e006082b815009e04c024010007f038818006002f016808003e00e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23d0051c0c8c059900a18387802860e1a00a18384802860c2200a180138028607da00a184558028607fa00a181f78028607d200a181fd8028607c200a1808e80286117a00a1811e802860dda00a181ff802860de200a1837a802860df600a1837f80286116200a1839e8028600e200a1820080286054e00a1818d802860c6e06568038c1c2400e300830038c00bc00e3002b0038c1c3400e301930038c03f400e301d50038c15d400e300710050c1974014308290050c085c0143006b0370401c60e1200718041801c60e1a007182ba801c60aca007180ea801c6105a0071838a801c60326007181ec801c6074a00718055801c610c200718446801c60376007180b2801c60416007181098025200af0001002bc001400af0193002bc03f400af08c3002bc184400af03d9002bc0f2c00af013f002bc028400af0623002bc188400af06a3002bc1c2400af070d002bc1c3c00af0003002bc0fbc00af0909002bc009c00af043f002bc010c00af007d002bc235400af00570038c12cc00e3031b0038c0cd400e3063d0038c243c00e303630038c216400e303d50038c06d400e301770038c085c0fd9005784678015e0de20057837a8015e0df60057837f8015e11620057839e8015e0a0a005783848015e087e005780218015e0ace005783108015e095a0057838a8015e0e1a0057830f8015e0c3a005780c98015e01fa005781ec8015e03aa005780bb8015e042e005780728015e0fda005783168015e07a2005780da8015e0e66005782588015e0e3e005781958015e11ae08cc8001c08f400070337033f40006000a000180c98000601fa00018461800060c22000181ec80006072e000181e580006075e000180008000e00ae000383108000e0d46000383848000e0e16000383868000e0e1e000380088000e0aae000382b88000e013e000380388000e07160003811c8000e04d2000384408000e11fe000384078000e011e0003827a8000e091a000382188000e0942000382288000e0a96000380418000e00860003832e8000e0526000384328000e01a60003810b8000e01aa0003806b8000e01ca000380798000e11ba000380b28000e02320003804d8000e0d0a000380718000e0a22000380018028e040a00a383f48028e00a606ae8047c1a8c011f070f0047c1c34011f06110047c0e5c011f031b0047c0cd4011f063d0047c1b34011f02bb01b1401c600ae00718351801c60c4200718311801c60002007181d3801c6118600718308801c6000a007181e5801c6053200718484801c6059e00718168801c601f2007181cd80aa200af0001002bc230c00af0611002bc001400af0397002bc01c400af038b002bc08e400af0269002bc220400af08f3002bc23f400af008f002bc0f6c00af03dd002bc1c4400af0713002bc19f400af02d9002bc0c1c00af02fb002bc015c014700a30058c06c4016300d50058c2274016304990058c13ac016304810058c152c016303770058c1f04016304e90058c09140163056d0058c05b40163038500494028e02b200a380198028e071600a380c98028e01fa00a380628028e018e00a381d08028e014600b18093802c6124e00b1805880d6604360359844e80d6609a20359824080d660dae0359826580d660f820359845180d660bfe0359836980aaa016308b90058c064c016300c70058c028c016303a50058c1af4016303a70058c0f64016302f90058c0824016303d50058c0b040163012f0058c2274016301150058c045c016301130058c02c406b302bd044d40b0609a202c1826580b060bfe02c08093c1274024f04990093c04bc024f01150093c04ac11f50057845c8015e02b2005780198015e03260057807e8015e0796005780c08015e00ae012780978049e024e0359826880d6609ce0359824c80d6608fe0359824080d660dae0359821180d66110e0359838a80d660e42035980d280d660e0a0359837380d6602d2035980b280d660e8a0359837580d660dde0359837980d660e320359837f80d6611620359839e80d660e6e0359844680d660c4a035980e880d660146035983af81afa05f70159017dc00cc05f703a7017dc064c05f700fd017dc184405f703d9017dc0e5c05f70571017dc027c05f700c7017dc085c05f701b1017dc035c05f706c9017dc082405f7089d017dc0f5405f70499017dc13ac05f7054b017dc0c6c05f700b7017dc096c05f703c7017dc181c06c5008f83088023e04d2008f84798023e0472008f81c58023e0326008f807e8023e07b2008f81cb8023e0796008f81d78023e0e12008f83858023e0e1a008f80088023e013e008f804780bee0cba02fb807280bee052602fb817d80d6603c20359819180d660aca035980b2821920647049d0191c23fc087902fb80c980bee01fa02fb804f80bee0cba02fb806b80bee127202fb810b80bee05f202fb807280bee01aa02fb806980bee0ae202fb82ab80bee074e02fb817d80c8e0aca0323843280c8e0a960323842780c8e0c9e0323804d80c8e02de0323805b80c8e0a22032380bd80c8e0f12032383c580c8e00420323828680c8e00a60323841380c8e105e032380218216a05f703d9017dc19c405f7049d017dc23ec05f701b5017dc076c04150293838680a4e03260293807e80a4e013e0293832e80a4e01ae0293849c80a4e042e0293817c80a4e01ca0293806a80a4e0ae20293800880a4e0e160293838480a4e074e0293801580a4e101a0293814980bee0aca02fb82a580bee109e02fb832780bee013602fb805b80bee0a2202fb80bd80bee004202fb831681e2a052700fd0149c1974052702170149c21140527006b04204026e0aca009b82a58025a011f070d0047c027c011f05710047c0044011f070f0047c1c2c011f07090047c1844011f02690047c23cc011f02390047c064c011f03970047c022c011f00830047c037c011f06710047c1274011f04a10047c0c6c011f06cd0047c096c011f03950047c0aec011f06070047c210c011f03630047c076c011f03c70047c231411f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf98466803e60fe600f982ed81dfa016307090058c1c2c0163070d0058c0014016301d50058c064c016303d90058c03f4016303cb0058c230c016300010058c015c016300a10058c028c016302170058c082c016300db0058c0384016300df0058c06d4016301bb0058c0f44016306e10058c06c4016300cf0058c1844016303ed0058c124c0163023d0058c02c401f30835007cc0e6c01f3007d007cc0c8c059900b1824f802c60d3e00b1824e802c60e1a00b181e5802c6072a00b18030802c6121a00b18172802c6087a00b1847d802c602f200b18466802c6034a00b181e18235a0147070b0051c1c24014706110051c0f64014709270051c05dc014703ed0051c124c0147039b0051c01f40147) (ReplayFast.packedGroup 2 0x40b070d0102c1c3c040b091f0102c0f2c040b04af0102c11cc040b09090102c238c040b043f0102c2334040b000b0102c157c012d00f981e5803e6075e00f98455803e607fa00f981f0803e6023a00f9838a803e60dda00f98378803e60dea00f9837d803e60dfe00f98458803e60e7a00f98446803e602f2))))
def a4 : List (Nat × Nat) := [(0,0x38019a0c105f02e015c09e04001c40c004001800bc05a01f), (1,0x39419a0c105682a413a02c), (43,0x38019a0c105f02e015c0a904f02000e206002000c005e01f), (56,0x1c0c3880f207203341780ad054028811808003f81f40e407101800bc058029011007c02400f), (71,0x3f41ca0cd060827412207c), (77,0x9402a006e03001680a404c008), (80,0x1c4072038019a0c1054027412008003f81c40c003001780b003e00f), (81,0x71025c0f007003341820be05c02b815009d04802000fe07a037018008003001780b003e00e), (88,0x7101c80e0066830417c0b8057027812008003e81c40c004001800bc05001f), (124,0x170072038019a0c1057024010007d03901c40dc06603201800b405602700f807603001780b002000e), (147,0x7203801900c505702a012408003f81c40d406002f013c08a03e01800bc05000e), (258,0xe204a01c80e0066830417c0b805702b015009d04802000fa071033018008003e01c00c005e02c014809802200e), (352,0x1f40e006402f81780aa0300120074036)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41833e801060066004180ac8010610fe004180958010600920041803980106008200918048802c6042e00b180d8802c605f200b18104802c6034600b181ea802c60b8e00b08048c04ac012302d50048c064c012306bd0048c031c012303a50048c225c012300a30048c0214012304f7017440216047a0085830880216072e0085818d8021606720085814380216051200858301802160c0a0085812d80216059603608020c03f4008300330020c05640083087f0020c04ac008302d50020c064c008300910020c1af4008300c50020c031c008300850020c225c008300a30020c08f4008300cf0020c039c0083041b0020c134c008304d10020c04540083016f0020c045c0083000f0020c19e4008307a70020c069c0083052f00204039e032600e7807e8039e018e00e781d28039e018a00e781d08039e124e00e781eb8039e07b200e781e58039e02e600e783538039e057a00e780d18039e0cda00e781e38039e02de00e781438039e099600e781608039e0c0200e784518039e07aa00e781558039e058600e782238039e0d7e00e781c88039e072a00e7803e8039e042200748067c0564019f00330067c064c019f03f70067c0fcc019f08850067c05bc0cf100a382578028e095200a3808a8238a012308b90048c064c012303cb0048c085c012301b10048c0be4012306bf0048c068c0123066d0048c07440123017d0048c05bc0123047f0048c1094012304810048c1b5c012304230048c1c84012307150048c1b9c0123088d0048c1d140123073d0048c1bac012308b10048c1bbc012306ff0048c1c640de50073824c801ce113200a28024c0014009300fd0024c0284009307110024c00cc009301590024c19f40093087f0024c04ac009303db0024c0f74009302d50024c1a8c009300570024c0004009301930024c0f64009308c30024c0f2c009307d30024c0244009306c90024c0be4009302070024c0824009303d10024c0f54009301db0024c028c009300b10024c068c009301ab0024c06c4009306bd0024c0314009300c70024c249c009303a10024c0214009300a90024c039c009308510024c01bc009300730024c0e440093039b0024c0124019f02a50067c1334019f09010221402c6075e00b181e3802c60b6e00b180c1802c602d6079e8048c21fc012301930048c0834012302170048c086c012306bd0048c0314012300c70048c20ac0123066d0048c02a4012300a30048c02140123016f0048c0244016303f70058c108c016304e70058c01040163051d04194028e0d3e01268050c015c014300010050c0014014301930050c230c014306110050c0f64014303cb0050c1c240143070d0050c1c3c014300a10051c0efc014700a30058c03e4016302050058c020c016308bd0058c009c016308c10058c0aa4016309270058c08f4016303370058c17f4016300cf0058c03540163035f0058c243c016304fd0058c13ac016306390058c0b4c0163032901904028e077e00a383108028e0c4600a383878028e0e1600a382ff8028e0e1a00a383848028e032600a3807e8028e0c2200a381ec8028e079600a380ea8028e0aea00a380588028e010600a382b28028e117a00a3805180e0e047a0383819b80e0e0bfa0383814380e0e074a0383815b80e0e0cba0383841480e0e121a0383806780e0e042e0383806a80e0e0fea0383837080e0e04160383803080e0e07a20383806d80e0e11820383814980e0e088e0383822780e0e05a60383819480e0e0c720320806dc0ffc01b703e5006dc18e401b70609006dc0e3c01b706d9006dc013401b703f7006dc0edc0d0d00a383848028e0aca00a380418028e07de00a384848028e004e00a3821f8028e014600db80218036e00fa00db80678036e01aa02928058c1c34016305750058c07540163070f0058c1c2c016305ff0058c1c24016300fd0058c1844016303d90058c0fb4016304930058c009c0163023d0058c0cdc016305fd0058c028c016302870058c033c016302170058c03cc016303a50058c0adc016306e10058c082c016306af0058c2434016303d10058c06d4016300e10058c036c016300610058c10f40163049f0058c18e4016306090058c0e3c016306d90058c0134016304990058c0edc0d0d00a18387802860e1a00a183848028600ae00a1800080286000a00a180c980286118600a183088028607b200a181e580286014200b1805880e0e01f20383804180e0e0aca0383845e80e0e124e0383806780e0e01aa0383810280e0e05520383811e80e0e06be0383816680e0e07360383813380e0e0706041d802180a4a0707045101c1c113c0707031b01c1c18dc0cad035f838780d7e06b2035f838480d7e0aca035f838580d7e05f6035f819180d7e0086035f803e80a4a06b304f701acc1eec09e50323822880c8e06ee044e817dc184405f70267047f40aa6053202a9842c80b3a040b070f0102c1c34040b07090102c03e4040b08bd0102c1844040b03ef0102c0ffc040b04010102c0a9c040b06370102c0c6c0cad00f98387803e60e1a00f98308803e6072e00f98249803e6094200f9811e803e6063600f9819c803e60d0600f9832b803e606ca00f98302803e6057202868058c230c016300050058c0004016300570058c02840163070f0058c1c340163070b0058c1c24016301930058c03f4016306110058c0f64016303cb0058c0ebc016303d70058c0754016300a30058c085c016301b10058c0354016306c90058c1b84016302f90058c082c016301570058c0554016301bb0058c037c016300e10058c036c016300b1007cc247c01f300f90102c08140553023d0154c0aa405f700ab017dc03a405f70835017dc0e6c05f7007d017dc0b4405f708f3017dc232405f708f9017dc23fc059902a9806a80aa6019e02a982ba80aa6105202a981ca80aa60a7202a9802980aa600c202a9848680aa6052602a9846480aa6078a02a980bc80aa6119a02a983b180aa60bb602a981d680aa60efa057e8149c002c052700970149c1574009d) (ReplayFast.packedGroup 3 0x73838a801ce082600738249801ce03260073807e801ce07b2007381e5801ce075e00738384801ce0e1600738386801ce0e1e007382ab801ce0106007382b2801ce117a0073817d801ce10b20073821f801ce03aa007382ba801ce008600738416801ce1096007380dd801ce037a00738024801ce11c60073830e801ce0c3e0073838f81cca009305750024c0754009301930024c03f4009303c50024c02ac009301790024c24940093065d0024c20a4009305db0024c085c009307630024c0154009300530024c1df4009306c90024c0eb40afd0041802b801060002004180028010603260041807e801061186004183088010607b2004181e5801060142004181ed8010607ba00418388801060d46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10020c015c008300410039c08e400e702690039c220400e702d10039c0a4400e704af0039c01cc012303db0048c0f74012307110048c1a8c0123067d0048c00cc012301590048c12a40123012f0048c0454012308990048c04ac11c500738467801ce0de20073837a801ce0df60073837f801ce11620073839e801ce0a0a00738256801ce095e) (ReplayFast.packedGroup 0 0x308c30000c1844000300050000c03f40003))))
def a5 : List (Nat × Nat) := [(0,0x1c00cd06082f81700ae04f02000e206002000c005e01f), (36,0x10007f03e81c80e206b02b0130076030017809803e012), (66,0x7e83341820ad05502740f802c), (81,0x1c80e0064031415806a033018008a02c), (109,0x8c03d81ca0e005e02e01640a404c02400f006001c008002c010), (329,0x94046015009801c00c0052026010006402c011), (340,0x7803801820be05e02e015c0ac05402400f8078030010006002c), (381,0x10107f03c81e00e006683041700b704e8264118080), (401,0x80838018209803e01e00c0018), (428,0x79838019a0c105d81f00f0060)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d845c80276092a009d8220802760016009d82ba8027603aa009d82b28027608ea009d823b802760832009d820b802760e42009d8373802760e8a009d8375802760e9e009d837a802760df6009d837f802761162009d839e80276097e009d8260802760e2a009d83828027607b2009d8446802760e6e009d80bc80276010a009d81058027607a2009d806f80276036a009d8460802760986009d825d80276064a009d8046802760526009d846b8027603f608728046c0f5c011b009d0046c07dc011b00970046c157c03e9008581eb80216041e0085810f80216009e008582b0807d200d706110035c099c00d702fb0166400ee007600568020c12940083023d0020c1c3c0083070d0020c1844008303970020c13140083031b0020c0ce4008300850020c1a0c008302b901b2400ee0a9e003b80b4800ee0e12003b82b2800ee0e1a003b82ab800ee01f6003b8387800ee0e16003b81e5800ee07ae003b80ea800ee0aea003b82ec800ee02fa003b8416800ee03ea003b806f800ee043e003b8101800ee03f6003b83ab800ee0eb2003b832d800ee033e003b8049800ee0a26003b81ef800ee0b32003b80ab800ee02aa003b8099800ee0ef20576801cc22e400730709001cc00040073000d001cc125400730565001cc0fc400730475001cc11dc00730419001cc105c00730721001cc1b9c00730745001cc1bac0073074f001cc1bd4007306fb001cc1bfc007308b1001cc1cf4007304bf001cc130400730715001cc230c00730611001cc0014007303cb001cc0e9c0073054b001cc0a6400730909001cc0b3c007302d1001cc11040073039b001cc002c0073003b001cc0104007304c5001cc19ac0073031b001cc05b4007301b5001cc00e400d700930035c22d400d701ad00d2401060e1200418021801060a9600418386801060ae2004181d3801060aca004182ab8010601f6004183858010607b2004180c08010603aa00418020801ae00e6006b8446801ae014e006b805b801ae0122006b805c801ae0176006b8105801ae01be0292801dc1c2400770043001dc062c00770057001dc22d400770041001dc19ac007701b50073400360e1e000d8385800360002000d82608003608ee000d8461800360c22000d80028003607b2000d81e5800360746000d8006800ee094a003b8146800ee0bee003b8096800ee112a003b8167800ee0672003b8138800ee06fe003b8193809e2001b08b90006c0014001b07090006c03ec001b070d0006c0004001b03f10006c11d4001b04770006c1064001b04170006c1c84001b06e70006c1d14001b06eb0006c1d3c001b06f50006c1bec001b06ff0006c22c4001b073d0006c12fc001b04c10006c1c54001b08c30006c1844001b03cb0006c0ebc001b03a70006c2424001b04410006c159c001b00430006c01f4001b000d001dc13140077031b001dc01ac007700cf001dc0f4c007700e7001dc00e4007708b5001dc00ec011b01670046c1b3c011b01cf00d2400e611720039825f800e609820039838a800e608ea0039823b800e608320039820b800e60e4200398373800e60e8a00398375800e60e9e0039837a800e60df60039837f800e611620039839e800e60e1200398220800e60ace00398021800e600fa00398073800e607a600398262800e60e1a003982b8800e6074e003982ab800e601f600398387800e607b2003981e5800e60782003980b0800e60c5600398199800e606ae003981b1800e6079e00398400800e6108e003980e1800e6038a0039810e800e6039e003980e4800e6011a00398105800e6040e003980d0800e603ba00398075800e601da003980ab800e60fc60039803a800e600460039801c803be0f0e00ef80a08012a00770571001dc0e9c007703d9001dc0f2c0077088d001dc22d4007701db001dc029c0077020b001dc22dc0077020f001dc08540077021b001dc02dc007701a3001dc15740077003b00274039e07a600e783868039e0ae200e781d38039e0e1200e7807d8039e0e1e00e781e58039e030a00e780c58039e00ae00e7845a8039e0aa600e784788039e0d9e00e783f28039e038a00e780e78039e039200e780748039e033e00e780598039e006e00748067c1314019f070f0067c1c2c019f04c10067c11dc019f04c30067c19ac019f06370067c1a3c019f03570067c18ac019f03270067c0d0406a500a182b880286074e00a1805b8028601e206ae8035c131400d7070f0035c1c2400d704c10035c11dc00d703d10035c06d400d704c30035c19ac00d706370035c1a3c00d703530035c0d5c00d703270315400361172000d81f8800360882000d803e800360e12000d8021800360ace000d8386800360ae2000d81d1800360aae000d807d8003608ea000d823b800360832000d820b800360e42000d8373800360e8a000d8375800360e9e000d837a800360df6000d837f800361162000d839e80036097e000d8260800360e2a000d83828003607b2000d81e5800360302000d80ea800360082000d802b8003600e6000d8446800360e6e000d8053800360122000d8370800360416000d80ab8003602aa000d81e880036036a000d826180036064e000d8364800360142000d80298003600d6000d80068033e016200cf80b88033e034a00cf84388033e035208d68058c0f14016301750058c1e0c016305db0058c21cc016307650058c0eb40afd000d809980036117e000d8006802c6034e003c8050c0f5c014306af0050c215c014300ef046b4024607ae009181d380246042a0091810f80246016e009182af807d200e703d90039c0f2c00e701bb0039c212c00e7020b0039c16f400e7021b00d24015e030a005780c5822320083070d0020c0754008303d70020c01f4008307090020c010c008305670020c15c4008303a70020c155c008300fb0020c1c3c008305530020c1764008301f50020c07e4008301fd0020c1d5c008300b70020c14f40083053b0020c0294008300e90020c01d40083066f0020c0094008301570020c05540f0d) (ReplayFast.packedGroup 3 0x3b81db800ee009a003b805c800ee03ee003b805b800ee0abe01f4801cc187c0073061d001cc06140073018b001cc1c7c0e65000d845c800360e1a000d8384800360aae000d80028003601f6000d8385800360002000d81f88003608ea000d823b800360832000d820b800360e42000d8373800360e8a000d8375800360e9e000d837a800360df6000d837f800361162000d839e80036097e000d8260800360e2a000d81ec800361186000d81e580036075e000d8006800e6092a0039801c800ee094a003b811e800ee0082003b80ea800ee0aea003b801d8027600d6009d8220802760086009d803e80276019e009d804e8039e02d200e782ec8039e02fa08708067c1594019f00870067c06ec1095))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b8375800ee0e9e003b837a800ee0df6003b837f800ee1162003b839e800ee0a0a003b801c800ee0c3e003b830e800ee0aae003b807d800ee0c22003b81ec800ee07ae003b80c0800ee03aa003b8489800ee00e6003b8261800ee0e66003b8195800ee0c72003b838f800ee0c12003b8053800ee071e003b8048800ee0416003b81e8800ee069e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b8220800ee00fa003b8021800ee0ace003b82b8800ee074e003b825f800ee0982003b838a800ee08ea003b823b800ee0832003b820b800ee0e42003b8373800ee0e8a) (ReplayFast.packedGroup 0 0x3b845c800ee0bf2))))))
def a6 : List (Nat × Nat) := [(6,0xe203901c00cd06082f81700ae04f0240100071030010006001f), (28,0xeac71707281fc0e206f), (29,0x3941c00cd06082e01640ae054827813a09804001fc0fa07103000ec06e03001700b403e011), (32,0x3880e0066830415c09d03e018005c02c), (43,0x1d58e060e403f81c40de064), (53,0x1fc0f2078038019a0c105f02e016e09d04c8230100040), (57,0x8003f81e80e206e036019c07c03801b80c8060016), (66,0xbf826010007d03d01b0078038010006402c008), (70,0x8c82a010007d03d01b007803801800a404c008), (72,0x17f04001f40f406c01e00c005a02a), (80,0x7a03600f807603001680a804801a), (88,0x2d208003e81e80e407103701b00d605a02b013809803c01d80a802400a), (103,0x10007f03d01b80ce03e01b80c8052016)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c10007c0f64001f02390007c1c2c001f08ff0007c1104001f00430007c1c34001f05570007c1294001f05710007c1c3c001f05ff0007c1254001f05650007c03ec001f054b0007c23f4001f038b0007c11d4001f04770007c1064001f04170007c1c84001f06e70007c1d14001f06eb0007c1d3c001f06f50007c1bec001f06ff0007c22c4001f073d0007c12fc001f07150007c1c14001f03970007c0ebc001f000f001dc00ec008304c50020c19ac0083031b0020c0ddc0083016d0020c06d4008306cd0020c096c008308790020c095c008302590020c0e3c008305eb0020c0e84008300870020c1914008306170020c21dc0083024d0020c1754008302ad0020c0d240e6d003b8384800ee0e1a003b82ab800ee0ae2003b82b2800ee01f6003b82a5800ee0302003b80ea800ee00e6003b801d8010602d2004182ec821c20077070d001dc075400770181001dc15c400770709001dc03ec00770705001dc0f2c00770737001dc223400770625001dc029c007700b7001dc028400770091001dc06bc00770761001dc015400770053001dc1b24007707f3001dc0eb40077013d02bf4003e1172000f82ab8003e0ae2000f824a8003e0aca000f82a58003e08ea000f823b8003e0832000f820b8003e0e42000f83738003e0e8a000f83758003e0e9e000f837a8003e0df6000f837f8003e1162000f839e8003e097e000f82608003e0e2a000f83088003e072e000f81d78003e0316000f802b8003e116a000f80b48003e001e003b8262800ee0cd6003b818d800ee06ee003b80da800ee0baa003b812d800ee071e08768007c05a4001f05570007c1594001f00fb0007c0f2c001f03d70007c0754001f05d90007c20b4001f01f50007c037c001f021f0007c080c001f01fb0007c1d5c001f07590007c196c001f019f0007c024c001f05130007c14f4001f03df0007c055c001f01550007c046c001f077902bb4002e1172000b80008002e08ea000b823b8002e0832000b820b8002e0e42000b83738002e0e8a000b83758002e0e9e000b837a8002e0df6000b837f8002e097e000b82608002e0e2a000b84618002e0c22000b80028002e07b2000b81cb8002e0796000b81f88002e0016000f81ed8003e07ba000f83888003e0d46000f833e8003e05aa000f816c8003e0052000f80ac8003e0322000f80988003e0976000f808a8003e0226000f808b8003e0082000f82528003e047a000f804e8003e092a000f80b78003e001e003b8336800ee0436003b80d3800ee007a003b81cd800ee00fa003b8166800ee0882003b847f800ee0bd2003b825b800ee04b6003b807d800ee0636003b801d81312013b0611004ec0f2c013b03a3004ec0a34013b012d004ec17dc013b02d1004ec0f1c013b07df004ec229c013b039b004ec068c013b0385004ec069c00790041845c8010608ee0041823a80106097e00418260801060e2a00418382801060e620041839f801060e5600418380801060dfa0041837b801060ea200418376801060e8e004183748010607e200418098801060322004180ac8010600520041820c80106082e00418390801060dce004183a2801060dd6004183a7801060dea0041837d801060dfe00418458801060e7a004183088010607b2004181e580106074e0041845f801060436004180d380106111e004181cd8010600fa0041816880106059a004182208010605320041802080276096e009d807d80276040e009d801d80276036a066a8020c23fc008307cb0020c08d40c89003b8382800ee0e62003b839f800ee0e52003b8458800ee0e7a003b81ec800ee040e003b8104800ee03a2003b80e9800ee111a003b83a0800ee0372003b830a81cea001b00f703654002e1172000b80008002e07e2000b823a8002e08ee000b820c8002e082e000b83908002e0dce000b83a28002e0dd6000b83a78002e0dea000b837d8002e0dfe000b84588002e0e7a000b82828002e097e000b82608002e0e2a000b84618002e0c22000b80028002e07b2000b81e58002e0e12000b83858002e0e1a000b83878002e01f6000b82ab8002e0bfe000b80068002e0c3a000b830f8002e0072000b801d8002e094a000b80208002e047a000b82fe8002e0006000b80ea8002e0aea000b80358002e092a000b82208002e0aca000b8005802760086009d803e80276019e009d848a802760e66009d8261802760e3e009d831c8027602f2009d830480276010a009d81c7802760416009d80278027601be008c801dc22e400770005001dc0004007704bf001dc130400770715001dc11d400770477001dc106400770417001dc1c84007706e7001dc1d14007706eb001dc1d3c007706f5001dc1bec007706ff001dc22c40077073d001dc14140077000d001dc00e40077061f001dc18740077070f001dc1c2c007705ff001dc1c24007700fb001dc1c34007703f1001dc230c00770611001dc0f64007703cb001dc0e9c00770909001dc110400770567001dc010c0077007d001dc00ec013b0495004ec0a64013b054b004ec002c013b02cf004ec0274017304c5005cc19ac0173031b005cc0cd40173063d005cc05b4017301b5005cc0d8c01730093005cc0f54017302130105402760a96009d82b3802760ae2009d81d3802760aae009d81ec802760302009d80ea8027600e6009d8042802760e66009d8105802760e3e009d806f80276014e009d804d80276017600b6801dc22e400770441001dc01f400770043001dc159c007704bf001dc130400770715001dc11d400770477001dc106400770417001dc1c84007706e7001dc1d14007706eb001dc1d3c007706f5001dc1bec007706ff001dc22c40077073d001dc141400770039001dc155c007700fb001dc1844007703d9001dc0e8c007705f9001dc00ec013b04c5004ec0c6c013b0335004ec18f4013b090f004ec0d8c013b0609004ec19ac013b03d5004ec0e3c013b01b5004ec212c013b020b004ec0e84013b020f004ec013c013b06d9004ec0e14013b04bb004ec0cb404ed) (ReplayFast.packedGroup 4 0x1845c80006000a000181ec800061186000181e5800060c22000180008002e082e000b823a8002e08ee000b82608002e0832000b825f8002e0e42000b838a8002e0dce000b83a28002e0dd6000b83a78002e0dea000b837d8002e0dfe000b84588002e0e7a000b80058003e0716000f811c8003e04d2000f84408003e027e000f81688003e092a000f81488003e094a000f82a58003e001e003b81ed800ee07ba003b8388800ee0e26003b8351800ee0cfa003b816c800ee0322003b8183800ee0f82003b825d800ee048a003b8097800ee02de003b845f800ee070a003b80d6800ee0126003b82b5800ee0aca003b8220800ee00d604b68007c22e4001f04950007c1294001f054b0007c09a4001f02390007c0e2c001f04750007c11dc001f04190007c105c001f07210007c1b9c001f07450007c1bac001f074f0007c1bd4001f06fb0007c1bfc001f08b10007c1cf4001f05050007c12fc001f04c10007c1c54001f06110007c0f64001f03cb0007c0ebc001f07090007c1c2c001f070d0007c1594001f08ff0007c1104001f00430007c003c0077061d001dc187c00770039001dc00ec0083008f0262400ee0aae003b82b8800ee01f6003b81e5800ee0302003b80ea800ee00e6003b8399800ee0e3e003b8053800ee016e003b8050800ee0122003b80d7800ee0ec2003b802a800ee00a6003b8364800ee0fe6003b81d6800ee027a057e8007c22e4001f07090007c0f2c001f06110007c09a4001f))
def a7 : List (Nat × Nat) := [(0,0xe0066830417c0b80570278100071030010006001f), (6,0xbf02000fe07d037017807601f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d800880276094e009d80ea802760326009d820f8027608f6009d826d802760e1e009d81cc8027608be009d804e802ee07ea00bb805c802ee092e00bb8436802ee124e00bb801d802ee042e086e805cc0a3c10f5009d83868027600a2009d80ea802760326009d83848027601ea009d8385802760732009d803c80276004e009d841a8027602ee009d806f80276042e020a8049c224c1171008f8448822e200fb0743045d401860e4208b88002c1c9411710001845c80006000a000180008018608fa0061826e8018608420061826d8018608f60061820f8018609720061838a801860e420061807e801860dce006183a2801860dd600618377801860e960061837d801860dfe00618458801860e7a00618030801f607b6007d81ee801f60e22007d8351801f60cfa007d8019801f602b2007d826b801f6022a007d844c801f6025e007d80958223200c300010030c001400c308c30030c1c2400c3070b0030c1c3400c3070f0030c183400c3007d0030c0184011f04e10047c0c6c011f03350047c18f4011f03630047c0f54011f02b90047c023c012704a70049c08f4012705fd01434023e1172008f830f8023e0c3a008f823d8023e08fa008f82108023e083e008f83908023e0dce008f83a28023e0dd6008f83778023e0e96008f837d8023e0dfe008f84588023e0e7a008f82828023e0972008f80c98023e01fa008f826d8023e09ba008f838a8023e075e008f804f8023e011e009380638024e0192009380198024e004e009380458024e01be0093826c8024e07ea009383998024e060e0093811c8024e0e3e009383e781322011f061f0047c1874011f03d90047c0f2c011f02170047c06c4011f020b0047c06ec011f07330047c09fc011f071f0047c0ec4011f017b00d14018611720061830f801860c3a00618387801860c1a00618386801860e120061823d8018608fa0061821080186083e00618390801860dce006183a2801860dd600618377801860e960061837d801860dfe00618458801860e7a00618282801860972006180c98018601fa0061826d8018609ba0061838a8018607b2006181e5801860022006180ea80186094e0061811e80186066e006182fe80186050a0061814380186074a0061813d8018600c2008f840f8023e092e008f80418023e0c26008f832e8023e042e008f80d88023e0416008f80d28023e0376008f80bc8023e0e3e07328030c075400c305750030c0efc00c304b90030c064c00c300fd0030c11ec00c304db0030c108400c3047d0030c0f6400c303970030c0f2c00c303af0030c0fd400c302950030c009c00c304cf0030c031c00c304d70030c085c00c300cd0030c06c400c300f30030c04cc00c306e10030c082c00c306af0030c068c00c3066d0030c06ec00c300530030c018410b9007d8461801f60e1e007d8306801f60e1a007d8384801f60002007d825c801f6000a007d81cb801f6001e007d8253801f6047a007d803e8023e09c2008f818d8023e0672008f80478024e092e0093845e8024e09be0093831b8024e06c60093815c8024e0576009381438024e0c06025c8047c129c011f04e10047c0ce4011f023d0047c1c3c011f060d0047c1c34011f05f70047c24dc011f02b90143401f61172007d8461801f60002007d8002801f6001e007d8253801f6047a007d8387801f60c1a007d8386801f60e12007d823d801f608fa007d8210801f6083e007d8390801f60dce007d83a2801f60dd6007d8377801f60e96007d837d801f60dfe007d8458801f60e7a007d825c801f60326007d807e801f609b6007d826e801f607b2007d81e5801f607ae007d80ea801f606fa007d8035801f6103e007d824b801f6117a007d8041801f60aca007d8038801f609be007d8062801f60082007d810b801f601aa007d8302801f6073e007d8105801f6012a007d81e8801f6078603528035c0f2c00d703d90035c0f5c00d7037d0035c003c00d704a70035c08f400d7070f0035c183400d7070d0035c1c2c00d707090035c12e400d701930035c137400d7047d0035c0fd400d700270035c010400d706050035c17dc00d704970035c22f400d702950035c020c00d704df0035c22b400d708c10035c18ac00d704d70035c0d040ce50041845c8010609720041807e801060326004183868010603aa0041801d80106001e0041825380106047a00418387801060c1a00418385801060bfe004183848010608f60041823e8010608420041820f801060e4200418373801060e8a00418375801060dde004183a5801060df60041837f8010611620041839e8010609b60041826e801060e2a004181ec80106075e00418020801ae0ab6006b81e7801ae0bb2006b8304801ae0e5e006b82f4801ae0f92006b8222801ae018e006b8021801ae01a6006b810b801ae01ca006b808c801ae0c5a006b8105801ae02ae006b8446801ae01be00488020c15d4008303d70020c23340083091900fa400ee0e16003b8384800ee07b2003b810f800ee03fe003b8105800ee01be00c48007c22e4001f070f0007c1834001f07090007c1c34001f05570007c1c2c001f047b0007c11f4001f04210007c107c001f07210007c1b9c001f07450007c1bac001f06ef0007c1d2c001f06fb0007c1bfc001f08b10007c1cf4001f04b90007c064c001f00fd0007c136c001f04dd0007c1c54001f03d90007c0f2c001f03af0007c0044001f009f0007c15c4001f04e10007c0c6c001f000b0007c18ac001f03c10007c003c007708b5001dc031c007700c9001dc0e2400770033001dc00ac00770027001dc00bc0077080d001dc020c007700d9001dc037c007704d9001dc0fd400770497001dc132400770307001dc08e4007707cd001dc223400770811001dc215400770265001dc24e400770445001dc06bc0077053b001dc0694007705b103aa4003e0e1a000f82b88003e01ae000f849c8003e0e5e000f838f8003e02f6000f81a88003e0a9606848005c0ccc001703570005c0d8c001703650005c18dc06f5) (ReplayFast.packedGroup 3 0x6b8385801ae0e12006b81cc801ae00f2006b8013820fa0083070f0020c1c2c008303990020c0004008302c70020c11ec0083047d0020c10840083041f0020c0184008306e70020c1d14008306eb0020c1bbc0083074b0020c1bec008306ff0020c22c40083073d0020c12e4008302c90020c138c008301930020c136c008304dd0020c1c24008302a10020c1c34008302b10020c0abc008300f50020c0f2c008303d70020c00440083037d0020c129c0083009d0020c01ac0083023d0020c02e4008304970020c22f4008300830020c1594008300710020c137c00830041005dc249c01770605005dc0e7c017700d5005dc0d4c017703c3004a4027609c6009d825c802760e12009d83868027601ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb8322802ee0c0600bb833b802ee044600bb813b802ee05c600bb81e1802ee066200bb81a68206200e307090038c1c3400e300f50038c1c2c00e3009f0038c138c00e301930038c203400e3002f0038c00ac00e300330038c117c00e3041f0038c11ec00e304db0038c0ebc00e303cb0038c205c00e3081b0038c18dc06f5006b81d3801ae0e1a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbb8183802ee09c200bb8210802ee08fa00bb8387802ee0e1600bb81cd802ee00ee00bb83ed802ee0f9a00bb8222802ee045e00bb811b802ee046600bb8323802ee049e) (ReplayFast.packedGroup 0 0x2ee0746))))))
def a8 : List (Nat × Nat) := [(0,0x70033417c0b80570278100071030010006001f), (2,0x57e0490240024010), (5,0x7f03f41e00eb070037019a0c005e02ec10007c), (7,0x7101c80e0066830015c09d04001fc0e206002000c005a01f), (29,0x7102fa0ae04001fc0f406e01f00c005e00e), (32,0x1c4072038019a0b805702000fa071030010006001f), (48,0x15f0124012), (53,0x1c4057027006002f016807c03a011), (56,0xe203f81fa0e0066830017809c04001ec0e206002000c005e02d010007c02000f), (62,0x1730144022), (71,0x17401c00a204e02480c001c), (73,0xafc0e004902400c0010), (78,0xe203f81c00cd06002f015c0aa04e02000fa071030010006001f), (92,0x3341780ad05502a412202c), (93,0x1c407d03c01c80e006783341800b8054829812c09104701f00c0040010807c03a006)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34e804ec1c24013b0563004ec041c013b010f004ec1c3c013b070d004ec03b4013b00c3004ec01ec013b0079004ec0434013b0105004ec15bc013b009d00684034e0e1e00d383868034e01da00d381ea8034e0e1200d382ab8034e01ea00d383858034e0a6e00d3821a8034e01c600d383378034e07a200d381de8034e0592036a8068c01ec01a3002f0068c00ac01a3070f0068c1c3401a300ed0068c03ac01a301d90068c174401a3018f0068c062401a3056f0068c213401a305350068c142c01a306670068c01c400b500bb8387802ee0e1a00bb8076802ee01d600bb8086802ee020e00bb82b7802ee0e1200bb82b1802ee01ea00bb8385802ee073200bb822d802ee095e00bb8238802ee082600bb803d802ee11c600bb804e802ee019600bb806e801d2013b05d9004ec1c3c013b070d004ec03b4013b01d9004ec1744013b010f004ec041c013b0105004ec1c24013b0557004ec00ac013b002f004ec030c013b0079004ec20ec013b06c7004ec15540ea500798384801e60e1a007982ab801e601ea00798023801e601c6007982cf819ba00cb07090032c1c3400cb00f50032c1c3c00cb070b0032c0fbc00cb04030032c0f9c00cb03fd0032c0fac00cb011d0032c0fe400cb08af0032c0b2400cb007b0032c1c5400cb06ed0032c18ac00cb071f0032c1bc400cb03450032c1c0c00cb06f50032c0dac00cb06fb0032c0ef400cb031d0032c0c7c00cb06ff0032c19bc00cb07410032c140c00cb0047039c4004e07ae001383848004e0ac6001383868004e01ea001383858004e0d16001382b78004e01fe001381008004e021a001380858004e020e001383878004e074e0013804f8004e03020013849c8004e1012001383428004e016a001382e88004e03ae001380ec8004e01da001382a28004e0abe001382a88004e03de001380098019600e2006580638019601920065801980196011600648038c0eec00e307090038c1c3400e300f50038c1c2c00e303990038c065400e3018f0038c1e7400e3079b0038c019400e300cb0038c037400e3006f0038c01d400e300410038c01ec00e3058100a6401960f16006583ce80196070e0065801580196005e00658010801960f4e0065803d801960a6e006582c6801960cde004181de81a520027070d0009c027c002703a70009c15bc002707090009c03d4002700270009c006c0027069b0009c004c008300c70020c10240fe1000f81fe8003e07d6000f808e8003e0e2a000f83768003e0de2000f837a8003e0df6000f837f8003e1162000f839e8003e1236000f84468003e011600c88000c1c240003070d0000c03d40003070f0000c1c2c000303990000c0004001f02af0007c0ac4001f02b50007c0b24001f02c70007c12e4001f04e30007c003c008300410032c019400e300110038c138400e303350038c18f400e3031b01b140196094e0065819b801960bfa0065811e80a1a0083000f0020c0efc0083070f0020c1c2c008303990020c0004008302c90020c0b1c008304e30020c12e4008304210020c13740083070d0020c0ad4008307090020c0a84008302b10020c0abc008305ff0020c0f2c0083009d0020c1384008303350020c18f4008306650020c0d8c0083037b0020c21a4008303170020c0c4c008303d30020c0cac008305f90020c185c008303210020c0d3c008306090020c0b5c0083030d0020c0e3c048d000f83878003e0e16000f81cc8003e0002000f81648003e058e000f82718003e0972000f83868003e056a000f81578003e0e12000f80208003e09c2000f80328003e001e0071849b801c6063600718253801c6092e0071845e801c606720071826f801c60c6e03628032c1c3c00cb070b0032c0e6400cb00010032c0b1c00cb00410032c138400cb02c90032c138c00cb04b90032c1c3400cb02b50032c0ac400cb02af0032c0ebc00cb00650038c129c00e303390038c01c400f3023b003cc02e400f30287003cc21a400f3060501b3401c6094e00718386801c608be00718028801c6097200718271801c603260071820f801c608f60071826d801c60e120071807a801c60e1e007181cc801c60796007181fa801c600f200718013801c600ee00718075801c6101600718038802ee070e00bb8143802ee051200bb82fb80a5200ef0709003bc1c3400ef00f5003bc1c2c00ef0399003bc20c400ef0177003bc037c00ef02170105401c6004e0071803c801c60e1a007182b9801c600a2007180c9801c60e120071807a801c60e1e007181cc801c603ba00718075801c6018e00718068801c601a6007183f5801c600ba0071803a801c6008e06c68032c1c3400cb070f0032c1c2c00cb03990032c000400cb02c70032c117c00cb05730032c014400cb00410032c138400cb047b0032c11f400cb04210032c107c00cb00610032c1b9c00cb07450032c1bac00cb06ef0032c1d2c00cb06fb0032c1bfc00cb08b10032c1cf400cb04db0032c137400cb07150032c1c1400cb04b90032c0b2400cb04e30032c064c00cb07090032c0a7c00cb02af0032c155c00cb00f50032c0f2c00cb009f0032c01ac00cb03f50032c033400cb01db0032c077400cb00710032c031c00cb00d10032c085c00cb00d70032c039400cb09390032c1cc400cb072f0032c223400cb071f0032c06ec00cb01e10032c002c00cb02070032c111400cb03bb0032c0c5c00cb03130032c185c00cb07410032c1ca400cb05410032c1b7400cb039b0032c019400ef062d003bc24bc00ef0565003bc137c00ef0497003bc0c3400ef022b0127401c60e1200718385801c60e1a0071807a801c60e1e007181cc801c6000200718163801c6097200718164801c609c6007180c9801c608be00718028801c60ae60071804f801c6019a00718035801c607ea00718020801c609c20071815a801c6053e0071814e801c6055e007181e5801c6071200718019801c6005600718017801c609b200718038801de07360077803b802ee017600d5843181112019b08430066c037c1051) (ReplayFast.packedGroup 4 0x4ec0004013b0709004ec158c013b070d004ec03d4013b070b004ec1a2c013b056f004ec03fc013b0107004ec0ebc013b0013004ec0f24013b0195004ec0624013b05d1004ec0f54013b01d9004ec1c3c013b00ed004ec0194013b018f004ec02ec013b023b004ec043c013b0109004ec0e24013b002b004ec00bc013b00c3004ec027401ab0465006ac115401ab0409006ac102c01ab0457006ac023c01ab046b006ac118401ab0715006ac1bb401ab02c9006ac247401ab0307006ac1bc401ab062b006ac1c7c01ab06f5006ac0d1401ab0703006ac1bec01ab036b006ac1bfc01ab031d006ac0c7c01ab0503006ac1d0401ab0739006ac01e401ab039b006ac1f3401ab0245006ac116401ab0385006ac20e4012d009d8061802760712009d8000802760e12009d82b1802760e1a009d807a802760e16009d8345802760ade009d807f80276020e009d81d7802760026009d81e480276032a009d80c4802760ba2009d81ea8027603b2009d83878027601da009d803280276031e009d805d802760476009d81eb80276021e009d8084802760732009d81e58027600f6009d806980276013a00d581ce803560a8a00d582d580356090a00d5820780356092200d5824180356059200d5848e80356060e00d58315803560f8e00d581a280356051e00d581b98035606d600d5847d803560f6a00d5804a8035606f200d583588035608fe00d581e18035602da00d5831d80356061e))
def a9 : List (Nat × Nat) := [(0,0x7101c00cd05c02b8100071030010006001f), (7,0x9703901c00ae04801c80e206a032018007c03701800bc054010), (9,0x7101c00ae04e02000fc07d038818009804101800bc05a01f), (32,0x5780fc06002f81740ac04e), (50,0xe204781f40ee072038019a09c04801f80e406a030016809c041016007c034010), (56,0xe204b823c0ae03f01c80e206f03501900c005d02d013008203001780a804401f00d004001a004), (59,0x1c407f02b810007f03d01b806002f010007c03400e), (60,0x1c409b04780ae038013008003e01a), (78,0x7101c80e006682e015c09c04001f80fa07b03881bc0c0030017807c02000f), (93,0x388141072038015c0ac04e01f40f606f03501980c004101800bc05801f), (102,0xb704001fc0f406e01f00f007603701800bc05401a), (104,0x71025c11e08e02b813807e03e81ec0e206f03201800ac04c02080c005e02200f807402000f), (105,0x1c409b04781dc0e003f01ec0c0038013008003e013)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf18493803c6018e00f18415803c6018a00f181d2803c601d200f18045803c60d8600f1806a803c600f600f18305803c607ce00f1805c8116201df070d0077c15bc01df07090077c158c01df00f50077c1c2c01df068b0077c03fc01df02010077c02ec01df03d70077c06cc01df01110077c0ebc01df070f0077c0f2c01df00330077c03bc01e304650078c118c01e3040b0078c115c01e3008f0078c11ac01e304610078c116c01e307150078c1bb401e306b70078c247401e306f10078c18ac01e306f50078c0f0401e306fb0078c1bfc01e308b10078c1cf401e3088d0078c02ac01e301790078c21cc01e306af0078c07c401e307f30078c176c01e300550078c0eec01e3015300a6403be005e00ef8015803be006600ef81c4803be0e1a00ef82b7803be0e1200ef82b1803be01ea00ef8385803be0d1600ef807f803be040200ef805d803be022200ef8087803be020e00ef8082803be075e00ef8387803be00f600ef8028803be0d5e00ef81d2803be0a9200ef8055803be017a00ef803c803be01de00f181e0803c60b5a00f18078803de01e600f7821a803de085200f78206803de084e00f78315803de0d6e091c8079c06cc01e701050079c1c2401e7070d0079c155c01e703cb0079c1b0401e708670079c14fc01e7051b0079c1a6401e7005b0079c1d4c01e7014b0079c07b401e7077f03f9403c6075e00f18467803c6096a00f18257803c608e600f18209803c6095600f181f7803c60de200f1838a803c60c5600f18360803c60d6e00f18183803c60dea00f18382803c605da00f18433803c60df600f18398803c605fe00f1829f803c60dfe00f1818e803c6063e00f1834c803c60a0600f183a081ce201df03d70077c0ebc01df07090077c1c3401df05570077c03d401df070f0077c1c2c01df05ff0077c035401df060b0077c039c01df05cd0077c173c01df03cd0077c13e401df04870077c10ac01df03fb0077c13bc01df01f50077c07cc01df00e30077c0b2401df023b0077c1adc01df091d0077c0c1c01df03c70077c0eec01df03910077c18ac01df02f70077c0a1c01df03450077c0bbc01df05fb0077c0ab401df027303224039e00a200e783c58039e01ae00e7829a8039e0a1600e783de8199a01cb03af0072c004c01cb07090072c158c01cb070d0072c03d401cb070b0072c1a2c01cb056f0072c03fc01cb010d0072c1c3c01cb03990072c03ac01cb00c70072c032401cb03890072c00cc01cb00270072c151c01cb008b0072c020c01cb00dd0072c039401cf040b0073c115c01cf03e70073c118401cf045b0073c116401cf023b0073c0c1c01cf028f0073c1f3401cf039b03e340396005e00e5801380396005600e58019803960e1e00e583868039601da00e581eb803960e1200e582b18039601ea00e58385803960d1600e582b78039601fe00e5810080396036600e5808380396020a00e582ab80396079600e5803d803960cde00e580728039e02fa00e782ec8039e034a00e783f98039e03de00e782d98039e02ba00e780208039e0ea600e782c68039e0a7e08ca8072c0ef401cb01d90072c075c01cb05d10072c0f2c01cb07970072c1e7401cb07f30072c056c01cb01eb0072c163401cb06dd0072c14fc0f4d00658384801960002006582b1801960e1a0065807a801960e1600658345801960ade0065807f8019604020065808880196020e00658082801960732006580ca801960312006580c78019600ca00e5804080396004e00e5837180396013a00e5805d8039601b200e582328039608c600e582058039608ae00e58047803960e2a00e5837680396123600e58378803960e7a00e5837a80396116200e5837f81bea01b303bd006cc009c01b30709006cc1c3401b300f5006cc0e6401b30051006cc1fdc01b306af006cc01d401b30549006cc02a401b30537006cc011c01b30045006cc1dcc01b307a7006cc163c02b5009d808680276020e009d8384802760e1a009d807a802760e1e009d8385802760732009d80758027601da009d80658027601ba00748032c1c2400cb00010032c158c00cb070d0032c03d400cb070b0032c1a2c00cb056f0032c03fc00cb02010032c0194013b00bb004ec027401b30465006cc118c01b3040b006cc115c01b3008f006cc1c5401b306ed006cc246c01b306f1006cc1cf401b306f5006cc22c401b306ff037d402760e1e009d81d7802760026009d80c480276031e009d8386802760ade009d8384802760ac6009d807a802760e16009d83458027601fe009d8100802760176009d806a802760c16009d804e80366032a00d981eb80366022200d9808480366020e00d9808280366073200d9803d8036600a200d983718036600ea00d9835780366077a00d9829b80366008e00d980228036601ba00d981d2803660a9200d980548036601ae00d982c7803660b9a00d981e680366085600d981fd8036602b600d980fa80366017200d983b980366033600d9847d803660a9a0094806bc213401af07a7006bc14fc0d3100d582578238a017703d7005dc05f4017705d900fa40276032a009d8384802760ac6009d83868027601ea009d8385802760d16009d82b78027601fe009d8088802760732009d81c4802760182009d8061802760d5e009d80288027600be009d82328027608c6009d82058027608ae009d80478027607ce009d82308027608b6009d838a802760dda009d8183802760476009d8378802760f8e009d837a80276051e009d837d8027608b2009d8416802760dfe009d848d802760e7a08b08032c063c00cb01890032c065400cb03c90032c0ebc00cb00010032c004c00cb07090032c158c00cb070d0032c03d400cb070b0032c1a2c00cb056f0032c03fc00cb010d0032c041c00cb070f0032c0e6400cb05d10032c0f5400cb01d90032c03ac00cb00ed0032c0194013b00bb004ec027401ab00cb006ac020c01ab00dd006ac01d401ab007f006ac01ec01ab0437006ac119401ab040b006ac115c01ab0459006ac0a3c0fb9) (ReplayFast.packedGroup 3 0x23b0068c0a1401a3028f0068c03bc01a100f182058023a01a300c30068c1c3c01a3070d0068c03b401a307090068c158c01a3007b0068c01e401a100ef82fe803be066e00ef81df803be0a8a00ef8236803be0f6a00ef804a803be106e00ef823f803be078600ef831c803be05a603208032c1c2400cb00010032c158c00cb070d0032c03d400cb070b0032c1a2c00cb056f0032c03fc00cb010d0032c041c00cb070f0032c019401df00ef0078c020401e300270078c1b0c01e300e90063403be0e1a00ef8000803be0ade00ef8384803be0ac600ef807a803be0e1600ef8345803be01fe00ef8100803be00ca00ef8072803be017600ef81d7803be002600ef8086803be020e00ef8387803be01de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ed0068c03c401a3007b0068c027401a300270068c030c01a306230068c187c01a3061d0068c188401a305d10068c1c5401a301c70068c141401a3073d0068c22c401a306ff0068c1bec01a306f50068c1bc401a306ed0068c03c401a308cf0068c17f401a303370068c1c3c01a3060b0068c0efc01a307090068c158c01a303af0068c047401a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6230068c043c01a3010d0068c042401a301070068c041401a305d10068c1c5401a301c70068c141401a3073d0068c22c401a306ff0068c1bec01a306f50068c1bc401a3) (ReplayFast.packedGroup 0 0x68c188401a3061f0068c187401a3))))))
def a10 : List (Nat × Nat) := [(50,0x7101c80e006682e015c09c04001f80fa07103000c005e01f), (78,0x1c40a082b80f6030017808003e00e), (93,0x5f010007d03d01c40ca03c), (104,0x388141072838019a0ae04e01f80fa07b03881bc0c004101800bc05801f), (106,0x72038015806a03301900c002c), (107,0x11c04e01f40e406a03301900ac03c01d808804001f00e8048014006), (108,0x71027411e08e02700fc07a03501980c806002f813807802f010007c03a011), (114,0xe2038019a0ae04e02000fc07d03d81c40dc06002080c005e01f), (115,0x47013807d03901a80cc06402b013007803b016008804001f00e8040014006), (119,0x9403941c00cd05682a00e206001c00c004c023), (120,0xba00e005102700c001c), (121,0xe2050413808003e81c80e206e030015809c04c01e00e006002c011008003a01a0090040014006)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b0089c0144022706af0089c0e94022705490089c027c022700a90089c0304022700bf0089c1b8c022700750089c01e4022703bd0089c14dc022703910089c010c022700450089c03840227011b0089c03ec022701130093c03f4024f038b0093c1fdc024f060b0093c09b4024f07730093c0104024f00590093c1b74024f03870093c0e3c024f01270097c0ce4025f02870097c0a24025f05f7014a4049e0716012782288049e04aa012781298049e070a012781188049e007a01278099813aa0237070f008dc1c2c023703cd008dc13e402370487008dc12b4023704f5008dc13bc023702c9008dc0d540237091d008dc0dac0237034503154044e077a011383848044e0ac6011383868044e01ea011383858044e0d16011382b78044e01fe011380838044e021e011380288044e00f60113803c8044e039a011380848044e020a011383878044e01f60113807e8044e0c16011380898046e0172011b808a8046e0942011b808b8046e0946011b81aa8046e06ea0818808bc1b3c093d0115841c8045602d200948089c1c3c0227070b0089c100c022703fd0089c0fac022703f90089c1004022702c90089c2474022703550089c0dac022703450315403f6096a00fd8259803f60ff200fd81aa803f606ea0818807dc1e7401f707a7007dc010401f7053f036e403e60e1200f982b1803e60e1a00f9807a803e60e1600f98345803e60ade00f9807f803e6039a00f98085803e601f600f9803d803e601f2009c807dc0f5401f705d1007dc065401f703c9007dc1c3c01f7070d007dc1c2c01f70465007dc102c01f70457007dc11ac01f700f1007dc118401f70469007dc1c5401f702c9007dc1bb401f7060f007dc1bc401f70825007dc1bd401f70375007dc1bec01f70467007dc1bfc01f708b1007dc1cf401f7091b007dc24e401f706cf007dc116c01f703d1007dc0d0c01f7036b007dc0c5c0d6100f98061803e6005e00f98013803e6005600f981c4803e60e1e00f98386803e601da00f980c7803e6031200f980ca803e6079200f98384803e60ac600f9807a803e60e1600f98345803e60ade00f9807f803e6021e00f98084803e6020e00f981d7803e60aae00f981cc803e600f600f9803c803e601a600f98072803e601e600f982d5803e607d200f98242803e6081e00f98248803e608e200f98246803e6090600f9811d803e6059200f98305803e6060e00f98412803e60f8e00f981ba803e6051e00f9841b823ea01e703d50079c174401e701050079c217c01e700f3007cc078c01f300d1007cc1b1c01f30777007cc177401f3055503a9403ce0b4600f38348803ce00b200f3829f8219a01cf070f0073c1c3401cf00ed0073c0f5401cf07090073c03d401cf070b0073c12d401cf04af0073c12cc01cf02c90073c183c01cf08e10073c0dd401cf07f90073c0f4401cf00e10073c0dac01cf03bd0337403960e1200e582b1803960e1a00e5807a803960e1600e58345803960ade00e5807f80396020e00e5808780396079200e580618039600f600e58069803960e1e00e580768039600f200e5801780396005600e58075803960ba200e580c480396032a00e580e680396021a00e5808580396020a00e582ab80396074e00e5849c803960ffa00e583f3803960a8a00e5824280396081e00e5824880396091a00e58241803960d0a00e58164803960c1e00e5841280396033600e581ba80396091200e580328039601a200e582d2803960d2200e58344803960ac200e580708070201a303d50068c174401a3078500f1401960a82006582eb81d4a002707090009c0004002705630009c1c34002700f50009c1c2c0027068b0009c15bc002700ff0009c0864002702010009c06cc0027010d0009c0414002703af0009c155c0027070f0009c0f2c002700130032c0f6400cb01930032c004400cb01d50032c1b8400cb06c90032c0be400cb020b0032c02ec00cb01570032c055400cb00df0032c06ec00cb065d0032c031400cb067b0032c0e9400cb05490032c02ac00cb00270032c00bc00cb00f30032c019c00cb00e70032c1e5c00cb00d50032c102400cb03e70032c1fcc00cb060b0032c1e9c00cb07a90032c08ec00cb03c70032c176c00cb05430032c0a1c00cb039f03a94004e0e12001380008004e0ac6001383868004e01ea001383858004e0d16001382b78004e01fe001380868004e020e001381d78004e0e1e001380098019600ca00d180688039601ca00f98079803e6124e00f98063803e6074a00f98074803e60d8600f98040803e600f600f981f3803e608b600f9822c803e60c1600b88079c1c2401e705630079c1c3401e700f50079c1c2c01e7068b0079c15bc01e700ff0079c043401e7070f0079c009c01e700f3007cc0f9c01f3045b007cc08ec01f3060b007cc0cdc01f305fd007cc0a1401f30287007cc0a3c01f303a5007cc116401f300830064403ce005e00f38013803ce005600f38019803ce0e1200f382b1803ce0e1a00f3807a803ce0e1600f38345803ce0ade00f3807f803ce022200f38087803ce020e00f38082803ce075e00f38387803ce00f600f38028803ce0d5e00f381d2803ce0a9200f3805e803ce00f200f38079803e60c1600f9819b803e60bfa00f98143803e6070e00f9811d803e600b200f9802e803e607c200f981fd803e6029206c68079c12b401e70413007940346077e00d1808880346021e00d1808380346020a00d18386803460ade00d18384803460ac600d1807a803460e1e00d1838580346073200d180ca80346031200d180c78034601a200f9807b803e600f600f98028803e60d5e00f981d2803e60a9200f98054803e6018200f9805f803e60dc600f9803a803e600f200f9806c803e60a6e00f98022803e601ae00f981fd803e6095a00f9811d803e60c1600f9819b803e60bfa0286807bc188401ef061f007bc187401ef0623007bc118c01ef00f1007bc1c5401ef06ed007bc071c01ef06f1007bc141401ef06f5007bc1cf401ef06fb007bc22c40dfd) (ReplayFast.packedGroup 3 0xf9807a803e60e1600f98345803e60ade00f9807f803e6039a00f98085803e60e1e00f9807c8044e08ca011382318044e08160113822b8044e08d6011380788044e08c2011382348044e0e2a011381648044e06aa011383768044e0c1e011384128044e0de2011381ba8044e0dea011382338044e0df60113837f8044e11620113839e8044e12360113849c8044e0d9e0113822d8044e07a2011381a18044e06d60113818b81ac201f30001007cc004c01f300f90089c063c022701890089c0654022703c90089c1c24022705630089c1c34022700f50089c1c2c0227068b0089c15bc022700ff0089c0734022701110089c043c022701070089c0404022701050089c1c3c022703990089c0f2c0227))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1110072c043c01cb01090072c041c01cb03af0072c155c01cb03990072c0e2401cb002b0072c009c01cb002f0072c030401cb00c30072c1abc01cb00790072c034c01cb00e50077c03cc01df03e90077c11c401df04830077c03bc0227023b0089c0c1c0227028f03e3403e6032a00f981e4803e6002600f98384803e6000200f982b1803e60e1a) (ReplayFast.packedGroup 1 0x72c1c3401cb00f70072c014401cb007b0072c063c01cb01890072c065401cb03c90072c1c2401cb05630072c03d401cb070b0072c1a2c01cb056f0072c03fc01cb))))
def a11 : List (Nat × Nat) := [(9,0x1c407003341700ae04e02000fa07103000c005e01f), (50,0xa081e40aa03c01c00c804801d), (104,0x3f01f00f606a02d01580a8012), (114,0xe203941c00cd04e02000fc07c03881bc0c004101800bc03e00f), (115,0xe205e023c0ee072038019a0ac04001f80f807b03881940c004e01c00b004001f), (123,0x728380138071037818005e01c), (124,0x7101c80e006682e015c09c04001f80e206f03000c005e01f), (125,0x8e02700fc07203501980c806002f815809c03c01d808804001f00e8048014006), (126,0x2f00e006682ec15808003f01f00ec071032818007002c), (138,0x4a015007203881a80cc06501c00c00520260110048014006), (139,0x5e01f00e005402000ec0710328180070028)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf00a9c19bc02a707f900a9c055c02a7063700a9c1b1c02a7036300a9c199c02a703c700a9c219c02a701a500a9c155402a705b103a94053e0e12014f82b18053e0e1a014f807a8053e0e16014f83458053e0ade014f807f8053e020e014f803d8053e0326014f80868053e00a2014f83618053e005e014f80138053e0056014f81cc8053e10a6014f80728053e0432014f817c8053e0216014f81d38053e013e014f849c8053e0ffa014f80668053e0192014f84068053e03b6014f80ee8053e0116014f84088053e0f36014f829a8053e0b0e014f836a801760776014e8022c004c008b07090022c0004008b05630022c1c34008b00f50022c1c2c008b068b0022c15bc008b00ff0022c06cc008b010d0022c042c008b01070022c0ebc008b070f0022c011400bb00e5002ec017402a7046500a9c102c02a7045700a9c11ac02a7046900a9c183c02a7012700a9c116c02a7033900a9c04f402a7003300a9c009c02a7046100a9c0f9c02a7012f00a9c08ec02a705fd00a9c0a1c02a7028500a9c0e9402a7028f00a9c032402a70083022c404f608b6013d8384804f60e1a013d807a804f60e1e013d8385804f6124e013d8063804f608b2013d81d2804f601d2013d805c804f60d86013d804080f9a025f070f0097c183c025f03550097c1c2c025f02c90097c0d0c025f06b70097c0c5c025f03130097c1ac4025f06170097c0d1c06d50127822b8049e01e2012783768049e0de20127837a8049e0df60127837f8049e11620127839e8049e0a0a012782328049e08c60127838a8049e0812012783848049e0e1a0127807a8049e01ca012783858049e07960127804f8049e1272012780638049e0192012780198049e004e012780458049e0106012781f38049e08b20127849d8049e0c3a0127830f8049e0e660127838f8049e02f6012783428049e0fe6012782a88232a01cb05470072c15240cb9005d81d7801760002005d800980176008a005d8072801760e12005d82b1801760e1a005d807a801760e16005d8345801760ade005d807f80176020e005d802880176021a005d803d801760d86005d801780176004e005d8015801760222005d8082801760e1e005d82ff8017601f2005d81dd80176027a005d8093801760282005d830580176066e005d82fe8017600ba012f8143804be074a012f8357804be0ba2012e802ec17f400bb0387002ec08ec00bb005d00a9c100402a7038f00a9c18f40c110141825a805060966014181aa805060c1e0141819a805060c7a0362809ec0eec027b0709009ec158c027b070d009ec03d4027b070b009ec1a2c027b056f009ec03fc027b0107009ec0144027b010d009ec01ec027b06c3009ec009c027b0033009ec06cc027b0111009ec0f2c027b00ab009ec1abc027b00c9009ec168c027b05c7009ec0374027b07f3009ec19bc027b0153009ec0574027b014f009ec16040081012781dd8049e075e012780728049e0e12012782b18049e0e1a0127807a8049e0e16012783458049e0ade0127807f8049e020e012780288049e021a0127803d8049e0d86012780178049e004e012780158049e0066012780e68049e0366012780888049e0212012783878049e0236012783058049e01ee01278093804f601de013d8097804f6074a013d805e804f60262013d819c804f60226013d811d804f60172013d8143804f60c0a013d81b1804f606aa013d821a804f6022a04a28098c1004026304310098c02e4026301150250404be0776012f8384804be0e1a012f807a804be0e16012f8361804be0066012f8357804be0192012f81ea804be0b46012f806e804be03c6012f8337804be03ca012f80f3804be029e012f82c080102024f070f0093c182c024f070b0093c0f34024f04f90093c121c024f042b0093c13d4024f04ef0093c0b24068500f78384803de078200f78045803de01ee012781d2819720237070f008dc1c2c023703cb008dc233c023704b5008dc1054023704af008dc11cc023704ad008dc12ac023704b3008dc1bc4023702c9008dc0d5402370715008dc1adc0237060f008dc1bd402370825008dc1bec02370375008dc1bfc023704b1008dc22c40237073d008dc23c4023701a5008dc0f1c02370363008dc0f3c0237063f008dc0704023706b1008dc0f4406d500f9836e803e60a6a00f8807bc1c3c01ef060b007bc03dc023700fb008dc0ce4023706d1008dc044c0237023b008dc0a1c023707af008dc18140237062b008dc0d5c06c5011383878044e0c160113819c8044e0da2011383858044e0806011381f58044e07c6011381fc8044e05920342807dc13fc01f704f70475403de0c1600f78079803de067200f7807b803ee047600fb8143803ee0f5e00fb8302803ee06c600fb8368803ee06ae062a807cc014401f30059007cc1b7401f3053f0433403de080600f781fe803de07d600f781fc803de123a062a8079c13fc01e7048f0079c13dc01e704f10079c24740c5500ef81e5803be0f2e00ef83cf803be0fe600ef81e38060a01cb07090072c158c01cb070d0072c03d401cb070b0072c1a2c01cb056f0072c03fc01cb01070072c014401cb010d0072c01ec01cb06c30072c009c01cb00330072c06cc01cb01110072c042c01cb03cb0072c0e9c01cb009f0072c24e401cb07fd0072c1abc01cb00c90072c151c01cb008b0072c037401cb066f0072c0ef401cb05a50072c036401cb017b0072c1fcc01cb015d0072c232c01cb058d00ad4036607aa00d982e8803660f4a01e28022c004c008b07090022c0004008b05630022c1c34008b00f50022c1c2c008b068b0022c15bc008b00ff0022c0444008b01070022c0414008b070f0022c0e64008b01950022c0624008b018f0022c03e4008b03bf0022c03dc008b007b0022c0144008b00e50022c0274008b06e30022c01d4008b06af0022c0364008b05370022c011c008b00450077c0e9401df05490077c027c01df00a90077c03ec01df03fb0077c12b401df023b0077c182c01df03370077c17f4050d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15380868054e00a2015383618054e005e015380138054e0056015380728054e04320153817c8054e07b2015380d98054e021e015380828054e0aae015383878054e0796015380a98056601d60159805e805660c920159803c8056602aa01598363805660cce01598433805660aaa015983a9805660b6a015982d88069202a7070f00a9c12cc02a7060f00a9c104c02a7070900a9c158c02a7070d00a9c03d402a7070b00a9c1a2c02a7056f00a9c03fc02a7010700a9c01ec02a7019300a9c043402a7005100a9c1b0c02a7002f00a9c009c02a7002b00a9c039402a7021900a9c0be402a701cd00a9c06cc02a7010500a9c155c02a703cb00a9c033402a700c900a9c203402a703d500a9c077402a7) (ReplayFast.packedGroup 2 0x2d7040100b5c13c402d704a100b5c08ec02d7030700b5c0a3c0f8d006d81ec801b60e12006d8386801b601ea006d80dd801b60c5a006d80368081a02b300ab00acc076c0199015382098054e0e12015382b18054e0e1a0153807a8054e0e16015383458054e0ade0153807f8054e020e0153803d8054e0326))))
def a12 : List (Nat × Nat) := [(34,0x1c407003341700ae04e02000fc07103000c005e01f), (46,0x5700f806002e81680a804c), (54,0x7102fc13604001fc0dc06701c00bc03e00f), (108,0x3f01f00f606a03301900b4022), (114,0x25c06e01f00c005e023), (119,0xb802000f807203881b80d4066032018009c04c01800b0044010), (121,0x7e03b81cc0e407003341760ad03f01f00c004e), (123,0x38812e07203801b80cd05681f80f806e033818009c03e01800bc058010), (124,0x23809c02e013007803b016008804001f00e8040014006), (125,0x7e03bc1c80e003f01f00c004e), (137,0x1c407e83901c00dc06682b412007e03e018009c010), (141,0x7102f017007203801b80cd05602000fc07c03881b80d406002700e006002c), (147,0x7102e012e09603801700ae04e02000e206e030013007803001780b403e01c), (151,0xe203fc1fa0f2072033c19a0ad05102480fc07c), (152,0x2500fc07003341780ad05501f00e407103501980ca06001c00c00580260110040014006), (158,0x1c409704781c00cd05e02b813806e030010406002f016007c03800e), (160,0x1ca0e006e03341760ac03f01f00c002c), (167,0x71015c09c04001fc0f8071030013008203001780b403e01d), (169,0x3880e006e02b815808003f81f00e2065030013008203001780b003e01d), (172,0x5b82000fe06e03580f807803b01b80c005e01a), (181,0x1f80e0066830015a09e04e02380f806002700a0040010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1758100805d607ae017582ec805d603de017581dd805d60e1e01758386805d601da017580ec805d6077e01758306805d6072e01758087805d6020e017581d7805d60e12017582ab805d601ea017581cc805d601a60175803c805d602e6017581d9805d60b2e017583a9805d60aaa017583b9805d600820175836d805d602ea018b834e8062e030a018b82298060e089a018280c2c0e5c030b05e900c2c099404b5018383878060e0e16018381648060e08920183821d823ba02eb070f00bac1c2c02eb040300bac0ff402eb03eb00bac0f8c02eb03f900bac0b2411dd017381dd805ce0ef6014c80b8c004c02e3070900b8c000402e3056300b8c1c3402e3056f00b8c03d402e3070b00b8c1a2c02e300ff00b8c041c02e3010f00b8c080402e303af00b8c011402e3012700b8c08f402e300c300b8c030402e3002f00b8c009c02e3002b00b8c0e2402e3018f00b8c062402e3019500b8c0f2402e3070f00b8c183402e3011100b8c043402e3010900b8c155c02e305ff00b8c054402e3039b00b8c01fc02e3005f00b8c018c02e308f300b8c23f402e306af00b8c038c02e303d500b8c0f4402e3016900b8c05ac02e3017500b8c0eec02e3017300b8405d60e1e01758385805d6086a01758214805d6084e01758164805d60d62036a80b9c08f402e703d700b9c0f1c02e7033700b9c0bc402e701ef00b9c232402e7024100b9c0f3c02e705e900b9c0a0c0c11017180c7805c60312017180ca805c6029e017180a9805c610720171804b805c60f6a017181c2805c6048a01718183805c6061204e480b5c08f402d7070f00b5c183402d7039700b5c1c3402d7025f00b5c096c02d702b700b5c180c02d705e900b5c0a1c02d703370464405a60e1e01698385805a60806016981fe805a607f201698164805a60d62036a80a8c062402a3018f00a8c1e6c02a3070900a8c158c02a3070d00a8c15bc02a300f500a8c1c2c02a3068b00a8c03fc02a3010700a8c043c02a3020100a8c0ebc02a3004500a8c049c02a3023d00a8c030c02a300c100a8c00bc02a3002700a8c00ac02a303d700a8c1c3c02a3060d00a8c0e5c02a3010d00a8c042402a3010300a8c155c02a3039900a8c054402d3039500b4c14e402d300ed00b4c015402d3006900b4c1e9c02d3016900b5c0eec02d7014d00b5c097c02d7025d00b5c176c02d7054300b5c164c02d705e900b5c07d402d7075300b5c013402d7026b00b5c0f1c02d7054d00b5c054c0879016981eb805a603e6016980f8805a60abe016981e3805a60336016980a7805a60746009480a8c062402a3018f00a8c1e7402a3070900a8c158c02a3070d00a8c15bc02a300f500a8c1c2c02a3068b00a8c03fc02a3010700a8c043c02a3020100a8c0ebc02a3004500a8c049c02a3023d00a8c030c02a300c100a8c00bc02a3002700a8c00ac02a303d700a8c065402a303c900a8c1c3c02a3060d00a8c0e5c02a3011100a8c043402a3055700a8c0e6402a306af00a8c01e402a301d900a8c034c02a307a900a8c1e9c02a305db00a8c150c02a3075300a8c153402a3014f00a8c0f1c02a3033700a8c07bc02a3000f00a8c0eec02a3004100a8c1b6c02a308c900a8c17a402a30265012d4053e11ce014f809e8053e0c42014f838a8053e00e2014f82828053e0e7a014f84588053e0dfe014f837d8053e0dea014f83788053e0dda014f808e8053e02a6014f834f8053e0e9a014f80308053e0e8a06e6809ec063c027b0189009ec003c027b0153009ec1274027b069f047d4049e0186012780138049e07ae012780c78049e0312012780ca8049e0e1e012783068049e072e012781d78049e0e1a012783858049e119e0127825a8049e082a012782578049e08e6012782568049e0826012782558049e07de012783788049e05920127838a8049e04720127837a8049e0df60127837f8049e11620127839e8049e0a0a012780388049e111a012780be8049e0bb20127805d8049e11de012780f78049e03b2012780768049e07660127818c8049e11fa012780a68049e07360127803c81dea00e3061d0038c187c038d004581eb80116031200458384801160ac6004583868011601ea00458385801160d16004582b78011601fe0045810080116021a0045808580116020e0045838780116074e0045804f8011603020045849c8011610120045834280116016a004582e88011603b200458076801160a8a004582af801160aa2004580f78011600e20045804080116004e009c8009c1c24002700010009c158c0027070d0009c03d40027070b0009c1a2c0027056f0009c03fc002702190009c06cc0027010f0009c04340027010b0009c0424002701070009c0ebc0027070f0009c004c008b00450093c064c024f02f90093c0394024f014f0093c11a4024f0127009ec183c027b045b009ec04f402a3033900a8c00cc02a3002b00a8c009c02a3002f00a8c01b402a303e700a8c08ec02a3015300a8c116402a3008300a8c197402a300ab00a8c054401dd015382fb8054e051e028480a8c102402a3045900a8c020c02a3083900a8c05a40129014f83848053e0e1a014f807a8053e0ac6014f83858053e0d16014f82b78053e01fe014f80868053e0326014f80728053e0432014f817c8053e07b2014f80d98053e021e014f80838053e020a014f81d78053e0aae014f83878053e0732014f81e58053e00f6014f80288053e10a6014f83618053e0712014f80158053e004e014f80178053e029e0151807c805460776015180ac8054600da015180778054602a6015183058054602d60151807580546017a015183248054600f2015180aa8054602da015180b7805460a6a015182c3805460a16015183338054600ba015180a881ef202df010500b7c1b1c02df066700b7c1d4c02df05550433405b60796016d82da805b60b6201a480b5c0f6402d7056300b5c1a2c02d7056f00b5c03fc02d7010d00b5c033402d700c900b5c0f5402d7008300b5c05ac02db033900b6c0d8c02db036500b6c18dc06f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6ff00b8c1cf41161012783848049e0002012782b18049e0e1a0127807a8049e0e16012783458049e0ade0127807f8049e0222012780878049e0aae012780608049e018601278093805c60b9e017182e8805c601c60171803481aba024f00130093c1c24024f00010093c158c024f070d0093c15bc024f00f50093c1c2c024f068b0093c03fc024f01070093c043c024f02010093c0ebc024f00450093c049c02e3023d00b8c030c02e3002f00b8c009c02e3002b00b8c0f5c02e3019500b8c0f2402e3070f00b8c183402e3039700b8c05c402eb03bf00bac05f402eb05d900bac02ec02eb01ef00bac0eec02eb017500c5c0e6c0317007f00c5c23cc031708fd00c5c096c031705e900c5c060c08a5) (ReplayFast.packedGroup 2 0x5fc05c4017f018f005fc0624017f00bf009ec032c027b0083009e402fe074a00bf805f805d6050e017582fb805d6012a0175834f805d6093a08fa80b8c063c02e3018900b8c233c02e304af00b8c035402e306f100b8c1c5402e306f500b8c01c402e306fb00b8c141402e3))))
def a13 : List (Nat × Nat) := [(9,0xe2038019a0b8057027010007103000c005e01f), (34,0x3880ae04001f80fa071037818009804101800bc05a01f), (56,0xeac71707281c40de02f), (95,0x4b82500ec07203801780ae04601c80e206f03401900c003e01c00dc06002f016009002000e), (147,0xe2038019a0b805702000fc07d03881bc0c0030017808803e00f), (167,0x25c0ec07002f015c0ad04601c80e206f032018007c03701800bc05802a0140088024010), (168,0xe2038019a0ae04e82000fc07d03901c40de064030010406002f011008003e00f), (169,0x3b01780ad054824411802c), (180,0xe203e81ec0ee070035012409003f018009c010), (181,0x1c4070037019a0ad05002740d40660320180058018), (182,0x5c010007503881b80ca030), (183,0x5040e807203281680ac04c01e00e006402c011008003a01a0090040014006), (184,0xe005601c80e206f032018005e02c), (185,0x7203001740b405602a0130038012), (193,0x38817c07f83901c00d4066827413009204001f80fa074036018009c018), (194,0x1b80bc04e826412208c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1890093c048c024f03390093c0d8c024f014f0093c18f4024f06370093c0e8c024f083d0093c06141191012382008048e030a04508073c065401cf03c90073c05c401cf03bf0073402660e12009982b1802660e1a009982b78026601ea00998385802660d160099807f80266021e009980888026601820099806180266023e0099801780266004e0099801580266031e009980c480266032a009981e4802660e1e00998306802660216009982ab802660796009981d38026612720099804c8048e0f46012381cd8048e00fe0123802f8048e00c6012384798048e0d5e012380718048e07aa0123806c8048e07a2012382c88048e0b12012380df8048e0fe20123842a8048e07a60123832f8048e0d0a012381c38048e0a32012381e38048e11fa012383a98048e02d2012381e78048e02460127818d8049e09fe012781bc8049e059203728091c06140247036302284047e0e12011f83868047e0aae011f807a8047e0b9e011f82e88047e01c6011f803481aba013303a7004cc030c013300c1004cc00bc01330027004cc00ac01330389004cc063c01330189004cc065401330709004cc158c0133070d004cc03d40133070b004cc1a2c0133056f004cc03fc01330111004cc042c01330109004cc040c01330557004cc1c3c0133011f004cc1abc01330395004cc14e401330069004cc1fc401330855004cc197c01330685004cc0e1c01330511004cc1464013303c7004cc066c013300990091c1d4c024703cf0091c048c024f031b0093c10cc024f048f0093c13c4024f04010093c1284024f03070093c1f34024f02650093c013c08a1012383068048e072e0123812e8048e0bd2012380278048e08a2012382298048e06aa0362808fc1c34023f0709008fc158c023f00f5008fc1c2c023f068b008fc15bc023f00ff008fc042c023f0939008fc0624023f018f008fc1e64023f0793008fc0e9c023f00c3008fc0304023f002f008fc00ac023f0195008fc0f24023f01cd008fc048c023f010f008fc041c023f0557008fc1c3c023f0399008fc03b4023f00d9008fc034c023f0079008fc160c023f05a5008fc1fc4023f0855008fc1a24023f06db008fc197c023f0685008fc0384023f0511008fc1474023f0519008fc066c023f019d008fc1d4c023f03cf008fc1eac023f0653008fc0edc023f0143008fc0eac023f011f0093c0ea40af1001f80ca8007e0792001f83878007e0026001f83068007e072e001f83848007e0002001f82b18007e0e1a001f807a8007e0e16001f83458007e0ade001f807f8007e0402001f80888007e021e001f80868007e0212001f80838007e0206001f81d78007e0aae001f81eb8007e008a001f800f8049e0a8e012782878049e0a92012782d78049e0922012782388049e0906012780658049e047a012780138049e07d201278093804f6027a015f81dd8057e030a015f821c8057e00fe015f80218057e01c6015f81e88057e029a015f83578057e03ea015f802a8057e0ac2015f82ed8057e009a015f82ce805ca029b070f00a6c1c2c029b02c900a6c1c24029b070d00a6c03d4029b039900a6c0f54029b00ed00a6c0dac029b03bd036d404f60e1e013d8385804f60922013d8164804f6081e013d8242804f607ae013d8306804f60e12013d8386804f601ea013d81cc804f603e2013d80f7804f607aa013d8076804f60ba6013d8244804f6067e013d81b5804f6077a013d8358804f60632013d847e804f6030a013d81cd804f60db604388093c11c4024f05470093c1514024f03c70093c066c024f01530093c025408d9001f81d78007e0002001f80228007e07ae001f80c78007e0312001f80ca8007e0026001f81cb8007e0e12001f82b18007e0e1a001f807a8007e0e16001f83458007e0ade001f807f8007e0402001f81cc8007e024e001f809e8007e003e014d82c2805360b16014d82c7805360b9a014d82e880536095a014d80f9805360776014d80a68057e02be01758020805d60dc6017581cd805d600fe016a809ec0f5c027b070f009ec1834027b0397009ec1c24027b0563009ec1c34027b00f5009ec1c2c027b068b009ec15bc027b00ff009ec0804027b03bf009ec05f4027b05d9009ec02ec027b01ef009ec0274027b03bb009ec0e6c027b007f009ec0204027b08f3009ec02fc027b023d009ec096c027b08fd009ec17a4027b01830229402fe07de00bf821f802fe04720184800fc0ebc003f0045000fc0f5c003f018f000fc0624003f0397000fc1c24003f0563000fc1c34003f00f5000fc1c2c003f068b000fc15bc003f00ff000fc0804003f0111000fc0404003f0399000fc1e6c003f078b000fc05c4003f023d000fc02fc003f0081000fc0274003f06e3000fc007c027b019d009ec07d4027b01f1009ec176c027b03bb009ec16840299001f81c58007e0e12001f83868007e01ea001f801e8007e007e001f82888007e003e013d8029804f60a5e06ae805fc0ebc017f0045005fc05c4017f023d005fc0624017f018f005fc1e74017f0195005fc0f24017f070f005fc1834017f0397005fc1c24017f0563005fc1c34017f00f5005fc1c2c017f068b005fc15bc017f00ff005fc0804017f0111005fc0434017f0109005fc041c017f0399005fc04f4017f039b005fc01fc017f08f3005fc23f4017f016b005fc0eec017f0315005fc02fc02eb03d500bac076402eb00eb00bac03b402eb00cb00bac037402eb006f00bac0ef402eb015b00bac0ed402eb061700bac18c402eb04fb00bac0b2406d5013d80c4804f6031e013d83ce804f60f36013d8022804f6032a013d8384804f60ac6013d8386804f601ea013d8385804f60d16013d82b7804f601fe013d8100804f60222013d8086804f60212013d81cc804f6013a013d8371804f6017e013d81dd804f60b42013d8020804f60b02014c805fc05c4017f03d7005fc07cc017f01f1005fc157c017f03c7005fc066c017f00bf009ec17f4027b0287009ec0e94027b00cb009ec1abc027b0083009ec14e4029d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14f831b8053e0d3a014f81bd8053e022a014f80978126a027b023d009ec1c3c027b060d009ec1c2c027b04ff009ec048c027b00f3009ec0d140299012783848049e0ac6012783868049e01ea012783858049e0d16012782b78049e01fe012780838049e039a012780878049e0222012780608049e01860127808f8049e0132012780738049e0792012780698049e0e1e012780768049e07aa012780138049e031e012780c48049e032a012783068049e021a012780848049e07320127806c8049e0772012782d28049e0d120127836d8049e01c201278093804f60636013d818c804f609fe013d8219804f609ee013d8278804f60592013d830b804f60d62013d81a380daa024f023d0093c063c024f) (ReplayFast.packedGroup 2 0xd381df8034e047a00d383848034e0ac600d383868034e01ea00d383858034e0d1600d382b78034e01fe00d380838034e021e00d380698044e07aa011383878044e0c1a011380848044e07960113809e8044e0f5e0113819c8044e06c6011380898053e06ca014f83688053e02a6))))
def a14 : List (Nat × Nat) := [(15,0x3880e006682e015c08003f01f40e206f03000c005e01f), (76,0x1c4070033413a08003f01f00e206f030010406002f016808803e00f), (95,0x1c00dc06682f015809d03000b0030010), (105,0xe203b81c00dc06682b413a08003f01f00f607203881a80cc0650300138082030016009804402000f8040014006), (115,0x7102f011e070033415808003f01f00f607203881bc0c003801780b004001f), (143,0x38813a09b01cc078038015009803e00f), (145,0x1f80e006e02f013a08c03e0180030010), (147,0xe2038019a0ae04e82000fc07c03d81c40de064030010406002f011008003e00f), (166,0x38811e07f83d81dc07e03d808003e019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x251001ec0c2c007b0265001ec0e14007b02db001ec024c007b003d0065c04cc09d50007827f8001e0e16000781a38001e076a000783878001e0592000782598001e08620007827a8001e0866000781de8001e0e12000783868001e01ea000782ff8001e0196000783578001e0742000780418001e01120007806e8001e00aa000780298001e055a000782508001e02b6000781258001e0172000783b98001e0f02000782288001e0126000780038034e0a7a004e8061c1c24018703990061c018c018700010061c1c2c018706e30061c0ef4018705630061c1c34018700f50061c1a2c0187056f0061c03fc0187009d0061c004c0187001f0061c00fc018703c90061c1c3c0187060d0061c0e5c018701cd0061c04440187010d0061c041c018703cb0061c034c018703a50061c03a4018700750061c010c018700e10061c030c02bf023d00afc04f402bf025d00afc0acc02bf02bb00afc053c02bf033900afc0d8c02bf060501434053e09fe014f81b58053e06de014f81a580de2027b023d009ec180c027b05e9009ec0a1c027b033902284034e019600d383578034e074200d380418034e01be00d381ca8034e018600d3811e8034e0c1a00d383dc8034e072e00d3812f8034e04ba00d383018034e0bca00d383038034e0bd200d381358034e018200d3819c8034e02a600d381b18034e06aa04a28061c12b4018700fd00b840306091e00c1825980306094200c1814780306115206ba801fc063c007f0189001fc1c3c007f060d001fc0e5c007f0709001fc158c007f070d001fc03d4007f070b001fc1a2c007f056f001fc03fc007f0111001fc0434007f010b001fc041c007f009f001fc24e4007f00cb001fc151c007f00dd001fc00fc0183039b0060c01fc018300810060c01bc018303950060c03040187031b0061c08fc018704510061c17a404c500c181cb8030604c200c1812f803060bd200c1811c80f9200df07090037c1c3400df00f50037c0e6400df06af0037c01bc018305a5006c400fe0e12003f8385800fe0ac6003f8386800fe01ea003f8345800fe0ade003f807f800fe021a003f804f800fe0196003f806e800fe01be003f8044800fe0a8e003f8085800fe1272003f81d3800fe031e003f80c4800fe032a003f8387800fe0c1a003f81cb800fe020e003f8080800fe0732003f8371800fe00ea003f81ca800fe0a72003f802a800fe00a6003f8060800fe01a6003f812e800fe070e003f811c800fe0186003f801f804f6033a00b48069c0ef401a703150069c0c6c01a703190069c10cc01a704f50069c13dc01a7079d0069c185c01a703b500ad4030e074e00c382b78030e070e00c3811c8030e0c9a00c381fd82152018303bd0060c0654018307090060c1c34018305570060c0e3c018300c10061c162c018705cd0061c056c018707530061c15440ee500c1830380306071e00c181de803060e1a00c1808580306127200c180c780306031200c180ca80306039a00c18384803060aae00c183ce8030610aa00c180ad803060d0a00c183a9803060b0200c182cd80306033600c1832981eaa00c7001f0031c065400c703c90031c1c3c00c700130031c183400c703970031c1c2400c700010031c158c00c7070d0031c03d400c7070b0031c1a2c00c7056f0031c03fc00c701110031c043c00c701070031c155c00c700270031c030400c700c30031c018c01a704850069c103c01a704910069c123401a704830069c0fa401a702c90069c0d5401a7031b0069c08e401a701850069c10e401a7007f0069c010c01a700e30069c0f4401a7014d0069c0dac01a706af0069c1ac401a703950069c17b404b9006380618018e0182006380138018e003e006380ca8018e0792006383878018e0026006383068018e0e12006380008018e0ac6006383868018e01ea006383858018e0d16006382b78018e01fe006380888018e021e006382ab8018e0132006380698018e07360063803f8018e00be00638031804f611e6013d8357804f601c6013d81ea804f607a2013d8073804f6047a013d847e804f6024e013d818d804f609fe013d827b804f609e2013d8164804f60d62036a8093c08f4024f03970093c096c024f01230093c181c024f033901b14039e096600e7818d802fa01a700010069c004c01a7001f0069c026401a700c30069c030401a700270069c0e2401a701950069c0f2401a7070f0069c183401a707090069c158c01a7070d0069c03d401a7070b0069c1a2c01a7056f0069c03fc01a701110069c043c01a701030069c155c01a705ff0069c0e6401a700d30073c1abc01cf03950073c01a401cf00e30073c0f4401cf00e70093c044c024f03150093c0c6c024f03190093c13fc024f04330093c123c024f04f70093c13c4024f04010093c0b24024f06170093c0c1c024f06b10093c0dac024f02fd0093c0ae4024f02df0093c186c024f02e10093c02e4024f027501564044e01ce0113811e8044e0e1e011383068044e072e011383868044e04be0113812e8044e0c06011381c78044e0bca011383038044e0bda011382f48044e04d6011380898049e0672012781b18049e057202868089c1c3c0227060d0089c1c2c022704ff0089c13dc022704f10089c048c022702c90089c0c1c022706b10089c1b640227036b0089c0bf4022704eb0089c0d74022702db030b4039e0e1e00e783068039e072e00e783858039e096a00e7820a8039e095e00e782558039e07de00e782598039e059200e781aa8039e047200e7818d8039e06d600e7812e8039e0bda06b08069c026401a707090069c158c01a7070d0069c15bc01a700f50069c1c2c01a7068b0069c03fc01a7010f0069c044401a700c10069c030c01a7011f0069c00bc01a700270069c00ac01a7018f0069c062401a701950069c0f2401a701cd0069c041c01a7070f0069c0f5401a700e70069c049c01a703bf0069c034c0227031b0089c0c64022704ff0089c10cc022704f70089c13c4022700f30089c1ac4022702c90089c0d1406d5) (ReplayFast.packedGroup 3 0x60d0003c0e5c000f07090003c158c000f070d0003c03d4000f070b0003c1a2c000f056f0003c03fc000f01110003c0434000f01070003c040c000f01010003c0e64000f03cb0003c0274000f06e30003c0ef4000f00c30003c0c54000f031b0003c08fc000f03190003c13fc000f04330003c1c1c000f04f50003c123c000f04f70003c13c4000f04b30003c185c000f02c90003c1c5c000f091d0003c0ed4000f03470003c053c000f071d0003c0db4000f02b90003c0aec000f05050003c0de4000f073d0003c22c4000f06ff0003c1bec000f06f50003c1bc4000f06ed0003c1d1c000f06e90003c001c007b00e9001ec01d4007b0391001ec010c007b0451001ec04f4007b030d001ec098c007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f3003ac039c00eb023d003ac23f400eb003d003ac0c6c00eb04ff003ac13dc00eb04f1003ac114400eb02c9003ac1ac400eb05e9003ac053c00eb02bb0131400f6047a003d8387800f60c1a003d81cb800f60e1a003d812f800f6057601268003c0004000f00130003c007c000f00630003c00fc000f01890003c0654000f03c90003c1c3c000f) (ReplayFast.packedGroup 1 0xeb070f003ac183400eb0397003ac1c2c00eb0709003ac1a2c00eb070d003ac0e6c00eb007f003ac020400eb))))
def a15 : List (Nat × Nat) := [(3,0x7101c00cd05c02b810007e03881bc0c0030017808804001f), (30,0x7101c00dc06682b414009d03e0180030010), (31,0x1c4070033415c09d04001f80f8071037818008203001780b403e00e), (49,0x3880e006682e015c08003f01c40de06001800bc03e00f), (55,0x71027411e03f01f00d406603200f005402200f806802c00e), (58,0x7101e00ee070033413a08003f01f00c004e02080b004201f), (96,0x3f01c00cd05e02ec1700a6052024812208403e0180058028), (97,0x7101c00dc06682e015c08003f01c40de06001800bc04001f), (115,0x1c00cd05e02b013a07c03000b0030010), (137,0x1c408c03d81dc0e006e033418009e04e826811c07e03e018009c038016008002c010), (167,0x7e03e81e00ee07003781800be04001f80f8060)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47300c4c12b4031304ab00c4c0fbc031306f100c4c0b240313071500c4c185c0313030700c4c1ac4031306f500c4c0d1c031306fb00c4c1bfc031308b100c4c1cf40313050500c4c049c031300eb00c4c07cc0313056100c4c174c031304b100c4c06240317039300c5c010c031706d900c5c235c031704a900c5c241403170329035b40626087e018982f48062604ca0189812580626061a02528093c0d1c024f010d0093c0324024f03a10093c022c024f02ad0093c186c024f02fd0093c0c04024f033d0093c0cec024f03ad0093c1ccc024f071f0093c05e4024f01d703ae402fe047200bf811e80fba007f0709001fc1c34007f00f5001fc0ebc007f0001001fc15bc007f0563001fc1c2c007f068b001fc03fc007f010b001fc0434007f01b3001fc0804007f0007001fc00cc007f0027001fc007c007f002f001fc00ac007f03d7001fc0394007f070f001fc004c007f060d001fc043c007f0109001fc041c007f0103001fc155c007f0399001fc0f2c007f003f005fc0e94017f00ab005fc03ac017f00e9005fc02f4017f00bb005fc01e4017f00bf0093c049c031302b300c4c0aec0313013d00c4c057c0313018500c4c02e40313017500c4c010c031306db00c4c038c031303bd00c4c060c031305bb00c4c0694031303c700c4c239c0313028700c4c0e7c0313009500c4c1274031304a300c4c126c031306b700314060e07a2018382e78060e07ae018383ce8060e0f46018380208060e037e018382e9807ca02eb013d00bac112c02eb040500bac113402eb043b00bac10f402eb08c900bac218402eb0165004a4057e0806015f81fe8057e07d6015f808e8057e07f2015f81fd8057e0e2a015f83768057e0de2015f837a8057e0df6015f837f8057e1162015f839e8057e0d6e015f83978057e123a071e809ec0cdc027b05fd01434049e0e1a012782b78049e0e12012782b18049e01ea012783858049e0d160127807f8049e04020127805d8049e07ae012783878049e0c1a012781cb8049e0366012780838049e0732012781e58049e04be0127812e8049e0c06012782f48049e0516012781438049e04d6012781478049e078e012780f88049e034a012783f98049e03ea012780ae8049e0b9a012780208049e0f2e0127836d8049e02ca043c805fc1c3c017f060d005fc0ebc017f0709005fc1c34017f0557005fc03d4017f070b005fc17fc017f0399005fc0f2c017f08cf005fc12d4017f04af005fc11cc017f04ad005fc12ac017f03ef005fc02fc024f06f10093c0b24024f07150093c0c1c024f01850093c010c024f06db0093c1bd4024f00e30093c0ef4024f06fb0093c0f44024f06ff0093c22c4024f073d0093c1414024f0127009ec0aec027b0063009ec0dc4027b033d009ec1adc027b033b009ec0de4027b071f009ec18e4027b0733009ec16ec027b01a5009ec0f1c027b02f5009ec0b4c027b062f009ec12a4027b0609009ec0e3c0db1012784678049e0de20127837a8049e0df60127837f8049e11620127839e8049e095a012782578049e0e2a012783878049e0e16012781648049e082a012783068049e072e012782ff8049e04ba012781628049e071e012782f68049e06b6012781ae8049e009a0127836c8049e009e0127830b8049e0e3e012781db8049e0952012781c28049e05b6012783978049e05a602e6801fc1c24007f070d001fc03d4007f03af001fc0004007f056f001fc158c007f070b001fc1a2c007f00ff001fc042c007f010d001fc06cc007f0201001fc001c007f0033001fc009c007f001f001fc00bc007f002b001fc0e24007f03d7001fc0394007f070f001fc004c007f060d001fc0444007f0107001fc040c007f03cb001fc0324007f03a1001fc022c007f0083001fc0374007f003f0093c0404024f03950093c0acc024f02b70093c0aec024f06af0093c19bc024f00930093c1744024f01d70093c0ef4024f0127009ec0614027b00b9009ec11bc027b0411009ec1274027b043d009ec128c027b049b009ec0134027b0063009ec14ec027b06b7009ec0efc0f4d012782018049e07fa012781f58049e07f2012781f68049e00c6012782fb8049e067a012783ef80a1a0203070f0080c1834020303970080c0ebc020303990080c1ee40203025f0080c0974020306030080c0e3c020305e50080c17b4020305e90080c09ac020300750080c1b640203004f0080c0e14020300cb0080c11bc0203049d0080c128c0203049b0080c1264020300c30080c0c1c020300d30080c0cf4020306b70080c1f7c020302d3017a4034e0e1e00d383068034e073200d384838034e05fe00d3816d8034e05d606168065c0a3c0d7500c3824e8030e094600c383588126a012707090049c158c0127070d0049c03d40127070b0049c1a2c0127056f0049c03fc012701b30049c0444012701070049c0f2c012706af0049c19bc012705d10049c075c012701d90049c0ef4012706930049c056c0127015d0049c1e740127017d03f9401d608760075821e801d6051e0075845481aea007f03d7001fc1c3c007f060d001fc0e5c007f0709001fc1c34007f00f5001fc1c2c007f0399001fc233c007f04b5001fc12bc007f04ad001fc12ac007f03ef001fc02fc007f06f1001fc0b24007f0715001fc0614007f06f5001fc1bec007f06ff001fc22c4007f073d001fc1414007f003f003ac097400eb0395003ac0aec00eb06af003ac1b6c00eb01d7003ac0ef400eb0063003ac0cf400eb033b003ac1c7c0e65006381b58018e06de006381a580de2007f0493001fc11cc007f04af001fc1054007f04b5001fc180c007f038f001fc17b4007f06d9001fc013c007f04a9001fc0e14007f0277001fc0cb4007f032f001fc0de41045001f80728007e0796001f804f8007e0302001f849c8007e1012001f80648007e0fe6001f82e88007e03ae001f804581e5a000f00130003c0004000f03cb0003c0f24000f01950003c007c000f00630003c00fc000f00750003c030c000f00070049c0c6c0919) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12781f18049e023a012781fc8049e07f6012781f68049e05920127838a8049e0c2e012783768049e0d62012782fb8049e068e012783788049e055a0127837a8049e04960127837d8049e07ca0127837f8049e11620127839e8049e0a0a012780938062e0762018b81828062e0346018b81fb8062e02f2018b848c8062e10fa00da80c4c004c0313002700c4c1c240313070d00c4c03d4031303af00c4c00040313056f00c4c158c0313070b00c4c1a2c031300ff00c4c042c0313010d00c4c06cc0313020100c4c001c0313003300c4c007c031300bf00c4c00fc0313031900c4c0c54031303bb00c4c0e24031303d700c4c040c0313070f00c4c17fc031308cf00c4c12d40313041500c4c12bc0313) (ReplayFast.packedGroup 2 0x317070900c5c1c34031700f500c5c1c3c0317039500c5c0acc031702b700c5c0aec0317066f00c5c04f4031700b900c5c0ef40317046f00c5c1274031704a300c5c126c031706b700314049e021a012780648049e01ba012780418049e0742012780e68049e0366012780818049e0bfe012781e58049e0806012781fe8049e07d6))))
def a16 : List (Nat × Nat) := [(3,0x1c407003341700ae04001f80e206f03000c005e01f), (15,0xbe05c025c12c05702000fa071037018009c04c01f00f007603701800bc05a010), (31,0x1c4070037019a0b8057023010007e03e81c40c0030017808003e00f), (49,0x3fc1f80fa07803b81c00de06002f810007e), (58,0x7003341780bb05c02b414c0a404c024812208403000b0050018), (73,0xe202000fc07d03881b80cc06002c813809804101800a804402000f806802c010), (95,0x38019a09d0468180058010), (97,0xe006f835015009203f018009c028), (101,0x2e015a0a90530290122088), (105,0x71023c0ff07903b81bc0d4068033c19a0c904e824811c08c027008003e019), (128,0x71023c118070037019a0c005c02b414c09d04d023811807e030013807002c014008003e016), (147,0x2820e006d035019a0bc05d82e016e0ae056824011c08c04001f80fa071037018009c03e01d80e006e03001780a8040010), (158,0x39419a0bc05682a811802c), (175,0x72038019a0bb05682400fc06a032018009c010), (186,0x12807003341780ad05502a013008c03881a80c806001c00c00580260110060014006), (193,0x5f010007e03e81e80ee06a03301900c005f02b0138078022), (196,0xe2038019a0b805702b010007e03e81c40c0030017808003e00f), (197,0x1c408f03f01e00e006683001780ad04d824411808003f018009c02c014008003e016)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14783f48051e10aa0147829d8051e0cbe014782888013a0153070f0054c1834015303890054c00cc015300930054c08e40153070d0054c24e40153009f0054c00bc015300270054c0e5c015303af0054c1c24015300f50054c0f2c015300a900a3c02f4028f00c300a3c0f1c028f017b00a3c04dc028f06af00a3c0e54028f025d00a3c180c028f038f00a3c181c028f06d900a3c013c028f036300a3c1954028f038500a3c0d54028f04ed00a3c0dec028f04a300a2c0cbc04ed01378384804de0e1a0137807a804de0e1e01378076804de01b2013782d2819ba018703cb0061c1a14018707f30061c1574018705510061c04dc102500bd8387802f60e1600bd8225802f6089a00bd8229802f6118e00bd821e802f60e2a00bd81aa802f60dda00bd8378802f60dea00bd837d802f60dfe00bd8458802f60e7a00bd849d802f6066a00bd831e80d8a0153070f0054c18340153069d0054c024c015302390054c0e5c015304ff0054c13dc015304f10054c1284015304510054c0c1c015300a9005ec0974017b0603005ec0e3c017b05ed005ec1b64017b004f005ec1ac4017b04eb005ec0e14017b00d3005ec09dc017b032d007d402a60e1e00a98385802a609fe00a98164802a6091e00a98384802a60e1a00a9807a802a6079600a981ca802a604ae00a9815d802a60d5e00a98337802a6077a00a982d2802a6029e00a9806c802a601f600a980bd802a6099e00a980d1802a6034a00a98090813aa012702390049c0614012702650049c0c6c012708f30049c123c012704f10049c12840127030703e640226074e00898387802260c1a00898385802260796008982018022607fa008981f580226023a008981fd8022608020089814b8022607da008981aa802260e2a0089837680226063600898378802260dea0089837d802260dfe00898458802260e7a0089849980226066a0089831e80d8a007f0709001fc1c34007f00f5001fc0004007f0563001fc1c2c007f068b001fc15bc007f00ff001fc0434007f0007001fc0394007f070f001fc004c007f060d001fc0804007f0107001fc17fc007f03d7001fc00fc011309270044c031c0113082b0044c0314011303a50044c027c011300a90044c03ac011300e90044c022c011300890049c02ec012706c30049c0e6c0127007f0049c0204012708f30049c02fc01270093005ec04f4017b016b005ec2324017b03bb005ec17a4017b01f3005ec0f3c017b0609005ec17dc017b049d047d4024e08e6009382568024e0826009381f78024e087e009383d38024e0bd2009381c08049a007f03d7001fc1c24007f070d001fc03d4007f0001001fc158c007f070b001fc1a2c007f056f001fc03fc007f010d001fc001c007f00e5001fc1c3c007f0013001fc1834007f0201001fc06cc007f010b001fc0424007f03af001fc0f2c007f0389001fc00cc007f002b001fc009c007f002f001fc007c007f00bf001fc00fc0127039b0049c01fc012708f30049c23f401270093005ec02f4018700c300a2c10ec028b044900a2c0c1c028b07cd00a2c0914028b043d00a2c0e14028b008300a2c025c028b065d00a2c153c028b03a500a2c02ac02e900c381eb8030e0e1e00c383068030e0e1600c382ff8030e0e1a00c383848030e0bd200c380c28030e031e00c381dd8030e056600c3815b8030e057600c3809e8030e017200c380618051601060145832e8051601d6014580f98051603e2014581e780516078e014583048051611ce014582fd8049a0187049d0061c128c0187049b0061c030c028b046f00a2c1adc00c500bd8387802f60c1a00bd805f802f611fa00bd8479802f6072e00bd8386802f60e1600bd8201802f607fa00bd81f5802f607f200bd81f2802f6059200bd8358802f60bd200bd8131802f6056e00bd815d802f6027a00bd835b8018a012700bf0049c11cc012704ab0049c0fbc0127043f0049c0c1c012705e90049c049c012702270122400fe0026003f8013800fe0e12003f8386800fe01ea003f81d7800fe0002003f82b7800fe0ac6003f8385800fe0d16003f807f800fe0216003f8086800fe0366003f8100800fe000e003f8019800fe003e003f805f800fe005e003f8015800fe07ae003f8072800fe0e1e003f8306800fe021e003f8084800fe020e003f8081800fe0aae003f81cc800fe0796003f801f8024e0776009380c48024e012600bd81d2802f6015600bd8075802f601d200bd805e80516027a0145805d8051603e6014580f88051600f2014580af805160ac2014582e9805160bb6014581e38051601720145847380516050e01458301805160bf6014580938051602ea01458021805160db601458026805160db20145807180516076e014580a28051e0306014780a3805f60b76017d80d0805f6076201348093c1c3c024f060d0093c0e5c024f070b0093c0e4c024f02650093c23cc024f07bf0093c1914024f02250093c09240cc1009380c48024e0026009380138024e0e12009383868024e01ea009381d78024e0002009382b78024e0ac6009383858024e0d160093807f8024e0216009380868024e0366009381008024e000e009380198024e003e0093805f8024e007e0093818c8024e062a009381dd8024e005e009380158024e0712009381eb8024e01ca009383878024e0c1a009380888024e020e009381e58024e0192009381d08024e0116009380418024e01ba009380938024e0316009380c78024e00ea00938049805f60176017d8357805f603e6017d80f8805f60a72017d802a805f60b9a017d82ed805f6078e017d80bc805f60f52017d80a9805f6076a017d834f805f6093a06168049c0f5c012707090049c158c0127070d0049c03d40127070b0049c1a2c0127056f0049c03fc012702010049c040c0127070f0049c1744012701d70049c03b40127009300bec013402fb053500bec158402fb053b00bec07bc02fb017d03d3401d6080e0075821e801d60bee00758065801d60452007480c7c0e5c031f05e900c7c099404c5) (ReplayFast.packedGroup 3 0xa981f1802a607f200a98200802a606aa00a98097802a6063600a9819c802a60c7a03628044c009c011300330044c0e240113003f0044c1c240113070d0044c03d4011300010044c158c0113070b0044c1a2c0113056f0044c03fc0113010d0044c001c011300e50044c1c3c011300130044c1834011301b30044c04440113010b0044c041c011301030044c027c011309390044c0324011303a10044c022c011300830044c0374011300890054c024c015300a9005ec01fc017b0451005ec0c6c017900a98387802a60c1a00a981c4802a6006600a98049802a60e1a00a9804f802a6005e00a98013802a6005600a981d7802a6015200c3818d8030e09ea00c382188030e08a200c380618051e02f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc383068030e0e1600c383848030e0d1600c382b18030e08a200c382598030e00fe00c380c580402017b070f005ec1834017b03ef005ec100c017b03fd005ec0fac017b03e3005ec0fe4017b0401005ec0d54017b012f005ec0c6c017b0339005ec18f406c500a98387802a60c1a00a981c9802a6012600a98073802a6080600a981fe802a607d6) (ReplayFast.packedGroup 0 0x30e0e1e))))
def a17 : List (Nat × Nat) := [(31,0x1c407003341700ae04001f80fa07103000c005e01f), (58,0xe006682f01760b8056829813009103000b0050018), (68,0x3880e006682e015c08003f01c40c003001780b403e00f), (73,0x38019a0bc04e826412208e03e018009c028), (84,0x1c4070033413a09904701f80f806002700b0050010), (94,0x7101c00cd04e82400fc07c0300138058010), (97,0x1c408f04601f80f0070037019a0b80530274130091047023010007e03e018009c04101600a003e016), (147,0x1c406682e014409d04c8250122084), (155,0xe204780fc07c03d81a80cc064011008003e016), (162,0x7c83241700a90530290110028), (199,0x17809d04d026412208c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93004fc1d4c013f054f004fc1554013f076704094024e0a760093829e81e1a00eb03cb003ac001c00eb03d9003ac1c2c00eb0709003ac000400eb068b003ac1c3c00eb0013003ac183400eb003d003ac1c3400eb00f5003ac158c00eb056f003ac03fc00eb0109003ac043400eb01b3003ac064c00eb0219003ac0be400eb000f003ac00cc00eb002b003ac009c00eb002f003ac043c00eb006d003ac0e6400eb003f003ac022c00eb000b003ac02fc00eb0185003ac039400eb0397003ac073400eb0103003ac0ebc00eb00c9003ac203400eb03a1003ac020c00eb00df003ac01d40127020b0049c01fc012703d50049c076c012700ef0049c024c013f0339004fc051c013f0363004fc181c04b9009381df8024e004e009380198024e0796009382578024e08e6009382098024e0926009383fc8024e0c56009381e98024e0c6e009381a08024e064e009381b18024e069e009381e38024e076e009383f98024e009a0093829d8232a011700e50045c1c3c0117060d0045c0ebc0117070d0045c12cc0117008b0049c1974012703a50049c02ac0127013100774022e0966008b83878022e0c1a008b834e8022e0e1a008b83848022e0742008b80418022e0942008b82fb8022e0172008b80608022e056e07b8801fc02fc007f070f001fc1834007f0397001fc0fbc007f0401001fc0ce4007f0147001fc097c007f025d001fc0e6c007f05e901354003e0e12000f83868003e01ea000f82b18003e0e16000f83458003e0ade000f807f8003e021a000f80c98003e01ca000f810c8003e05f2000f81ec8003e0e1e000f83068003e0366000f80878003e0216000f80818003e075e000f81e58003e013e000f849c8003e018e000f80648003e0712000f80198003e0056000f80138003e005e000f80368003e101a000f80418003e01be000f81058003e040e000f81ea8003e03b6000f80ee8003e02ae000f80338003e0f2e000f83f98003e078e000f8007800fe0636003f8218800fe0802003f83d4800fe1022003f842a800fe0126003f82a1800fe0cbe003f8228800fe0a22004e8007c064c001f009f0007c0324001f00830007c031c001f03890007c24e4001f00e50007c0f64001f03af0007c0f2c001f000f001fc08e4007f0093001fc00fc011703650045c0d8c0117063701bd400fe1272003f804f800fe0862003f8091800fe0f52003f8408800fe10aa003f829e800fe0cbe003f82888013a001f04010007c003c007f063d01b1400f60e12003d8386800f601ea003d8000800f60ac6003d8385800f60d16003d82b7800f601fe003d8086800f6000e003d80c9800f601ca003d810c800f605f2003d81ec800f60e1e003d8009800f60c1a003d8100800f60366003d8084800f6075e003d81e5800f607ae003d8008800f603aa003d8370800f60d92003d81be800f60416003d805d800f602ae003d80aa800f607a2003d80da800f601be003d80dd800f60cba003d8062800f60cf6003d81d2800f60156003d8013800f6005e003d83cb800f6017e003d83f9800f6078e003d801e800fe0776003f80f9800fe0abe003f81e7800fe0bb6003f83d4800fe071a003f81f0800fe0826003f8216800fe027a003f80a9800fe06a6003f8044800fe07860094801ec02fc007b070f001ec1834007b03cb001ec00f4007f0185001fc1a74007f003f0045c04f4011702870045c054c011708c90045c18140117039f0045c0224011700950045c025c011703c30045c0024011703530045c10b410650089824e823ea007f03af001fc12ac007f00d5001fc12c4007f0307001fc1ae405e9003d8387800f60c1a003d81cb800f60e1a003d81f7800f60d02003d8143800f60bee02948003c1c3c000f00130003c1834000f07090003c0004000f05630003c1c34000f00f50003c1c2c000f068b0003c15bc000f00ff0003c0434000f01070003c001c007b003f001ec0224007b0927001ec031c007b03a5001ec027c007b00e9001ec1b0c007b039b001ec01fc007b0081001ec039c007b003d0045c0c6c011704010045c02e409410089801f80226000e0089838780226002600898306802260e1200898000802260ac6008983868022601ea00898385802260d16008982b78022601fe008980e680226021a00898083802260206008981c48022600660089801580226004e00898017802260112008b805f8022e017a008b8045802a60cba00a981d2802a6015200c3818a8030e063600c3818c8030e09fe00c382198030e09ee00c382788030e096600c383588030e0c2e00c381838030e027a00c3807d8030e01e600c3816f80bf20153070d0054c1c24015305630054c1c2c0153068b0054c15bc015300ff0054c04340153065d0054c02ac015303a50054c02fc0153070f0054c1834015303970054c0734015301b30054c02a4018700c3007bc0ce401ef0287007bc051c01ef0603012e4030e0e1e00c380a08046a0153070d0054c1c24015305630054c1c2c0153068b0054c15bc015300ff0054c04340153065d0054c02ac015303a50054c0394015301b30054c0424015303af0054c13d4015304b30054c04f4015300f70054c04c401dd008b805e8022e0e1e008b83068022e0e16008b83848022e0742008b8045802a6010600a9806f802a601ba00a980548030e063600c382198030e094200c382598030e0bee00c380608030e045200ca8054c1c3c015300bd0054c02a4018700750061c01fc018700bf0061c18340187070b0061c1c240187068b0061c158c018703990061c0f2c018700c3007ec03f4020303390080c0404028f070f00a3c1c34028f02b700a3c0aec028f028700a3c181406c500fd805e803f60e1e00fd8306803f60d3a00fd8054803f6017e00fd8385803f6119e00fd825a803f6095e00fd8239803f6095a00fd807e8051e0956014782498051e0282014783788051e05920147838a8051e060e0147835b8051e0dea014783828051e125a0147837d8051e0e7a0147845881bfa00eb060d003ac01d401cd) (ReplayFast.packedGroup 3 0x3a10033c020c00cf04a10033c17dc00cf00c10033c08a40195003f8009800fe0002003f8003800fe007a003f8007800fe004e003f805f800fe0e12003f82b1800fe0e1a003f807a800fe0e16003f8345800fe0ade003f807f800fe021e003f810c800fe0326003f8036800fe005e003f8015800fe0066003f8086800fe01ca003f817c800fe07b2003f8387800fe0c1a003f81cb800fe0366003f8084800fe075e003f82ab800fe0732003f801f8019e030a006780458019e00ea006781d28019e0156006780758019e01de006781058019e04120067840a8019e02da006780de8019e02aa006780338027e013e00a9819c802a6028e00a98143802a60c06025c804fc040c013f0413004fc039c013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2782b78009e01fe002780868009e0326002780728009e04320027817c8009e0e1e002783068009e0366002780878009e0212002781d78009e0066002780158009e004e002f8017800fe00da003f801f8019e0636006782598019e080200678033801d60cba007581d2801d6015600758098803ba00cf04b30033c10cc00cf070f0033c1c2400cf) (ReplayFast.packedGroup 1 0x3e0002000f80098003e000e000f801e8003e001e002783848009e0e1a0027807a8009e0ac6002783858009e0d16))))
def a18 : List (Nat × Nat) := [(3,0xe2038019a0b805702000fc07103000c005e01f), (7,0xe2038019a0b805702000e206001800bc03e00f), (68,0xe407002a012406a03301900c0028), (73,0x7202d015804401900a8048014006), (163,0x3880fd07603701780ad04d82300f802c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b82938012e009e004b80258019e01c6006782b08019e0a7a006782ce8019e02e601f2801fc1414007f0187001fc0634007f07c3001fc1874007f061f001fc1c7c0e65000982208002607e2000981c48002608ea0009820b80026097a0009801a80026060e000983b5800260a760009802780026070a00098004800fe0486003f814781252007b070f001ec1c2c007b04c7001ec0b24007b0419001ec1304007b0477001ec1c24007b068b001ec1c34007b03d5001ec03b4007b0063001ec0ef4007b0027001ec1104007b05e9001ec0614007b0265001ec063c007b0127001ec0c64007b07fb001ec089c007b02a303304005e0792001781c48005e097e0017823a8005e082e001781008005e0222001780878005e020a001783868005e0ade001783858005e0e12001783458005e0ac6001782ab8005e01ea001781e58005e08ba0017803d8005e00a2001780198005e0176001783578005e074a001782e58005e0a66001780568005e015e001783c88005e031a001782df8005e0b82001780718005e0a4a001784028005e0eda0017800b800d20067070d0019c1174006700510019c1294006703d70019c1c3c0067070b0019c131c006702c90019c11d4006704770019c1064006704170019c0184006706e70019c1d14006706eb0019c1d3c006706f50019c1bec006706ff0019c140c006704bf0019c1304006707150019c041c006703af0019c1c24006700f50019c0f54006701d70019c0764006700630019c0ef40067066f0019c1494006700470019c00bc006704bd0019c00b4006700290015c04140057070d0015c03e4005701eb0015400be123a002f818e800be063e002f838f800be0e72002f838181d02005707090015c011c0057070d0015c0764005700510015c0414005705570015c2014005706c70015c201c005700f90015c146c005701e903a94003e07ae000f80038003e098e000f823a8003e082e000f83848003e0002000f82b18003e0e1a000f807a8003e0e16000f83458003e0ade000f807f8003e0402000f80d98003e0216000f80818003e075e000f83878003e0796000f80c08003e001e002b80d1800ae034a002b8090800ae0786002b825d800ae0056002f81cb800be0042002f8075800be03ea002f82b0800be079e002f82e9800be0986002f819f800be069e002f81db800be0622002f8220800be00fe002f802180132004303cb0010c068c004303a70010c02dc004300b50010c1544004303870010c14ac004300370010c0084005f01390017c1da4005f003103f9400ae000e002b80c0800ae0796002b8384800ae0002002b82b1800ae0e1a002b807a800ae0e16002b8345800ae0ade002b807f800ae0366002b80d2800ae0346002b8090800ae0976002b81e1800ae0762002b81d3800ae07ae002b81c4800ae0832002b823b800ae0402002b8088800ae021e002b8085800ae020e002b8082800ae075e002b8387800ae0732002b822e800ae00f6002b8028800ae0056002f8075800be03ea002f82b0800be079e002f82e9800be0cce002f8346800be0986002f81c3800be07e2002f819f800be069e002f83e3800be0622002f814d800be04de07cc8015c1c340057045d0015c0144005701810015c0f2c005701a50015c068c005701210015c12ec005703c30015c0e9c005704bf0015c11d4005704170015c1c24005700f50015c02dc005700b50015c1ff4005706af0015c0e7c0057055d0015c152c005700150015c006c005701d90015c016c005704950015c0fc40057014b0015c08b4005702770015c0e84005700790015c201c0057077f0015c00c40fe5000f80c08003e074e000f81eb8003e097e000f823a8003e082e000f83848003e0ac6000f83868003e01ea000f83858003e0d16000f82b78003e01fe000f81008003e0366000f80858003e020e000f80818003e0e1e000f81cc8003e001e002b81cb800ae0c1a002b8015800be014e002f8052800be01d6002f8074800be0176002f80f8800be03ea002f81dd800be0ac2002f82af800be0bb6002f8059800be070e002f8017800ce07e2003380c2800ce08820033803f800ce00860033836d800ce009a003382d0800ce0d2601728017c0f2c005f00250017c00dc005f00190017c1e9c005f05b903d8400ae0e1e002b8007800ae0c1a002b81e4800ae0302002b81d3800ae07ae002b8385800ae098e002b8164800ae097e002b823a800ae082e002b8384800ae0ac6002b8386800ae01ea002b8345800ae0ade002b807f800ae0402002b80d9800ae0216002b8083800ae0796002b805b800ae016a002b82af800ae0aa6002b82a8800ae070e002b8295800ae10e6002b80fa800ae03de002b81ea800ae01da002b81dd800ae00c6002b81de800ae004e002b8220800ae030a002b81f8800ae004a002b801b800ae0f4e002b82dc81ec2004f07090013c1c34004f00f50013c0e64004f007f036d4003e0792000f80c08003e07ae000f82638003e097e000f823a8003e082e000f83848003e0ac6000f83868003e01ea000f83858003e0d16000f82b78003e01fe000f81008003e0222000f80878003e0216000f80838003e020a000f83878003e0796000f822e8003e00f6000f80288003e001e002780538009e014a002780758009e0176002780f88009e03ea002780a48009e0296002782b08009e0cce0027800e8004e0026002782e08009e0a4e07a68009c1c34002700510009c1c24002705570009c03d4002700790009c201c002707a90009c1494002705bf00714003e0e1a000f80288003e074e000f81eb8003e0e1e000f83858003e0592000f83848003e01ea000f805a8003e0ffa000f83578003e002a000f81ea8003e03b2000f80318003e077a000f83378003e0a4a000f8023820ea000f07090003c0004000f05630003c1c34000f00f50003c1c2c000f068b0003c15bc000f00ff0003c0864000f010d0003c1c3c000f00070007c0f64001f01930007c003c002700c70009c0314002700eb0009c037c0415) (ReplayFast.packedGroup 3 0x7a100cb401560b7e005582e08038a005f03d70017c1c3c005f070b0017c0b24005f07090017c1c34005f00f50017c0f54005f01d70017c0764005f00ed0017c018c005f03bd0017c00bc00ab004703374012e047a004b81cb8012e0792004b83878012e0c16004b81eb8012e08ea004b823b8012e0832004b820b8012e00c2004b83738012e0e8a004b83758012e0e9e004b837a8012e0df6004b837f8012e1162004b839e8012e097e004b82608012e0e2a004b83868012e0ade004b83848012e0ac6004b81d78012e0aae004b807a8012e0796004b81f88012e007a004b805d8012e0d5e004b81ca8012e00aa004b80298012e00be004b80348012e031e004b82208012e007e004b80048012e0a3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b82608012e0e2a004b83868012e0ade004b83858012e0e12004b83458012e0ac6004b82ab8012e01ea004b81cc8012e0796004b8025801d6071600758040801d600520075825e801d6005e0075805d801d60d5e007581ca801d600d20075802a801d600ce007582e2801d603e2007581dd801d604be0075812e801d60bd2026a8033c0f2400cf) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b81eb8012e098e004b823a8012e08ee004b820c8012e082e004b80308012e0dce004b83a28012e0dd6004b83a78012e0dea004b837d8012e0dfe004b82818012e097e) (ReplayFast.packedGroup 0 0x12e047a004b81cb8012e0792004b83878012e0c16))))))
def a19 : List (Nat × Nat) := [(3,0x7101c00cd05c02b810007103000c005e01f), (4,0x118070033415c0ad04c02300c004e01c00b8040016008003c014006), (7,0x3880e006682e015c08003f01f40e206001800b403e00f), (9,0x71026c11e04e02000fa07203781b00d406402d0150078038011008003e01d009003c014004), (11,0x1c40a0838019a0ae04e02000fc07d03881bc0c004101700b003e00f), (16,0x17009602000e206e036018009803c01800b405402200f807002400f), (19,0x71023c05e020807c034019), (21,0xe2050413808003e81ec0e404c01e00e0058022010007c03a0170090040014006), (23,0x1d58d861c408f03fc1e00ee070033c19a0c005682000fc07d03d818004001f), (25,0x1c40a083c01dc0e0066830015c09c04001f80fa07b03000f007002e016008003e00f), (30,0xe204781f80f0077038019a0bc05c02b813a09104602000fc07b030010405c01f), (31,0xeac70303881bc0c804f), (37,0x7102f813a09b04782300e006682e015c0ad04e82000fc07d03881bc0c004101700a803e00f), (42,0x9b01bc0ce03e01c00dc064016), (51,0x7e03901bc0d4066032013805c022)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33807a800ce0e1600338345800ce01fe00338100800ce01760033811e800ce0e1e00338305800ce07ae0033823a800ce08ee0033820c800ce082e00338030800ce0dce003383a2800ce0dd6003383a7800ce0dea0033837d800ce0dfe00338458800ce0e7a0033825f800ce09820033838a800ce036600338083800ce0732003381e5800ce0e5e0033835b800ce123a0033838f800ce0c56003380bc800ce03e2003380d1800ce034a003381dd800ce0242003380c2800ce097600338220800ce05ba09068017c001c005f000f0017c1294005f00250017c08f4005f00010017c1c24005f05630017c1c34005f00f50017c1c2c005f068b0017c15bc005f00ff0017c005c005f070f0017c182c005f03d70017c131c005f04750017c11dc005f04190017c105c005f00610017c1b9c005f07450017c1bac005f074f0017c1bd4005f06fb0017c1bfc005f08b10017c1cf4005f05050017c140c005f04bf0017c1304005f07150017c06cc005f01070017c0f2c005f01d70017c0764005f00330017c0e2c005f00810017c00a4005f04bd0017c00bc006f06b7001bc0cec006f033d001bc0cdc006f05fd001bc04f4006f071f001bc0a14006f027b001bc1ccc006f0295001bc133c006f04bb001bc04cc006f01630336400ce0e1e00338386800ce01da00338003800ce094a0033811e800ce0c160033823b800ce0e1200338000800ce0ac60033807a800ce0e1600338345800ce0ade0033807f800ce020e003381e5800ce07e20033801e800ce00660037803f800de0882003782f4800de030a003780c7800de024e0037815b800de0702003782fd800de044e00378110800de05e602868019c001c006703f10019c11dc006707090019c0004006705630019c1c34006700f50019c1c2c0067068b0019c15bc006700ff0019c041c00670033001bc1a5c006f07b7001bc0e44006f0441001bc17a4006f0265001bc049c006f02270331400ce000e003381f8800ce094a0033811e800ce0e1e00338305800ce098e0033823a800ce08ee0033820c800ce082e00338030800ce0dce003383a2800ce0dd6003383a7800ce0dea0033837d800ce0dfe00338458800ce0e7a00338282800ce097e00338260800ce0e2a00338384800ce0002003382b1800ce0e1a0033807a800ce0e1600338345800ce0ade0033807f800ce036600338087800ce020e003381d7800ce0732003381e5800ce097a00338183800ce0d6e00338181800ce06760033819e800ce066e0033809e800ce0e3e003380a9800ce056e00338399800ce092a003380c7800ce010e003380b2800ce08820033803c800ce03420033836d800ce0d52003380ad800ce02ba01348012c0004004b07090012c158c004b070d0012c03d4004b070b0012c1a2c004b056f0012c03fc004b00070012c003c004b00170012c131c004b04750012c105c004b02010012c06cc004b01110012c0414004b03cb0012c1174004b007b0012c0144004b00330012c02ec004b06af0012c0e94004b05330012c012c004b07f70012c0094006f076d001bc02b4006f0179001bc21cc006f01a3001bc1584006f003703334012e0e1a004b80038012e08ba004b80288012e0002004b803d8012e0e1e004b82528012e0c16004b823a8012e08ee004b820c8012e082e004b80308012e0dce004b83a28012e0dd6004b83a78012e0dea004b837d8012e0dfe004b84588012e0e7a004b825f8012e0e12004b82b18012e01ea004b83858012e0d16004b82b78012e01fe004b81008012e0366004b80848012e020e004b80828012e075e004b81f88012e0476004b805c8012e027a004b824a8012e0e5e004b80258016600620059834b8016601f2005980238016601ba005984028016602920059841d801660a36005982888025a009704a50025c0e24009704bf0025c1304009707150025c11dc009703af0025c1c3c0097070d0025c0f2c009704bd0025c1adc0097091d0025c1c7c009701790025c21cc009707f30025c1584009701390025c04ec009706670025c00d40097050903de400ce0e1a00338003800ce08ba00338028800ce00020033803d800ce0e12003382b1800ce01ea00338385800ce0d16003382b7800ce01fe00338007800ce002e00338263800ce097e00338260800ce08ee0033823a800ce082e003380d9800ce021e00338083800ce020a003381e5800ce03ae003380ec800ce0066004b8025801660fee0059801180166004a005980148016610760059825e8016600f20059835b80166077e005983d3801660b7a005980d2801660342005980f580166006e00588025c1c34009700070025c1174009700510025c00040097007b0025c12fc009704750025c105c009707090025c158c009700f50025c1c2c0097068b0025c15bc009700ff0025c041c009703af0025c0fc40097004b003ac12f400eb002d003ac00c400eb002b034b4012e000e004b82528012e0476004b83868012e03ae004b80008012e08ba004b803d8012e0e1e004b83058012e08ea004b823b8012e0832004b820b8012e00c2004b83738012e0e8a004b83758012e0e9e004b837a8012e0df6004b837f8012e1162004b839e8012e0a0a004b825f8012e0982004b838a8012e0e12004b82b18012e01ea004b83858012e0d16004b82b78012e01fe004b80d98012e0212004b80828012e0796004b835b8012e0676004b819e8012e066e004b838f8012e02a6004b83998012e092a004b80b28012e010e004b80d28012e012a004b80f58012e0aba06dc800bc1c3c002f04a5000bc182c002f04c7000bc11d4002f0477000bc1064002f0417000bc0184002f06e7000bc1d14002f06eb000bc1d3c002f06f5000bc1bec002f06ff000bc22c4002f073d000bc12fc002f04c1000bc1c54002f0201000bc0444002f010f000bc041c002f0103000bc1c34002f056f000bc0f24002f00170025c08f40097004b003ac0e9400eb05cb003ac03ac00eb013d003ac02ec00eb072f003ac1f0c00eb071f003ac22bc0979) (ReplayFast.packedGroup 3 0x2c9001bc17fc006f013d001bc0b14006f072f001bc0d6c0e3d0033823b800ce0e1200338386800ce01ea00338385800ce0d2e003383db800ce072200338220800ce0bd200338132800ce024e003381138198a001300070004c0fc4001304a50004c08f40013070f0004c182c001303890004c1c24001300010004c158c0013070d0004c03d40013070b0004c1a2c0013056f0004c03fc001301110004c0424001301030004c00cc001303370004c04f4001301530004c0e94001302b70004c1254001306af0004c063c001300530004c01a4001304410004c0024006f051f001bc149c006f004f001bc1574012d00338003800ce097a00338183800ce0e1a00338000800ce0ade00338384800ce0ac6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d839e800f60a0a003d8386800f60ade003d8385800f60e12003d8345800f60ac6003d82ab800f601ea003d8397800f60c3a003d819b800f60e66003d80a9800f6092a003d8043800f602ca003d8071800f6012a003d8354800f607a2003d80db800f60aba003d825d800f60986003d8026800f6076e0686801bc1c3c006f060b001bc1c2c006f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d8387800f6094a003d8305800f608ea003d823b800f60832003d820b800f600c2003d8373800f60e8a003d8375800f60e9e003d837a800f60df6003d837f800f61162) (ReplayFast.packedGroup 0 0xf60882))))))
def a20 : List (Nat × Nat) := [(4,0xe203fc1c00cd05c02b813a08003e81e80e206e030013806002c010007c02000f), (11,0x1c40a0838019a0b805702000fc07d03881bc0c004101700b003e00f), (18,0x3880e006682e015c09c04001f80fa07103000c003e00f), (23,0x3880e006682e015c08003f01f40f607103000c003e00f), (25,0x71023c0e006682e015c09d048818009e041017008003e01a), (27,0x3ab1c0c3880ff06682b415409a04601a80c802c), (30,0xe581c409b04a02300e006682e015c09804882300e2064030010406002e016008003e016)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2382b082002003b053f000ec00740ccd00158003800560e1e001582638005600120015826280056005e001582618005606aa001583078005608ea0015823b8005608320015820b8005600c200158373800560e8a00158375800560e9e0015837a800560df60015837f8005611620015839e80056097e00158260800560e2a00158384800560002001582b1800560e1a0015807a800560e1600158345800560ade0015807f80056039a001580d9800560216001581d78005601d60015801180056002a002d81cb800b60636002d8010800b6078e002d80bd800b606c6002d81e7800b60c7a002d845a800b611e2002d80db82002002b070f000ac1c34002b00ed000ac03ac002b03a7000ac001c002b04c7000ac0024002b04c5000ac00bc002b04c3000ac0d54002b04bf000ac11d4002b0417000ac1c24002b0001000ac158c002b00f5000ac1c2c002b068b000ac15bc002b00ff000ac0734002b010b000ac041c002b0105000ac1174002b00150016c1ff4005b002d0025c00c4009706970025c011c009700e10025c0094009701df0025c1e1c009706c70025c1b1400b50025823a80096082e002581d38009608ba002583fe800960eee0025826180096097e002583f78009603c6002580b0800960d22002582b0820020047070f0011c1c34004700ed0011c03ac004703a70011c001c004704c70011c0024004704c50011c00bc004703550011c183c004704bf0011c11d4004704170011c1c24004700010011c158c004700f50011c1c2c0047068b0011c15bc004700ff0011c07340047010f0011c042c004701070011c0f24004705c90011c005c004700250011c11740047031b0011c012c004703f10011c1f8c004700230026c1fbc009b05b90026c16fc009b08010026c157c009b03cf0026c02dc009b03c701b14012e098a004b818d8012e0b92004b81e48012e0e1e004b83868012e01da004b82638012e005e004b82618012e0c1e004b825f8012e08ea004b83848012e0ac6004b82ab8012e01ea004b811c8012e0066004b80c28012e0882004b80218012e029a004b802a8012e07a2004b83678019a004b070f0012c1c34004b00ed0012c03ac004b03a70012c001c004b04c70012c0024004b04c50012c0d54004b04bf0012c11d4004b04170012c1c24004b00010012c158c004b00f50012c1c2c004b068b0012c15bc004b00ff0012c043c004b010b0012c041c004b00150012c1ff4004b00290012c00b40049002f81aa800be06ea0818800ac1c24002b0001000ac158c002b070d000ac15bc002b00f5000ac1c2c002b068b000ac03fc002b0107000ac042c002b010f000ac001c002b0417000ac11d4002b04bf000ac131c002b070f000ac0024002b04c5000ac0d54002b007b000ac0144002b03a7000ac03ac002b07fd000ac0414002b07e1000ac0054005f001b0017c0094005f060f0017c0b24005f04c10017c11dc005f01b30017c0ebc005f05570017c0f2c005f04bd0017c003c005f08030017c149c005f05250017c005c005f03750017c0da4005f00790017c038c005f066f0017c1adc005f04c30017c06dc005f05a50017c056c005f03bf0017c0574005f079d0017c05ec0fe500258387800960e1a0025807580096074e002581e4800960b920025800b800960fde002580c68003a002f070f000bc1c2c002f02c9000bc1c24002f070d000bc155c002f00f5000bc149c002f0525000bc038c002f066f000bc0f44002f03bd01b54003e0712000f83b5800d2001303890004c001c001304c70004c11d4001304770004c1064001304170004c0184001306e70004c1d14001306eb0004c1d3c001306f50004c1bec001306ff0004c22c40013073d0004c1414001304bf0004c1304001307150004c1c24001300010004c158c0013070d0004c03d40013070b0004c1a2c0013056f0004c03fc001302010004c06cc0013070f0004c0f2c0013000f0004c12940013060b0004c005c001300250004c08f40013002f0004c02ec001300090025c0e2c009700810025c00a40097004b0026c1874009b061f0026c0cdc009b05fd0026c04f4009b02850026c09ec009b02950026c133c009b04bb0026c04cc009b01a30026c19b4009b01790026c058c009b071f03994012e000e004b825e8012e047a004b83878012e0c16004b81eb8012e0e16004b82638012e0592004b823a8012e08ee004b820c8012e082e004b80308012e0dce004b83a28012e0dd6004b83a78012e0dea004b837d8012e0dfe004b84588012e0e7a004b825f8012e0982004b838a8012e0e12004b80008012e0ac6004b83868012e01ea004b83458012e0ade004b807f8012e0402004b80d98012e020e004b81cc8012e0796004b83978012e0d6e004b848e8012e0e3e004b83158012e11ca004b80bc8012e10e6004b81a28012e06f2004b80d18012e034a004b81e78012e0ba6004b81d88012e0242004b81e18012e0976004b81a78012e05ba004b81888012e120e04408004c001c001304a50004c08f40013070f0004c182c001304770004c1c24001300010004c158c0013070d0004c03d40013070b0004c1a2c0013056f0004c03fc001301110004c0fc4001300090025c01fc0097005f0025c1104009706af0025c17a4009701850025c0e94009701270025c0e04009705fb0025c089c009702210025c0bcc050d000980038002607e200098386800260002000982b7800260e12000982b18002601ea00098385800260d160009807f8002604020009805d80026094a0009811e800260e1e000983058002608ea0009823b8002608320009820b8002600c200098373800260e8a00098375800260e9e0009837a800260df60009837f8002611620009839e80026097e00098260800260e2a000980d980026021e0009808480026020e00098081800260796000980048012e0066004b81ca8012e01d2004b80348012e031e004b801e8012e006e004b81e28012e02f2004b83ae8012e024a01a2801bc1c3c006f00370025c09f40e3d) (ReplayFast.packedGroup 3 0x2d000dc003c0037001b0025c1a340097055d0025c1584009700b30025c1fa4009701b70025c05841001002d8384800b60e1a002d82ab800b601ea002d8293800b60a4a002d800b800b601c6002d819d800b6067a002d80db800b60e3e07328011c1c34004700510011c130c004704c70011c11d4004704770011c1064004704170011c0184004706e70011c1d14004706eb0011c1d3c004706f50011c1bec004706ff0011c22c40047073d0011c12fc004704c10011c1c540047056f0011c1c24004705630011c03d40047070b0011c0f24004700170011c008c005b003f0016c1a5c005b00e103674008e08ea0023820b8008e0eea002381e48008e001e002380cb8008e0d1a002382dc8008e0b7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70b000dc1a2c003700ff000dc041400370051000dc0074003703a7000dc130c003704c7000dc11d400370477000dc106400370417000dc0184003706e7000dc1d14003706eb000dc1d3c003706f5000dc1bec003706ff000dc22c40037073d000dc1414003704bf000dc130400370715000dc07340037010f000dc042c00370107000dc12f40037) (ReplayFast.packedGroup 0 0xdc1c340037056f000dc1c2400370563000dc03d40037))))
def a21 : List (Nat × Nat) := [(4,0x1c407003341700ae04001f80fa07103000c003e00f), (7,0x4e0170088024010007802800c004), (10,0x7101c00cd05c02b810007e03d81c40c0030016808003e00f), (11,0x1c409b04781fe0fa07701f807002000f806801e007), (13,0xe203e81f00e005702000fc071035018009c04101800b805a02000f807401e00a), (14,0x47007802d0100074034005), (17,0x7102f013608f03e81f00e005702000fc07103781a80c004101700b404001f00e803c014004), (18,0x17809604701f40f807002b813808003f01f00f607603881a80c003c01c00c005c02d0150080014006), (22,0x75638b871026c11e07f83e819e07e03c81a807002000f806801e007), (23,0x1fe0fd07c833417607c), (27,0x3ab1cb4e061c407f833415a09a04601a80c802c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1583a7800560dea0015837d800560dfe00158458800560e7a0015828280056097e00158260800560e2a00158386800560e16001581e58005607920015835b8005606760015819e800560346001580d2800560242001581e18005609760015800a800660ba6001980b08006610e60019838f81cca002b04c3000ac0cfc002b0639000ac0c44069d0009800380026098e00098000800260e1e0009838680026001200158262800560c1e001581aa8005600320015800a80086094a0021819c800860042002981ca800a600a20029822e800a6047a0029818d800a604ba0029830380d8a004300070010c0024004304c50010c00040043070f0010c183c004300190010c0054004304a50010c0ce4004304c70010c00bc004304c30010c0d54004304190010c1304004304770010c1c24004305630010c1c34004300f50010c1c2c0043068b0010c15bc004300ff0010c0734004301090010c041c004301050010c17fc0043001b0010c04bc004304bd0010c00a4004306970010c0fc4004300dd0010c03840043023b0010c054c00430849024a4006e098a001b819c8006e0c7a001b82fe8006e06c6001b83048006e0776001b818d8006e071e001b802d811720033039b000cc01fc00330081000cc01ec00330441000cc0fc40033045d000cc17a400330239000cc0c6c04b5001581d3800560e1e0015800380056098e0015800480056098a001580178005606aa00158307800560712001583858005605920015823a8005608ee0015820c80056082e00158030800560dce001583a2800560dd6001583a7800560dea0015837d800560dfe00158458800560e7a0015825f8005609820015838a800560e1200158000800560ac6001583868005601ea00158345800560ade0015807f80056039a001580d980056021e0015808580056075e001582ab800560bfe001581cc80056002a0019800d8006608ba0019818d800660032002181ca8008601d20021803480086058a00218011800860042004b801f800c607920031822e800c6098e0031825f800c6083200318260800c608ee0031823a800c6097a00318016800c6078a00318140800c6046a00318177800c604ba0031812f800c60bda003182f4800c60d6200318135800c6060e02fe8010c1314004304750010c11dc004304190010c105c004300610010c1b9c004307450010c1bac0043074f0010c1bd4004306fb0010c1bfc004308b10010c1cf4004304bf0010c1304004307150010c0084006300470018c0f1c006308b50018c18f406c5002d802a8019a004703a70011c154c0047017f005b40066000e00198000800660e1e00198263800660012001982628006606aa0019801780066002a0019800d8006608ba00198384800660ac6001983868006601ea00198385800660d16001982b78006601fe00198083800660032002380148008e006603f0800cc1c3400330015000cc1c2400330001000cc158c003300f5000cc1c2c0033068b000cc15bc003300ff000cc0444003306af000cc0294003300a7000cc001c00330009000cc13140033070f000cc131c00330355000cc00bc0033001b000cc11740033031b000cc0e9c003304c3000cc183c00330475000cc11dc00330419000cc105c00330061000cc1b9c00330745000cc1bac0033074f000cc1bd4003306fb000cc1bfc003308b1000cc1cf400330505000cc12fc003304c1000cc1c54003301cd000cc06cc0033010f000cc042c00330107000cc155c003304bd000cc00b400330023000cc00c400330047000cc215400330043000cc0064009700b30025c0f1c009708b50025c18f406c5004782618011e098a004781e58011e036e004780b08011e034a004784008011e078e004781e780d8a008703cb0021c1e9c008707e90021c059c0349003583b7800d6039a003580d9800d60e1600358384800d6079600358023800d601ba00358070800d60d9e003583d3800d60782003580b0800d60342003583ad800d60266003581d4815ea006304c50018c0c6c006303890018c11d4006304170018c06cc006303af0018c0f2c006303f10018c003c006300350018c08e4006305510018c04ec006301850018c1fcc006304410018c0f1c0063053b0018c0d8c006303cf03a94008e0e12002380008008e0ac6002383868008e01ea002383858008e0d16002382b78008e01fe002380838008e021e002380038008e097e002382608008e0e2a0023823a8008e08ee0023820c8008e082e002380308008e0dce002383a28008e0dd6002383a78008e0dea0023837d8008e0dfe002384588008e0e7a002382828008e098e002383878008e0012002382628008e06aa002380178008e09860023800a8008e0222002383578008e014e0023825e8008e005a002380528008e00360023822e8008e0636002381d38008e0c1e002380e68008e0366002380858008e0aae00238011800c60716003180188010e0032004382a88010e0166004380bf8010e033a004380338010e0d420043833480152006303c90018c130c0063070f0018c131c006304c50018c0d540063060f0018c11d4006304170018c1c240063070d0018c155c006300f50018c0f2c006307710018c1dd4006301970018c16e4006305bf0018c1704006300550018c220c006308010018c01e4006300430018c0edc006303cf0018c1654006301430018c0d8c006301330018c0f1c033d002381e48008e0712002383848008e0e1a002382ab8008e01ea002381f88008e006a0023811c8008e0332002380c28008e032e002382208008e00860054800dc0e9c003704c3000dc12fc00370475000dc105c00370709000dc158c0037070d000dc03d40037070b000dc1a2c0037056f000dc03fc003701cd000dc06cc00370111000dc043c00370107000dc0414003703cb000dc014400370875000dc1abc003700a7000dc007400370023000dc006c006300310025c1a5c009700dd0025c0384009706cf0025c1e9c009703c10025c0584009701a10025c04a40eb5) (ReplayFast.packedGroup 1 0xcc16840f010015823a8005608ee0015820c80056082e00158030800560dce001583a2800560dd6))
def a22 : List (Nat × Nat) := [(4,0xe2038019a0b805702000fc07103000c003e00f), (10,0x38817c0b803fc1de0e006782e015c09904001f40e206c03000f006002e), (12,0x57c0e405f02e81580a8012), (13,0x8e03e81ca0e006682f01700b205702b40f806001e00b804001a), (17,0x4b00e206501e00c005a02a), (22,0x26c07e03901bc0d406402700f807003701900b8044016), (24,0x26c0e006e03341800bc05702b015609e04d02380fc06f032018009c03e01c00dc06402e0150080038016), (26,0xe205041f008003c81c80e206e0350138070030011007c02e012008802800c004), (33,0x5c010007903901c40dc06a03300c005a022009002800c004), (35,0x2f017007d03e01c00dc05e02b810007c03881b80ce06001c00dc06002e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1183 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 61, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1183 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<125) : outRef i%2≠0 → outRef i/2<1183 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<125 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<125 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<125 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<125 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<125 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<125 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<125 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<125 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<125 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<125 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<125 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<125 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<125 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<125 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<125 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<125 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<125 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<125 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 31, newAt (1152+i.val)<125 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1183) : newAt i<125 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6333 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 61, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6333 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<125) : outRef i%2=0 → outRef i/2<6333 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.H1 := by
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
