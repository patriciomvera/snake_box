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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x103c83d10646e45edd7a05e0c24f099c25c094c2ad0a942a60aad79f5e081e814cc1fe08ac74e071074704c452804dc55e16e010b16a812404981de04b815c08700b50adc10006e029c08c003d08bc089088c21f021808506c41ae06b01ab001400602c016101f807c01ec0f403c40f0 else 0x60558085ff57ca5ef17a51d60b971d4d8075ff17c95eed7a4160c5c42ab05bd1704aa95fed7e45f217ba5e8d78609e8a780a0027d0af82c12a882bb5f8d7c75ee5785291420808102365f65775063c1d02e381ce2e281cc2e1d7c65e1014228f414503581162a981142a7ca9c10806ea) else (if page < 3 then 0x2d74fec46a185e61310592504944251893f1ffc8524134850413d7573eb467f1c047041c197690e9043c3f6c43e411d80c0a402c73e39000607d80b600178b412c20c3d3020e08482110900f6508fc23d3ff0fe23e200aa3d9c0a53d6981e60598095ff97e75f2d7bd5e9978933d492f else (if page < 4 then 0x606d80f60117ec5f457c35ead78f3790de2377cdde444911344550f13710dc6370cdc5371d82c608981a60398035fad7d05f097aa5e38d063410d0133fd0cb43310ce46ecce933c4ced46accef427d1cf6104be6313cc564158c51414919a3151054473584d2bf8b5f3fb8b5b3fa9197 else 0xfc83f30fd533f4ec42144f0d3b84ed13b24b6137f4df937b4de93654d6d34b4d193594d313484d1d2cd4b313004bf582f3a8ce9c3a6d14b453114e47c1885620985560b9824607181060157ed5f497c45eb17903a18e823a04e8044dd8734468e633994e673990e6639a188160b5823))) else (if page < 7 then (if page < 6 then 0x3c555fc57ed4d539c4e6b39d0e6d39cd4943730dcf3738dd23744d093430d0b50b543150a958a3098c3730a15664f1d3cb2df139b56953972d04b3b2cf8b3d4d755754c8497a25f897d25f141950794b9505482920c882d20ac82c4ef5488536d38e1b286da1b306ce4d485a25271315 else 0x4aa92a94a9d2a64a4528d4a397035ce574a5895621589925a49652565cb15ff5805605581160647991dc47615c457196b357216b647191b0566959856791a35af96c044ad4fd54014fa5ab550253ed6af533d689534d0f2437943c50fd6c241fd6704104fcd4cad6744c9d66a3c3cf1b) else (if page < 8 then 0xf243bf0ed43aa0e6c36f0d7c34e0f4833b0c502fd0f402e436e12b04a55267497924548ed23148851f347951d3470d1af468115144f111843bd0d1415d00d3e68df4315cb9c2d80ab129b4a3a26789491d74708172856d11042d5090c1d8061812002bd2b64acd2b24ac564b5931749 else (if page < 9 then 0x3ed4ee62810caf278cc022758b212720804200c80220047f61fb47e11f547aa1e6c78a202077b1aa46a81a986ac1a8868c1a0c6701914636188860d178116c14491691445165143d15f1451062141102013f4fb413d8ee513b4cae1334c0113004b2289880612484810f3c3cc0f2c3d3 else 0x459d15c418105e417501f407901d408901c4038fb33ec8fb13ebcfa53e74ee43b8cee23b9cee13b48ec93afccad32b0caa32c0ca83268c8831f0c002ffcbfe300cbfc2fc0be32f68bcd2e8cb202c7cb1d2c88b1b2c40b082bc4aca2ae916e289516a2891166288ca27418ca1b4084a14)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x43a10e406480d9396484c3118e5736d46f82d44db215b0a6c1594df2159ca6734e40a429940a229840a1297c9ce27009bd0258564025055f024c55d122047511d01ba06c01a9043c10203f80ef0228087020808001dc4a9020d8e963998e263758d8634d168459116345bd15e45ad15d else 0x585d48c55a560f57c15674ba95634ba5561553d54d55314894b89485520d454513d44e4e253804df530a517530643a90ed46790ec467523948ad22648951d02e651ce2ab91a9469ca6a3dc8a3028a91d146a8a2846711994655009449112043f0f9443dc56a439cf6d439450d14310fa) else (if page < 13 then 0x1b40a793784cfb0828d00083c19633e149525412bc2d90e84475d6e05c796df5c757455d0d7305cb95855c7d71b5c5954a556d7335c957225c717195c556fa53ad6f652c54b05b894905b5d44b51e56fd5ba96e551cd6de5b696d658754f756f561c57e94c8564d5f951f149155b948a else (if page < 14 then 0x63118c062fd8b762d826e52d45351b8452714c4cfa24dd627378cb6602f4ddb1110ddc076d33a4e9d549588c7404a90a7b5128728503413d15bc12304d127b2d0041f253c5731c5025f51e8dbe15f556f0370a4630a84351a90619495483715d8d022c786d44a705d307a46d14a21286 else 0x2dc0b6f2dcca87292ca4a2948a4f01b054a152c5431508540151853f0688cd32d08f1c26e49b84549119460118143c10f543d908a20e118a46891a44699192464511d44710e1438104347291c9472d25c488d2245864e5357dcdae4ab9294639d8e363718d763518ce63358ca63258c5))) else (if page < 17 then (if page < 16 then 0x31ac57803152970de83cd0c1809a0058b610260a44530c0902eb438a07f01f707e41e14ced54607654454bd131d1b1c27f05212c31c486f142a92e625846f01b88dda54215094ddc058116001d26d89b226c49b026b89a4006c46b11a4468118800e00b802c00ac02a00a40250078b79 else 0x2485373954cf702f80c002fc278031c0c41dc424a09b42440930a701c940c60324b5a1850b480978a75160058118c0a7103340c2030400a256008d004053903209bf004d05c4a60a7309a4a720a2071f4a6425a1ed0f060a040380aa003709880fa19bcc401440dc1003c1dc07d81f2) else (if page < 18 then 0x4cf4b474e9925316252a10de424b4ea0282033064e249c28646e8407103440e45b4c250984fb00a0c256096c257096026a37542550a1425430102870a100970f2844645846a7092469f1ab4c3b109cb4b50b024729e98d933584452cf1189267d1031854f070f3892515fca740700f04 else (if page < 19 then 0x4b193a42684c2c1ba13324a5836809442eb0acc2b41ba4bac4e943be0ac4cf22498c24341472a49a49ea02ec331268cae0032845a201c0c32fe4e851c2d05a24b847349b871d0bb040b05183d13c14ea216342593108cf349a0b62310458b0a302740a68a7c29bc27956f8cec09bc978 else 0x18ea31642b81c5457715f8b633160017003409b03392830024c0615f070e426c0b71b8c92802f0c1a2ce857b)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x176034441a0816003e00fc3d100f50ef8005437800eb02a601840338135005204e403a85ae0ad415a028b051200de02540198049002e008c08c80f709d41388270005b099012e808684a2004a00040b08041011e008403680b106340a38146026a03fc06500bc017402e4024409b00a901000854009002d else 0x2825d7001a975800b202b4b6516c62ce858c0ae00073006e036c9ea1378268c4d009380005009a00ec018800d004e0144001807f00f204dc8470085201c40280c5815f1ca8390871d009d1c2c37706e90dc600c603a46a3013f025e00740448b1e16382c6858b0b1415f800ac47308b411242240025808d) else (if page < 3 then 0x36001d18d05b94588026403d80bf426c024d05f00b300ee02d505a006501ce021d0191e0a00d2017cea200093a14006402e9c9e013e004c02b803900d66828055800f00226798cf200ff014a002c03e8047008602040279884310461e0029807130d861a8c3100af30b0612005c9834008a5fc8bd70143 else 0x16e025c05080a7007a02f53a527484db899912c601314a58941802aa3de))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x19009502e406302cc02d01d008c009c011027c0ab00c40b0014c03202a80a5007007b02840c10234066024406b01040240250083024c01400e80cb01a80a001cc07d00940690340000011802f019c017008801200ec04e02fc0a6008c036028809b027006802580a802f806c0194016 else 0x2600d003400d0008003803400d003400d000d005202bc0d003400d003400d001c80d003400d0034003e03400d003400d003400d003400d002e00ca00fc085033c0b202d0010022007a0274004033009703400cd028c05803400ba033802602d8006004c040034004d02b80600340092) else (if page < 3 then 0x3400d003400d003400d003400d003400d003400d003400d0034001501700d003400d003400d000cc0d003400d003400d003400d0020007f01400d0034002e018803003400c4013c0d003400d003400d003400d003400d0034002103400d003400d0034001903400d003400d003400d0 else (if page < 4 then 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d001740d003400d003400d0 else 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0034000203400d003400d003400d003400d003400d0))) else (if page < 7 then (if page < 6 then 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0 else 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0) else (if page < 8 then 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0 else (if page < 9 then 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0 else 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0 else 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400bc03400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0) else (if page < 13 then 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0 else (if page < 14 then 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0 else 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0))) else (if page < 17 then (if page < 16 then 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0 else 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0) else (if page < 18 then 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0 else (if page < 19 then 0x3400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0 else 0xd003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d003400d0)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x2100f80640230404201f00ec201f00e8046100f80740331f08ec7c2331f088c7813c03e010007c03401600747813c05e01f008003e01a00747813c05e01f008003e01600747813c05e01f007c0340160075f00f806c01ff00d805c01f0807c02e00f8403e01b007c742331d088c7013803c010007403401400647013805c01e008003a01a00a47013805c01e008003a01a0065d00e805401b6c07601f00df601f00d802fb00f80740371804c00e004001900b00500111804c016007002000c80580291804c016007002000c80580116404201900ad701b807c02fb807c02e007dc03e01900bc40120030010004401c00c004440120050018004401c00c004440120050018008002200e006440120050018008002200e0045100880340134402200f006c3811c04e017004001e00a0034f017807c01f7807c01e007bc03e00f005de01f008803ee813403a00d86023009801c00800340140049a02d00e80366807401a0059a02d00880366807402200d9a0110068016d008803400b3405a00d005da01d006802e6804401a00bb402200d005c20110048014004001200600242011004801400600120060024201100480140060020009003520190088026900c802400b24022009002d20110048016900c802400f48044012007c8044012007,0xef20ec50e970e6a0e3d0e270e110dfb0d970d330ccf0c6b0c3d0c110be40bb70ba10b8b0b270ac30a5f0a310a0309d609a9094508e1087d084f082107f407c7076306ff069b0637060905db05770549051c04ef04c204940430040203d403a60378034a031d02ef02c2029402670203019f013b010e00e100b300860059002c0000) else (0x9d84de7612f9d84b67611f9d847676119bb03d80ec0377607b01d80aeec07602b00dcdc25f37096cdc23f3708ecdc2333603b00f8070037019009802d6e07701b805edc0ee037013db80dc04e017b701c80dc02f6e03901b809e5e12d9784a65e11f9784765e1199784465c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003b780bc04e00fde02f015803f780bc056027bc056027007cb42532d08fcb423b2d088cb015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00c005a0240066d01680ac01b2b093cac21f2a05501a805c02c0158088015ac07602b005eb01d80bc057d80bc05600bd603b01680afb01680ac017d80bc05a02b94847e521119402a007003001480980480089402a00d003801800a404c0249402a00d003801800a40480089302980cc02e014009c044006ce037013801f380dc05e027dc05e027003e701b80a404fb80bc0520278202100f80460808403e019,0xbe80bd20bbc0ba60b900b7a0b640b350b060ad70ac10aab0a950a7f0a690a0509d609a709780949091a090408ee08d808c208ac0896083207ce076a070606d806aa067c064f06390623060d05f70593052f04cb049d04870471040d03df03b103840356032902fc02e602d0026c020801a40140011200e400b70089005c002e0000)) else (if page < 3 then (0x71034819c053c40d2067024f903881a40cf5f0a8d7c2975e06f01f80c005f02d015809dfc0be04f00fff02f815c03ffc0be05b00fdf02d813c03f5c06e01f00c005d02d0150039f40ba04d00efd02e815409b740b604d00efd02e816c09b59084d601b007803001640ac0540245601b006002c81580a804800c7902c8124033e40b205500cf902c815c03351086d401a00600288138098048008710288134023c40a204d024f1028813c023c40a204f026d3c25f4e06701b80a004f025011801d4409e047007df028813c08f7c0a204f025d342774d097d3425b4d088f1036814409b4c03601700a004d02501100194c06601b00b805002681280894c06601b00a004d02501100194c06601b00b805002681280194c06601b00b80500268110019740a204d006dd028813408bb409a04b006d1026812c01b740a204d025f10348144093640a2049023e5026811400b940aa04d022cd024811400b9409a049022d042774109bd0425f41096d042534108fd0423b4108cd0422340060020008203e01e00e0061f80ec06e01f,0xc570c290bfb0bcd0bb70ba10b3d0b0f0ae10ab30a850a2109f309c509970969095308ef088b085d082f080107eb07870759072b06fd06cf06b90655062705f905cb05b5059f05890573054504e1047d041903b50351032302f502c70299026b023d020f01e101b3018501570141012b011500ff00e900d300bd00a70091002d0000) else (if page < 4 then (0x2f2137bc84bef212dbc84a6f211fbc8476f2119bc8446f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3c81d40d2059f20770348167c81dc0ea059bb03d80fc07803b81c80cc056fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037fe07903b80dee2141b884eee2137b884bee212db884a6e211fb88476e2119b88446e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3881b40d2051e206f0348147881bc0da051e206f03681a7881bc09e02ffe07103780bf881bc0ce02ffe071037819f881bc0d602fe206f035813ff81c40de06bb6851ed80ec03e01b40d406402600b3881b409a02dfa07103680b7e81c40da04de206d03280b7881b40ca04dfa0710368197881b40d602de206d0358137e81c40da06bb4852ed00e803c01a40cc06402400a3c81c40d2029f20710348127881a40ca029e20690328127c81c40d2065,0xbf20bdc0bc60bb00b9a0b840b6e0b580b420ade0a7a0a1609b209840956092808c408960868083a080c07de07c807b2079c07860770075a0744072e07180702069e063a05d605720544051604e804ba048c045e0430040203d403a60378036202fe02d002a202740246021801ea01bc018e0160014a00e600b8008a005c002e0000) else (0x68028012208e0460220021a00b004882381180880086802c014009104702200214209104682268413a091046e6027012008d04502100199a0ad04e82373415a091046e6827412208dad04e824411b5a09104682173413a08d045d6827411a08bad04882341173a091046822fa41920a9044ec8324132089b1054824411342099048822724152099044e482a4122089c904c8244113520990488226a4122089042cc8244112085a904c822410f52091044821efe141bf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe077037817ff81ec0de05ffe07b03b817ff81ec0ee06fbe85e6fa171be8536fa141be84eefa137be84befa12dbe84a6fa11fbe8476fa119be8446f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3e81ec0da05dbd857ef40fa03f01f00f6072035016bd81ac0b603bfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfe07d03d80eef2171bc8506f213b,0xc370be10b8b0b350b060ad70a810a520a2309f409c5099609670938090908da08ab087c084d081e07ef07c0079107620733070406d506a60690062c05c805640536050804da04ac04960480046a0454043e0428041203fc03e603d003ba03a4038e032a02c6026201fe01d001ba0156012800fa00cc009e00700042002c00160000)))) else (if page < 7 then (if page < 6 then (0x10006082f81780b80500103fc17e0bb05be082fc1760b7fa05f02f01760b2055026bec1760ab01ddd82ac13603bfb05f82ec0777e0bb04d80efec17a0bb01dfb02f81700b7059029812dee0b704b80dfdc16e0a701bdf82dc14e037f705c82dc06f7e0b905b80dfc01620ae05602a0120030f006002c415c0ac04800c3c01800b105702a0120030c105882a4123820b10568246c415a0a9048e082c415a0a9bc05802b41540a404600b3b01780b005682a814802cec05e02b41540a404600b3b41620ad052d882b414a08ded05682ac11bd40ae05602ac14408a0157582ec15608beb05d82b4157760ad055822fa01700b00548298148028e805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a2c41520a5044f382dc1520a7b7054829c10fc00a104f027013009001070030014209e04e0260041c00c0050827813809001070030014209e04c0240041820a104c82470414209d048e0828413a099a104e8264123780a004e826812808c00e6e02f014009d04d0250039b80bc050027413408c00e6e02f013a09a04a0230039b80bc050027412808c00e6e827412a08ddd050827412bb60bb04e826eec13a09b045dc028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412808800c50826412a089d604f026012e092043005b5c16e09904bdb826412e087,0x10050fae0f7f0f500efa0ecb0e9c0e6d0e3e0e0f0db90d8a0d5b0d2c0cfd0cce0c780c220bcc0b9d0b6e0b3f0b100aba0a640a0e09df09b00981092b08fc08cd089e084807f2079c0746071706e806b90663060d05b705610532050304d404a5044f03f903a3034d02f702c80299026a023b01e5018f013900e300b4005e002f0000) else (0x8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fd0007e83e81e80ec05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f90107e83b41bb0107e83ec1db0107f83f41f7fe0fb07582eff41f60db05dff83f41f60bb8003e41ec0f407402e00f10007c83d81e80d805c01e3e41ec0f407403601700788083e41ea0e9f7073835c16ffe0f706b82dffc1ee0e705bfc83dc1ce0b7ff07c83dc16fe00ef075039819c0ae0377e03c01da0ea07203300d9e00ed07503901980ac0367e83b419a0adfd076839415bfa0ed0728337f41da0eb056fe83b41d60cdfa07703b01d60ca05501abc01d20e60720320150068f90748324153d20e706482a7e41d20e7054fb03b81d00e706302980cdfe0df06b833ffc1be0db067f003741b40d406602700b9fa0dd0668277f41ba0d504eee835419a09dfd06e835419bfa0dd06d8277741b60cd04efe83741b60cdf906c8324133f20d906a8327e41b20d704cfb03781b00d706302580ade80dc06c035418809402a68833c192091d10678334123fe0ef06f833fb81a00cf065031811c04edf067832c18fd80dc068033419408c0266c03401920c60620220091ce0cf063821f9c1ae0cf063e7832418e087e7067832418f820be05e02e01600a00204001820be05e02e0160040,0xf740f1d0ec60e6f0e190dc20d6c0d150ce50cb50c850c560c270bf80ba10b4a0af40ac40a950a660a370a0809d90983092d08d708a80879084a081b07ec07960740071106e206b3065d062e05ff05a9057a054b051c04ed04be048f04600431040203d3037d032702f802c9029a0244021501bf0169013a010b00dc00ad00570000)) else (if page < 8 then (0xe004801cc0c0010e006702400c004e0087003301200600260043801900900300120021c00c00480180080010e005702400c002e0087002b012006001600438015009003000a0021c00a30480180021c0090030008c021c009c0480180038010e004c02400c001800870024c1200600087002400c00130086282ec16e04501d80dffc0fffa07dfb03dfc81e7dc0efea075f3039f881c7bc0dfda06deb035f481a79c0cfca065df02fee8177640b3aa055d1028e681372c0978e047b901cd680b6ac05752029a7013d280968c047420219f00fcd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083f81f80f807803801010107f03f01e00e00600202020fe07c03c01c00c00404041f80f807803801800808083fc1f20c18083fc1fa0c18083fc1fa0f9,0x964092808df0896084d080407bb0772072906ed06b10668061f05e305a7055e05490534051f050a04f504e004cb04b604a1048c04770462044d04380423040e03f903e403cf03ba03a50390037b03660351033c0327031202fd02e802d302be02a90294027f026a02550240022b0216020101ec0195013e00e70090006000300000) else (if page < 9 then (0xe0064028c0c0048e0060028c0c0040e00600180080023e0057028c0c002ee0057018005c023e0056028c0c002ce00560180058023e0054028c0c0028e00540180050023fe07002700fc06000e7e038013807c0300073e01c009c03c0180039c009c0398180039c00ce04e018009c01ce006602700c004c00e70032013806002400738018009c0300100039c00ae04e018005c01ce005602700c002c00e7002a013806001400738014609c0300073801380600118073f81c009803f0180031f80e004c01f00c0018f807002600f006000c79838013006000c7002600e606000c7003301300600260063801900980300120031c00c004c0180080018e005702600c002e00c7002b013006001600638015009803000a0031c0098030008c031c009c04c0180038018fe070024c0fc060fe07001f80c0013fc070024c0f8060fc07001f00c0013f8070024c0f0060f807001e00c0013e004981cc0c1e60e0030004f8019c093030013b8019c060027004f80198093030013380198060026004f80190093030012380190060024004f80180093030010380180060020004f8015c09303000bb8015c060017004f8015809303000b380158060016004f80150060014004f80126060011f0027012606000e7002700c001c009f002600c0018009ff038012007e0300043f01c009003e0180021f00e004801e00c0010f307002400c0010,0x10040fc80f8c0f500f140ed80e9c0e600e240de80d9f0d560d0d0cd10c880c3f0bf60bad0b640b1b0ad20a960a5a0a1109c8097f0943090708be0875082c07e3079a0751071506cc06900654061805dc05a005640535050604ca048e0452041603da039e0362032602ea02ae0272023601fa01cb018f0153011700ce0085003c0000) else (0x3e01e60e003c0183e01c00780398183f01c00ce03e018009df00e006701e00c004ee006701cc0c004efe07003300fc0600267e038019807c0300133e01c00cc03c0180099e60e00660180099c00cc0398180099c00ce066018009c04cfe07003200fc0600247e038019007c0300123e01c00c803c0180091c00c80398180091c00ce064018009c048e006603200c004c0247f038018007e0300103f01c00c003e0180081f00e006001e00c0040f307003000c0040e006001cc0c0040e006703000c004e0207003301800600260103801900c00300120081fc0e005701f80c002efc07002b80f80600177c038015c07803000bbcc1c00ae03000bb8015c07303000bb8019c0ae030013805dc00c8057018009002ee006002b80c00400177f038015807e03000b3f01c00ac03e0180059f00e005601e00c002cf307002b00c002ce005601cc0c002ce006702b00c004e01670033015806002600b3801900ac0300120059c00c0056018008002ce005702b00c002e0167f038015007e03000a3f01c00a803e0180051f00e005401e00c0028f307002a00c0028e005401cc0c0028e006702a00c004e01470033015006002600a3801800a80300100051c00ae054018005c028e005602a00c002c0147f038014607e0307f03800fc060011fe038014607c0307e03800f8060011fc03801460780307c03800f0060011f983800c0023e0067028c0c004ee0067018009c023e0066028c0c004ce00660180098023,0x10ee10b21076102d0fe40fa80f5f0f160ecd0e910e550e0c0dc30d7a0d310cf50cac0c630c1a0bd10b880b4c0b100ac70a7e0a3509ec09a3095a091e08e208990850080707be0775072c06f006b4066b062205d90590054704fe04b5046c043003f403ab0362031902d00287024b020f01d30197015b011f00f000b40078003c0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x2d8156b8156940ca02d013809804b00551818c056027012008e006fa03d01dfa03b00efa03b016c101e80efc80e406fc80dc033c80dc05304072037ea015ea0259402bd4073c80579012f6037019e50128017280b404b6809400b94052025a404a005b4052025ac0473808e5011d500a8016a807402bd00a8016a806402b900a8017a01900aec0277009d40275803c01758034017e00d005c700b801e7007801ee00f003f802400f2803400b500680162802400b2802400ba009002c6013b002f6a3abf40396f16381eec36cec2357e98342ff03f01c007e03e0183f81f00e003f01e00c1f80f807001f00f0060fe07983800fc060fe07001f80e6060fc07983800f8060fc07001f00e6060,0x85a0846083207db0784076307430723070206e106c106a10680066c065806450631061e060b05eb05ca05a905890568054805280515050204ef04ce04ad048e046d044e042f041d040b03f903d903b9039b037a035a033b031d02fd02de02bd029d027f026c025b0243022b021301fb01e301cb0182013900f000b40078003c0000) else (0xf505cdc8256e414b7a0b9bb05b82cf9415a0a5ad0528217941520a5a90528216b41520a5ab051d3828e94147aa09d04ace825410baa09904ace826412b3609397049ca824eac11e08bab046822e6c11a08b97047821e8c12716087ea06502afd03a8157e81d40cbe40ea055f2075032fd03c81d7d81cfb81cfa81cfd81bc0d7b40d602bf606d035e9033809fb81a40cfbc0d2067d2065012e903281179808f5808f981af5819f2808f981975819738197d816c097ec0be05bbe05d02df702f815ec815c08f7c0b2057b205500af502c8156c815408b740b2055b6013ae013b6057,0x70806f306de06c906b406920670064e062c060a05e805d305be05a90587056505430521050c04f704e204c0049e047c045a04450430040f03ee03cd03ac038b036a03560342032e030d02ec02cb02aa0289026802470226021201fe01ea01d601c201ae019a0186016501440123010200e100c0009f007e005d003c002800140000)) else (if page < 13 then (0x2e014009d04c82581100189701b807c03001780a804d7803c81d80e807102c00e2e007d03a81c40dc05d02800c29807102801340940440168032e008003881b00d00500185300d8050026812808800ca501bc0b404e025802ae008003881b80d804f02680c35814609e04c025ff810007f03d01b80bc04101f00f00700300105102481140860424bc1f80ac04001f40f406c01e00c005a02abe03f010007d03d01c40d206501e7e03c01d40e405e02c015a0aa05201b3f41ea0d5fd07a8397e41ea0d5f907a8397f41f20f5fb079fd83b41d7de0ed075f4839c14fde0e9073fa83b41cbda0e9072f903a81cc0e405179828fcc1d7e60e7eb073f98397ac1cbce0e5fb06f836f741b609bdf06e836f7c1ae097d906b825f7c1b20d7dd06a8257741b20d5f206d03581a8092f3049f9836fcc1afb60d7d5049f983576c1abae0d5fd05e82eef417609dbd05d82b70417a0bbf905c82dee416e099b905b82a7041720b7f405e02e01640a404a7a8257d414b4a095,0xb960b400ae90a920a2e09ca0973091c08d2086e0832079b075f06d4066305e605c405a20580055e053c0527050504e304c1049f047d045b041f040a03f503e003cb03b603a1038c036a03480326030402e202c0029e027c0240022b0216020101ec01d701c201ad0198017601540132011000ee00cc00aa0088003f002a00150000) else (if page < 14 then (0x31917defc1746fb173ed215f6be1556dc15c09e02f010406e030017808003e00edc06082741340998e02700b803c01d808003e01d00a47813c05e01f00dc04001f00d00663009802480e004001900b00527010007f02e0104070037018008003a01a00a5c01e008003881b00d004f01879832009004101d807ff41e60ec06e02f2f00f804001e40ec07103280e23e0b703c81d00e206e02c00f806e03001780ab901680ac02200e805402400a0035e01f008003c81d80ba05501c5e00f207603901c40c005a02b012007001d00c00540257807c02000f207402f815c07110038813405e0200088038019700b00548298148088dc05c827413408cff07903bc1c80cf0514001fa0fa07c8370177be09e04e026c12408a00d7f83f41dc0de06082f817607e9701c40ce03e01d80c005e02d0137f83c81be0d4067824a7407a01f00f007602a00d6c02dc132093048ca02300b705401a007003701800a40400190046002000f207602c010407c03c01c0080032016a804800e0060029013009004001100700300118009802080f807003001000740320160044001fa0f407582ec15a07ca804980a30016e0ae04f017808203e01e00dc05e02a010007c02340060020008203c01c00bc0411e02780f804001f00d005a3c05902b80f804001f00d4f02700b803e01e00dc04001f00e806803200eaa8093c105b810406f1e02f016c07c03b010007c02dea0e805802a414d4603301580900470034b00e206c01e00ec05e02d01276030415a0a904600b30010007103601a009a04101f00f007001180830413007e03c0180031d00d805c02dc1520a004c822006e02800c4001f20f607a0324170078fd06a82f014009d04d00723c05e01f008003e01a00b5c010007103701a00a003080830415007e03e0180051b00c105c027413208800c4001fe0fa07903b81a80cf05f02dc12407ee005c02b012c088030010005801c00c47007802000e806802800cc105c02741320960440062000fd07d03d01d80bb03e4001fa0fa07a037017607c,0x1742172a171216fa16e216ca164016041593152214be142713c3137a133e12da124211d3116f10bd10590ff50fac0f700f270edd0e870e240db30d6a0d130cd70c3f0ba80b110a870a300a0e095d08f908a2084b07b4079c076d070906cd0683061f05d6054c04f5046b041403be0367031002b9026301d8015b010400ae00570000) else (0x25e0ea03d01b80d806b02500aa5a0ea03d01b80d806b02500aa820ea03d01b80d806b02500aa820e603b01b80d0067023009a5a0e403a01b00d00650220092520e403a01b00d00650220092e20e403a01b00d00650220092820e403a01b00d00650220092100e804401e00e006402400a0030010005bc81d007803801900900297d03a00f007003201200525e07401e00e006402400a4b40e803c01c00c80480148f81d007803801900900294103a00f007003201200523a07401e00e006402400a50411404a015006801c00c005e342fb82b805d7e0b9e0a801465c3198300081740b4e0a20115ce2d28288045c58dd60e407001900c1c10db20e006d01800b5c50dd60e003070237683800c1bb0d820da06b01680adba8d820d602b6d836183580adab8d320ce0275a62be8270039cb8e060e607201980c9d00e2a0ea07301a80cdcb8e0a0e603372c38b83980cdcb8e0a0e403272c38183900c9bb0d860da02d6ea36083680b5b60d5e0d402a6c234c83500a9ab8d0a0cc02675639683a80d5d00e2e0ea03572f07501abb583e00f1da8e820f203975707901cb880bae200eb880b6e200dbb583f80fddac1f807ceac72fe58705dd46c3d80699d5c687d0c65dd0865bcb8635cb4633c685f9,0xe6a0e060da20d3e0cda0c760c120bae0b4a0ac00a690a1209bb0964090d08b6085f07fb07c9079707650733070106b506690637060505b905870555052304f104a50459042703f503c30391035f032d02fb02c9029702650233020e01e901b70192017c01660150013a011500f000d800c000a80090007800600048003000180000)))) else (if page < 17 then (if page < 16 then (0x17807c038015c08003b01d00d006001c00ba6c10107d03801bc0c105f02700e206f03000f806e03201780980380169602b00e407103781b007803001780b405402200e80480140068003fc1e40ee06f02f81780bb05c02dc1520a204c82480fd700a803c010007103701b00c004e02600c00210007d03e41c00cf05f02dc12007e03000423c10007d038017c0b704801e40ee06001f00dc04001f00d0042b007803001680a804001d00d0016e00f004001c80e205002480c005e02d01100480140060027802b010007903881b00ca05001e00c005a02aac04e00f007003201800b405402000e806800bf00ac04001e40ec07103280f007003001680a8049c407c83241700b00548266580ac01e00c005a02a0088016020fd070030415806f03000bc0597807c038012008003b01d00d006001b8042f20ac01e00c005a02a010007403400cac04e01d407803001680a804001d00d00325811c05600f006002d015008003a01a006570278138090039012407c03b01b80c005e026011008003e01d0090044019ce0c905c02dc1520a40447903b41cc0cd056828a400a003c018008003a01a00a004401c00cf206682ec1700b705802b41520a204c824b3415a0a2049023410d700b705802a4148099043dc02dc1520a004e826410e018e0066830015c09104681b80c004001f00f0076030014803a500a803400c00520260046782881240910478212fc11e07f02dc10007f038813c07c037010007c0354107c02dc13008003c81a00b003801b8080033c406782ec09fb80cd05e0274134085a0030017608002080ec0417808c03e016e09804001e40d005801c00dc0400198f013c082037010007c034019bc03e010007903b01d00920388003fc1e60e005f027b801be0da06b033813dd40da066032c1154807203501980c802c0140094044004e406a03301900b405602a0088025c80d4066032008802400a0030012ee07203501980c8022af81c80d4066032008aba07203501980c8022ac81c80d4066032008a9607203501980c80228481c80d4066032008b901680ac054011004801400600257c0e405a02b01500255903901680ac0540095440e405a02b01500252b03901680ac0540094a015004401c00c005402400a0030012be022009002800c004ac808802400a0030012a2022009002800c004a5808802400a00300128e022009002800c00495808802400a003001212022009002800c004be83a80f406e03601ac09402a,0x1c191b8e1aa819dc191d188517fa172e16be15ff156814d1142d13d613721301127611f8116e10e30ff10f9b0f520ec80e3e0df50d9f0d3c0c7e0c270bde0b390aa10a710a2809d1092c08c80864081a07d10795071806a9063a05f005a6055c051204c8047e040f03c5037b033102e7026a022001d6018c014200f800ae00640000) else (0x15009801c00c0052026010006402c014002ce02000fa07402d80ec04001d00a5f010007d03a01c40d603c01dc001f40f407403881b80d806801e00c3e015008003e81e40e4071035016807c03c01b80c8060029013008803a016009002800d5007d03901c40d403c01c00c005a02a014809804402000e806802400a0035401c80e206f01e00e006002f01680a8052026011008003a01a009002800d5c07d03880f807803b01800bc05a029013003bc819a0bc05682a814408c03901a8058029012808802400a0034701f409c03f01f00f607203501980c803c011008003a012005001b88101070030417c0b805702a013c09c03f018008003b017808403e01cf805b82b815008003c81d00e407101d80dc05e029011007c02e0120074781f00bb05b82b813c08003c81d00d005e01d80e006e030017809804001f00747c1f00ae05402000f207203880f807603701780a4044012008803a3e0b705702a00e4071034019807c03b01c00dc05e02901100800320120075401f40e206801d80e005e02d014809bf010007d03d01d00d803e01e00ec05401af207703a01c80e206c035016807603701780b404401d009002800dc80d40660168094044012005001a020e006403040fc0710348180053c409784041c00c105f02e015009103f01d80e206002000e006002c01480980312c03e81c407803b01780b4053c40bc03e01c00c105c02b815009e04882000e806001f00c005e02a014008003e01a00b803af012807c02a010007903b01c4070030014809be01c008003981c40c003e01b80c805202600b7c02000f207603a01a007c03801b80c804c016e203e01c00c105f02e012207e03c018008002c00c4041fc0e005401f80fa07703881a80cc06002f813807803801800a404dfe0f807702f815008003f01f40f207103501980c005f02700f807803b01c00c806002a014809804401a005001bfc1f00ee06f02f815008003f01f40f2071035019807c03c01d80e006002a014809804401a009002800df00a804001f40f207603881a80cc03e01e00ec07003001500a404c02200d0048014006f804e02000f207603901c40dc06a033018009c04c01e00e006002a011008003a01a00a004802000a0030012000f0070030417c0b805702a013c09c04c0240080030010480140078030010007403401100700163809c03e81c80b405601d808804001f00e80480140060025401d00d003c01c00c80600290130090029c80d40660148094044012005001a500f807002a00e206001c00c0052026011f203881a80d202901100480140060024001f20e005f02ec1700b704c81f80e60600274001fe0f9079033c17c0bb05c02dc14409904901fbe015008003c81d80ca03801800a404d5c07a01f00f007603001780a804c01a0075402000fa07a038819407803801800a404d2e05701c40d603e01d80c005e00ef406e01f00f007603001780a804c01a8003fc1e40e406a033c17c0b705102480fd2d07e02ec13c08003e81d00d803e01e00ec04001f00b003a020fe07c83801820b705602700c003e01d80dc06002f00e6082f81760b805482801220409702f01700b005702b415208c04400f806002f016003a3010804c00e005002000e806402c0100030012fc0b704001fc0f403e01b807c02e00f8c0420130038014008003201600a004000c0049d82b813c07102000f806e03001780a804001f00d003ab813c03e01b80c005e02a010007c03400e003c041c00c105f02ec1700a904881f80f80600200062f812c04001f40f407101e00ec05e02d80838018207e03e01800277804001f40f205f02b80de7010007d03901b00b405601e008804001d00d00480140060024741f00b805b82c015209904802000f207603a00dc06002000880380195807a01f00ec06002d015008003a01a0065601b00bc03e01d80c005a02000f807402c00c,0x2bd92b4f2adf2a7b29fe28e527f32701266a259f24c623e022fb21fb2122202f1fb21f281e511de21d711c711c0d1ae61a4e19b71920187b1795162e14e113c8126e11af113210730fe90f7a0eef0e730ddb0d360cb90c2f0ba50b340ab80a2d096e08af084c079a0702068405ec053a04a303fe0380032902d20207012100970000)) else (if page < 18 then (0xc9054828812408a044f1015007d03c81c407002f01680a70413a09a04c8232000ff07c83941700b705481e2000f207603a01c407c03701900bc0520168003fc1f40f6078039417c0ae03f7101c00ac05402400fa079038818005e010e205f41f009e04c02000fc07903901a00c004e010007c0320120076a83341780a004e8233e016e0ae05602000f2071036019407c03c01d80e006e03001780b401dc00a803a01c40de06c032018007803b01c00c805e02d01400640140068083fc1c00c105602a013007e03881800760370178063880fe07003041620ae04f026012008003f01f40f0071037818006002f00fdd82b810007d03a01c40dc06c03400f8076030017803bab1c0c1c807903881a80d3c404f026012008003e81e00e407103501980c005001800bc05a022010007c032012008f1013c09804802000fa07803881800a003001780b404802000f8064023c404f026010007d03c01c40c005101800bc05a02000f806402300079838017c09e03f0183b01780ad0518230059760b7057027813008003f01f40f207103781800a203b01b80c005e02000f806401d01070032018207e03c01800915c08003e81c40dc05001f00ec06002f016803a320bb05702780dc03e01d80c005e02000f805801d7105d827810007d03a01b007c03b010007c02c00eb882ec15c09e03700f8076030017808003e0160075d82b813c08003e81d00dc06c01d80c005e02000f805801d760ae04001f40e806e03600f8076030017806c01d0007d03c81cc0e206f02880f0071760b7057027810007d03c81c40d806802800ec06e030017808003e01600747c1760b705702000fa07903601a007c03b01b80c005e00ebb05b82b813c08003e81e40e206502800ec06e030017808003e0160075f807002b00c002cae04001f40e807103580f8076030017803a3e0bb05b82b810007d03c81c40ca03e01d80dc06002f0077202600e806c03401940780380190080032016002c041c00c104801f80f00600087e03c81c80c005f02d016409c0190094041c00c103f01f00f006080838018209803f01f00c0018e805c02c015c0a905202400a003e01800bc054020008803b901c009803501980c806000c5d007002600c00188003c81c40dc06c03280ec06002f016d402000e206e02480c0052026008dd82a010007f03c81c407603701800bc053ca0c905c02c0152091ae04801b80a003e01d80c005e02d010007402200e8003e81e80e206e01f00f007603001780b404dbb0d5f0007d03a01c40d606801e00ec06002fbc02000f207403901a00c005a02a01200700180097382e01600a90520220051d58e060e403501980c9e00e406a03481980c8048014008af00f804001e40ec06802c70030417c0bc05c02a012206002000b005001880030417c0bc05c02440810007f83e41e40e4070035019e0be05d82400fc0600087c038013809003c018004201fa803b01a007c03701900c0052026012005a3a0f805402000f207603880e00600290137002b815807a03000f8076030017008003a01a005e082f81780b80568264122040,0x232822df226e223221ce214420d320481f6f1f261e411d5c1caa1bb71b061aad199318ad17e1178a1741163515d1153a149513f0134b128d11e9117910870fc80ee30ea40e1a0d5b0cb70c530bd70b800b1c0a5e09fb09bc093f08cf084507fc075806c106a9062c0587053104e50476041f03880331027f021c0192010700630000) else (if page < 19 then (0x3880cd05c028813a09904a02441097809d04d026412208cbe02000fc07d03d01dc0d406603201800be05602700f0045ca0cd05e02b415408c01671023c0ff07903b81bc0d4068033c19a0c904e824811c08c027008003e019b805682a414c0a40488223fc1f80fa07803b81c00de06002f810007ebe05c025c12c05702000fa071037018009c04c01f00f007603701800bc05a010e204e823c07e03e01a80cc06401e00a804401f00d005801dc408c03d81dc0e006e033418009e04e826811c07e03e018009c038016008002c010e2038019a09d04001f80f8071037818008203001780b404401f007f1027413603980f007002a013007c01fc408f03fc1ec0ee03f01ec04001f00cf002b00e407103781900c002f0166e02f013a0990488233880fa07b03b81c00d404902400fc0600270043880e006682b813a08003f01f40e407103781900c004101800bc04402000f803fab1c5c1ca07103780bf880ae04001f80fa071037818009804101800bc05a01fec05e02b415209104600b2e008003a81c40dc0650185b82000fe06e03580f807803b01b80c005e01ae203fc1fa0f2072033c19a0ad05102480fc07c9701b807c030017808e500fc07003341780ad05501f00e407103501980ca06001c00c00580260110040014006b802000f807203881b80d4066032018009c04c01800b0044010fc07c03d81a80cc06402d008af00f807002a010007603881940c00380144a015007203881a80cc06501c00c00520260110048014006fc07c03d81a80b405602a004ae8038014409c03000723809c03e81c80d4066032015807803b011008003e01d009002800dc80e005601a80cc06403000b2f808003e81e80e206501e71026c11e02b80e004c02000f806abc07e030017c0ba0560277101c00cd05c02b8100071030010006001faf80920097f03f41e00eb070037019a0c005e02ec10007cf406c01f00ec06002d01500900351807b03941c00bc05c02c814809804801e00c003801000580212808c02a013003801800a404c02000c80580232805400dc06002d01480980117401c00a20480180021820be05c02a413a0910205f810007f03981b807dc409b01fc0ce03e01c00bc02dc4057027810007d03881b80ca030017808003e0160075c410007d03d01c407602f016f5638b83a81cc07103780bf880ff07e83c81c80dc067833417c0bc056828812407e03e75638185c02580e405c02dc15209104001c40dc06603200f006002d0154b00e206501d80bc05b5c079037019c07c03701900c005e02a00b7c03901c00c005b82b815808003881980ca06002000f8076037018003a5c0ae03700dc06002f014807c01dfe0e407003341800bb05402000fa071037018008003e01d80e006002f013007c02000f8003e81d00e206e03580f8076030017809be81c40dc03e01d80c005e02d014809aec15c0a804001f40e206501f00ec07003001780a404c00eff07703ac19e0cd05d82b7ab1c0c1c8071037819005fc4057027810007d03a01c40dc06c02800c005e02000f803bd81c00d806002f81700b705902c415209e04c8258120020,0x236a22f922b021f1219b20a820521fc81ec81e091cfc1c231ba51b271ab71a6e19d618d6188a17d81782172b169415fc15b2149813cc136a12df122011be1172109910360fdf0f6e0f170e8c0e670dd00d610c950bfd0b990b4d0af70aad0a490997093308da081b073306e9065f057a050903f0036602ea022c01d6017d00be0000) else (0xaf81d40e405f02e8158025c40be05c01fe0ef070033c1700ae04c82000fa07103601800780300177101c00cd05c02b810007e038818006001f007c701f40e507003341780b805902b815a07c03000f005c02000d4d81c00dc06683001780ae05602ac13c09a04701f80de064030013807c03801b80c805c02a010007002d3603f01c80de06a032013807c03801b80c805c02200b4b00e206501e00c005a02abc05c01f40f807003701780ae04001f00e206e033818007003701800bae008003c81c80e206e035019806002d01100480140060027102820f804001e40e407103701a809c038018008803e017009004401400600247007802d0100074034005bc04b02380fa07c038015c09c04001f80f807b03b01c40d406001e00e006002e01680a804000a0037f83f41f20cd05d81f2700b8044012008003c0140060027563969c0c3880ff06682b413408c0350190059cb038813609404601c00cd05c02b813009104601c40c806002080c005c02c010007c02dc408f038019a0b80570274122060027810405c02000f806bab1c0c0e206f032013f8814104e02000fa07b0390130078038016008804001f00e805c024010005001b8811e02f010403e01a00cf101c00cd05c02b810007103000c005e01fe405a02b0088032015009002800dc407e83b01b80bc056826c11807c0167c83241700a90530290110028e204780fc07c03d81a80cc064011008003e016,0x107810210f3b0ea30dd70c890bd70b800a9a09db08db0884074306fa068b05f104d5041603ca02ca027301e8017900fb00980000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1241 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6378 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank) i else 0x8000000000000000000000000000000000000000000000000000000000240000a04000000000000000040000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6379 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6379 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6379 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6379 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6379 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6379 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6379 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6379 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6379 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6379 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6379 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6379 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6379 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6379 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6379 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6379 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6379 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6379 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6379 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 25, refAt (1216+i.val)<6379 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1241) : refAt i<6379 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6379, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1241) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6379, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1241
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15800a805b60746016d8077805b601e6016d8028805b6134a016d822e805b60c2a016d8056805b60996016d81b3805b61332016d8198805b605f2016d80b6805de131e017784d1805de0b72017781e6805de0326017783bd805de058e01778059805de037e017781dc805de04d2017782a7805de077a017780a6805de093201778187805de07ea017781a48246202db098900b6c1c7c02db04cd00b6c1c7402db093700b6c15c402db071900b6c15a402db010100b6c1c6c02db06a900b6c040c02db010f00b6c08cc02db001500b6c03bc02db00f300b6c02b402db04cb00b6c266402db04c900b6c0bf402db005100b6c117402db061500b6c17dc02db03a300b6c0d9c02db02f900b6c0cc402db09a500b6c014c02db005500b6c0ecc02db09ad00b6c11dc02db047900b6c106402db041700b6c24d402db06f900b6c1d5402db06fb00b6c1d7402db070500b6c1c2402db070b00b6c227402db074d00b6c131402db04c700b6c1c8402db020300b6c075402db011300b6c042c02db03bb00b6c156c02db03a500b6c05b402ef006d00bbc0f1402ef01b500bbc268c02ef05b900bbc0f3402ef019300bbc1dec02ef00b300bbc0ee402ef056500bbc15ec02ef06d900bbc05dc02e905b9828a816e6112a05b9831d816e60c7a05b9839581cea036b04c500dac11e4036b047700dac269c036b09a900dac0f34036b05d70163405b60e3e016d84c4805b608ba016d830a805b60f7a016d8264805b60766016d8262805b608f2016d823b805b6082e016d838c805b6126e016d82b4805b60e3a016d8080805b60e36016d8354805b60ae2016d8081805b6021e016d8082805b60086016d8022805b60886016d82ef805b60536016d84bf805b6072e016d81fa805b6007a016d8058805b60fca016d80c9805b6036a099e8056c0ecc015b03df0056c0674015b00b30056c1594043d001584d6800561312001582668005608ee0015823c8005608320015820b80056126a0015837c800560eaa0015837d800560eba00158382800560e120015838580056113a001583a680056098a00158263800560e420015838c80056126e001582b4800560e3a00158080800560e3600158354800560ae200158081800560406001580ea80056021e0015808580056020a00158084800560e3e001581d28005607a6001580388005600de0015802380056008a0015807080056107600158265800560c2e001581b380056133200158264800560dc6001580568005602da001584c7800560b5e00158198800561322001584d18005607ea001580a680056037e0015801e8005603260015800e80056002a09a082d7c13240b5f03b302d7c13140b5f047702d7c105c0b5f045d02d7c26740b5f021502d7c02740b5f001903ed408560dbe021583cd808560dba005a8056c1c64015b09370056c15a4015b071d0056c0404015b071b0056c1aa4015b05710056c040c015b02030056c1c7c015b09890056c1334015b083b0056c132c015b09990056c0e94015b09ad0056c042c015b00710056c0384015b04c90056c1b8c015b03670056c185c015b00450056c011c015b006f0056c11dc015b04790056c1064015b04170056c24d4015b06f90056c1d54015b06fb0056c1d74015b07050056c1c24015b070b0056c2274015b074d0056c1454015b04c50056c131c015b07210056c0754015b01150056c043c015b03bb0056c02b4042b0331010ac08540b5f09a302d7c0d140b5f06c502d7c027c0b5f089502d7c18ec0b5f063d02d7c1cac0e75034581e280d1607660345838f80d160e3a034581e980d1601e2034582cb80d1602ea034584a580d1602f2034580c980d160fee0345805880d160fca0345800a81e3a042b0331010ac0d9c042b0617010ac0f14042b02fd010ac17dc042b03d1010ac0de4042b0359010ac0d6c042b0213010ac1b14042b03b1010ac0be4042b0293010ac18a4042b0661010ac0dd4042b0349010ac0d140c91021381e28084e0b2e021382dc8084e02ea0213810a8084a015b04c90056c1c64015b071b0056c0384015b00450056c011c015b03b30056c1314015b04770056c105c015b02030056c0754015b01150056c043c015b01090056c1c74015b01010056c0f4c015b045d0056c2674015b05af0056c266c015b06c50056c220c015b009f0056c1e2c015b078f0056c267c015b09390056c1fdc015b00ad002c4266e133a099b81e28266e0766099b838f8266e0e3a099b80788266e0b2e099b83ed8266e02ea099b800c81e3a0b5f045d02d7c26740b5f04c902d7c1b8c0b5f03b302d7c13140b5f047702d7c105c0b5f071902d7c1c740b5f010102d7c266c0b5f06c502d7c220c0b5f009f02d7c1ea40b5f078f02d7c16bc1363093904d8c1ffc1363056703784266e08ba099b838f8266e099a099b82658266e06ce099b81d98266e0e3a099b80788266e0b72099b83ed8266e0032099a841dc262410770719041dc0e94107709ad041dc24dc10770569041dc1c7410770101041dc1c6c107706a9041dc15c410770103041dc042c10770071041dc010c10770443041dc01bc107703c5041dc011c1077071f041dc1334107702fd041dc11dc10770479041dc106410770417041dc24d4107706f9041dc1d54107706fb041dc1d7410770705041dc1c241077070b041dc22741077074d041dc1314107704c7041dc1c8410770233041dc0754107703d3041dc0f7c1077019d041dc26bc1077083b04d8c06fc136303d104d8c263c1363097304d8c0f741279083b838c820ee0e3a083b8080820ee074a083b8085820ee00de083b80b6820ee00e2083b8022820ee008e083b8262820ee08ee083b820b820ee0212083b82b8820ee029a083b80a0820ee07ea083b84c8820ee08ba083b84ce820ee107609b181ca826c6013a09b1800c81d7a135f03df04d7c0f14135f071f04d7c1c6c135f04cd04d7c0bf4135f04c504d7c105c135f03d304d7c130c135f09af04d8c25cc136303dd04d8c086c1363021f04d8c26c41271) (ReplayFast.packedGroup 3 0x1778378805de0a8a079880b6c106402db04c700b6c11e402db071f00b6c1c6c02db03a700b6c020402db008300b6c01f402db044300b6c0fd402db045d00b6c177c02db026f00b6c185402db097f00b6c0a6402db02a100b6c23bc02db024f00b6c18dc02db062900b6c0a0c0cfd001581d9800560e3e0015838d800561312001582668005605fa0015823b8005608f20015820c80056082e0015849a800560df2001583aa800560df6001583ae800560e0a00158384800560e160015844e800560e9a0015826280056098e00158390800560e320015849b800560ad20015838e80056020200158354800560ae200158081800560466001581018005603aa00158087800560776001582fb8005607a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ab00bbc184c02ef04c500bbc106402ef047900bbc105c02ef071900bbc1c7402ef010100bbc0e9402ef045d00bbc05dc036b01b50126c0ec40d89021783688085e120e064880dac17d4036b097900dac0b44036b039700dac09c4036b07cf00dac0b74036b005d00dac0ab4036b024d00dac0e74051d017781e2805de04160177810b805de02ea) (ReplayFast.packedGroup 0 0xbbc0f3c02ef044300bbc1c7c02ef))))
def a0 : List (Nat × Nat) := [(10,0x1c407003341700ae04001f80e206001800b404001f), (86,0x2f812c04001f40f407101e00c005a02a), (182,0x3880e006682e015c06002080b804201f), (187,0x71027411c07803941c00cd06002e015c09c04b01f80fa06d030017c0ac04e01e00c005c02c010007c034018), (265,0x1f407e03e01ec0e406f030017c0ac04e), (266,0xbc04701f009c04001e40ec07202d0158078038011008003a01a009002800c004), (267,0xff07903981c80cf06682ec15a0a2), (418,0x38817009602000fc07c03d81c40dc06603201800be05602701300780300168088024006), (727,0x17809604701f00e0057027010007603001680ac03c01d80e006002e0168080034006), (732,0x75638181a80cc064), (1239,0xe205f02e00e006002e015c09904001f80fa07103601800be05602700f006002e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14100a1c050c02ef05b700bbc16d40d89014384c78050e0b72014384718050a0283041900a0c131c0283047900a0c1c7c0283071b00a0c0f4c028306e900a0c06fc0283018900a0c05340283049900a0c0fd4028302d703e84015e0e3e005784c48015e126e005780b68015e002a005782558015e0c26005784d68015e099a0057823b8015e08f20057820c8015e082e0057849a8015e0df2005783aa8015e0df6005783ae8015e0e0a005783848015e0e160057844e8015e0e9a005782628015e098e005783908015e0e32005782b48015e0e3a005780808015e0e36005783548015e0ae2005780818015e0466005780ea8015e0226005780868015e0216005780838015e074a005781e98015e02ee0057802b805060746014180778050601e6014180288050600aa0141849e8050608ba014184c78050604e6014180da8050605360141814e805060bbe01418221805060556014180218050600da014184c980506132a014181e680506031e014183bd80506028201be802bc05dc00af03df002bc24dc00af0989002bc05b400af0015002bc26b400af071f002bc1c6c00af04cd002bc0bf400af0477002bc11e400af0419002bc105c00af0935002bc1be400af0755002bc1bec00af075d002bc1c1400af0709002bc1c2c00af089d002bc1d3400af04c5002bc131c00af0721002bc1c6400af0569002bc1c7400af0101002bc1aa400af0571002bc040c00af0233002bc075400af010b002bc0e9400af03d3002bc01c400af006f002bc1edc00af039f002bc037400af00e1002bc0f1400af0443002bc05e400af005700d3c2644034f03f500d3c0534034f01bf00d3c0f44034f098f00d3c25cc034f03dd049e405e60e3e01798255805e60c260179838d805e605fa0179823b805e608f20179820c805e6082e0179849a805e60df2017983aa805e60df6017983ae805e60e0a01798384805e60e160179844e805e60e9a01798262805e6098e01798390805e60406017982fb805e6032a017980c7805e6131e017982dc805e6034e017981aa805e60286017980bf805e602fa017980bc8085e0932021782608085e0fa20217819182402028703c900a1c0754028703d300a1c06f40287014303bc4069e099201a782e08069e02f607fe802bc262400af0937002bc05b400af0177002bc1c6400af0569002bc1c7400af0101002bc1c6c00af06a9002bc15c400af0103002bc042c00af07b7002bc110c00af04cd002bc08cc00af01d5002bc0f4c00af06e9002bc0f2c00af005700d3c069c042f087b010bc06fc042f03d7010bc1704042f0121010bc1324042f04c1010bc0d54042f032301b04015e02ee0057838c8015e126e005782b48015e0e3a005780808015e0e36005783548015e0ae2005780818015e03aa005781e98015e0dd2005781ef8015e0e3e005784c48015e02da0057800a8015e0956005783098015e08ee0057823c8015e08320057820b8015e126a0057837c8015e0eaa0057837d8015e0eba005783828015e0e12005783858015e113a005783a68015e098a005782638015e0e42005781198015e00ae021780788085e127a0217810d8085e043e021784c78085e0b720217833c8085e02f2021780a680fd200af0177002bc1c6400af0937002bc15a400af071d002bc040400af071b002bc1aa400af0571002bc040c00af01d5002bc0f4c00af06e9002bc262400af045d002bc0e9400af010b002bc05b400af09ad002bc01bc00af03c5002bc01c400af0045002bc0f7c00af071f002bc005400af04ab002bc184c00af04cd002bc0bf400af0477002bc11e400af0419002bc105c00af0935002bc1be400af0755002bc1bec00af075d002bc1c1400af0709002bc1c2c00af089d002bc1d3400af04c5002bc131c00af0721002bc08cc00af0115002bc0eec00af055b002bc1b1400af03dd002bc25cc00af03d1002bc06fc00af014d002bc050400af03f5002bc263400af0395002bc1d7c00af0179002bc16e400af05c7002bc16b400af0219002bc015c0ec501798255805e604e201798263805e608f2017981e4805e602fe017983ea805e612b2049880bbc1c7c02ef098900bbc24dc02ef016d00bbc005402ef04ab00bbc184c02ef09ad00bbc133402ef047700bbc11e402ef041900bbc105c02ef093500bbc1be402ef075500bbc1bec02ef075d00bbc1c1402ef070900bbc1c2c02ef089d00bbc1d3402ef04c500bbc131c02ef072100bbc1c6402ef056900bbc1c7402ef010100bbc1c6c02ef06a900bbc15c402ef010300bbc08cc02ef01d500bbc044c02ef010d00bbc042c02ef010700bbc0eec02ef03a500bbc0f4c02ef04c300bbc05dc02f303a300bcc03cc02f3005100bcc015402f3093d00bcc117402f3027300bcc06d402f307bd00bcc0a6c02f3029d00bcc0e7402f305e500bcc177c02f306c700bcc110c02f302ab00bcc010c02f306ed00bcc013402f3039b00bcc0c5c02f307c500bcc01b402f3099300bcc130402f3058f00bcc05d402f3099500bcc25dc02f30179010bc063c042f03d103fb406d604e601b5849e806d607be01b5844e806d60e9a01b581e1806d6065a01b58193806d6043a01b5810d806d60b9201b580c7806d60e6201b584ca806d60e22075080bbc262402ef04c300bbc1c7c02ef093700bbc05b402ef001500bbc12ac02ef061300bbc26b402ef04cd00bbc11dc02ef047900bbc106402ef041700bbc24d402ef06f900bbc1d5402ef06fb00bbc1d7402ef070500bbc1c2402ef070b00bbc227402ef074d00bbc131402ef04c700bbc1c8402ef071900bbc15a402ef071d00bbc040402ef071b00bbc1aa402ef057100bbc040c02ef023300bbc080c02ef01d500bbc045402ef010b00bbc042402ef05f700bbc0e9402ef03d300bbc01c402ef006f00bbc0e7c02ef004700bbc010c02ef00e100bbc110c02ef09af00bbc065402ef018f00bbc16e402ef03c900bbc085c02ef05f500bbc05dc036b05df00dac181c036b03d700dac196c036b04c900dac05ec0ffd) (ReplayFast.packedGroup 3 0x14380288050e08ba014381398050e06620143814d8050e0c0a037480a0c26240283071f00a0c13340283005700a0c132c0283099900a0c13240283036700a0c24dc0283016d00a0c0054028304ab00a0c184c028309ad00a0c11dc0283047900a0c10640283041700a0c24d4028306f900a0c1d54028306fb00a0c1d740283070500a0c1c240283070b00a0c22740283074d00a0c1314028304c700a0c1c840283071900a0c15a40283071d00a0c04040283071b00a0c1aa40283057100a0c040c0283020300a0c07540283011500a0c042c0283010900a0c17dc028303a500a0c01c40283006f00a0c26ac0283004300a0c0374028300e100a0c254c0283044300a0c1b8c028304c300a0c263c0283))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x141849e8050600ae014182dc80506034a014180c78050610f601418123805060382014181eb805060b82014181ec805060796014181b28132200af03e1002bc06ac00af01dd012340056126e001584c48005602da0015838f800560e3a0015826680056002a005782558015e0c260057802b805060996014181b380506069a014180a08050e0746) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x141837c805060eaa0141837d805060eba01418382805060e120141838580506113a014183a680506098a01418263805060e42014181e98050607be01418103805060716) (ReplayFast.packedGroup 0 0x14181f08050608ee0141823c8050608320141820b80506126a))))))
def a1 : List (Nat × Nat) := [(10,0x7101c00cd05c02b810007e038818006001f), (43,0xbf02000fe07a038819c07c037), (160,0x2fc17c0b803801800b805702000fe07d038818007c03c01d80dc06002e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d8385802360a22008d826280236098e008d8390802360216008d81d28023607a6008d81cf80236102e008d8023802360086008d80228023601c2008d8037802360886008d80a18023602de008d801b802360786008d819880236098a008d823b80236082e008d82b48023608ba008d802c802360dd6008d829981b7a006f0659001bc0f6c006f071f001bc185c006f071b001bc17dc006f071d001bc24cc006f0375001bc1cac006f0649001bc0da4006f02f3001bc1c44006f0357001bc1d44006f02ed001bc1d1c006f0651001bc0c7c06c1002984c4800a60e320029838e800a602020029838d800a6126e00298354800a60ae2002982b4800a60206002980ea800a6046600298124800a6002a002980a0800a609960029800c800a60956002981a6800a60e3e0029830b800a602da00298262800a608ee0029820b800a6040600298085800a60212002981d2800a607ba00298107800a6047e0029811d800a600de00298349800a6028600298295800a6008e0029832c800a606ea002981e1800a606620029822e800a600b200298375800a60a6206de800ec132c003b034d000ec11dc003b0479000ec1064003b0417000ec24d4003b06f9000ec1d54003b06fb000ec1d74003b0705000ec1c24003b070b000ec2274003b074d000ec1314003b04c7000ec1c84003b0713000ec15c4003b0569000ec16e4003b01ab000ec015c003b03dd000ec083c003b09ab000ec05dc003b0739000ec0f0c003b0331000ec0cac003b0325000ec1174003b0751000ec1bac003b0545039840066002a001981f08006613120019823b8006608f20019820c80066082e0019849a800660df2001983aa800660df6001983ae800660e0a00198384800660e160019844e800660e9a0019826280066098e00198390800660e320019849b800660ad20019838e8006602020019838d800660d52001982b8800660206001981248006603aa001980878006607760019838f8006607a6001981d9800660032001d80778007601e6001d802a8007600a6001d84d28007600ae001d82dc80076079a001d80d2800760326001d83bd80076048e001d812280076037e001d80e0800760166001d81dc8007603ae001d80b9800760242001d81e5800760a9e001d82bd80076031a018a800cc005400330719000cc24dc00330569000cc1c7400330101000cc1c6c003306a9000cc15c400330103000cc045400330019000ec027c003b020d0362400660032001d838c80076126e001d82b4800760e3a001d8080800760e36001d8354800760ae2001d8081800760492001d800a8007607c2001d8085800761312001d80b6800760f86001d81d98007603aa001d8119800760282001d823b8007608f2001d820c80076082e001d849a800760df2001d83aa800760df6001d83ae800760e0a001d8384800760e16001d844e800760e9a001d826280076098e001d839080076021e001d81dd800760ab6001d838f80076074a001d81e9800760b72001d82ab800760332001d84d280076015e001d807880076013a001d81cb80076003a00298349800a600e2002980b8800a602de00298046800a60482002984ab800a6037e002980e0800a60ec6002981de800a602420029801b800a60a4a002980a9800a602aa002983ca800a60a8a00288046c0e5c011b05570046c0f1c011b071f0046c132c011b06170046c11dc011b04790046c1064011b04170046c24d4011b06f90046c1d54011b06fb0046c1d74011b07050046c1c24011b070b0046c1444011b04c50046c131c011b07210046c080c011b01130046c041c011b07190046c1c74011b055b0046c1c6c011b03d30046c038c011b03ad0046c14b4011b008d00bcc117402f3033100bcc24cc02f3072b00bcc192402f3071100bcc050c02f3035700bcc05e4034f044300d3c261c034f076300d3c013c034f05cb00d3c147c0f350179838f805e60e36017982fb805e60e3a017982ef805e6053601798178805e6052601798176805e60ea20179814181d1a028706e3026440076072e001d82ab80076078e001d81248007607c2001d8085800760e32001d838e800760202001d838d800760f86001d8261800760e3e001d8265800760c2e001d823b8007608f2001d820c80076082e001d849a800760df2001d83aa800760df6001d83ae800760e0a001d8384800760e16001d828880076098a001d8263800760e42001d8101800760ab6001d81d28007607a6001d81cf80076102e001d8023800760086001d80228007601c2001d8037800760886001d81e28007602de001d80468007608ba001d8198800760bbe001d84998007612c6001d814d800760e56001d83248007607ea001d8149800760e22001d800e8050e0ea2014383cd8050e0e8e014382e58050e0612014381ae8050e0ec60143818e8050e0b1a0143818f8050e0cf604c88046c155c011b01090046c2674011b06df0046c1e6c011b05cb03b1400660e3e001984c4800660e320019838e8006602020019838d80066126e00198354800660ae2001982b4800660206001980ea8006604660019812480066002a001980a08006609960019830b8006607c2001980b68006604060019808980066021e00198084800660ab6001980d58006603ba0019802b800660486001981ee80066041e001980788006602e2001980a180066079e001980bb8006606620019800c80236011a017980228038a02ef04cb00bbc268c02ef065901ba4006607660019838f8006609960019830b80066098a0019823b80066082e0019838e800660ae20019838c800660ad20019822e800660b5e001983ed8006600320177832c805de0dbe017781ba805de078606ea80a1c0ecc0287071900a1c1c740287055b00a1c04040287071b00a1c0f4c028701bf00a1c0704028700b300a1c0484028703cb00a1c16cc0287017b00a1c05fc028703ab00a1c1304028700e300a1c13240287049900a1c010c0287065900a1c110c0287025900a1c0c8c028702bd00a1c0ba406c1) (ReplayFast.packedGroup 3 0x3a50014c00a4006b06c5001ac0ec4006b008d001ac1a4c006b0071001ac0904006b0399001ac14d4006b00e3001ac029c006b03ad001ac14b4006b00a9001ac02ac006b0785001ac023c006b00350048c1544012303af0048c0614012300070048402360e32008d849b802360ad2008d838e802360202008d838d802360d52008d82b8802360206008d808a802360d8a008d838f802360bee008d80848023603aa008d8101802360492008d84c48023602da008d800a802360466008d80a0802360996008d830b802360032008d825580236003a008d81e380236069a008d81f08023608ee008d823c802360832008d820b80236126a008d837c802360eaa008d837d802360eba008d8382802360e12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x71b0014c17dc005301010014c24dc005305690014c1aa4005305710014c040c005301090014c0754005302030014c0924005309890014c05b4005300150014c08cc005301410014c132c005306170014c0064005304ab0014c00740053059b0014c0f840053010b0014c1f0c005304770014c105c005301150014c044c0053010d0014c156c0053) (ReplayFast.packedGroup 0 0x14c1c640053071d0014c1c7c0053))))
def a2 : List (Nat × Nat) := [(12,0x7101c00cd05c02b810007103000c005a01f), (14,0x2fc1780b804701c00cd05e02e01640ae05682000fe07c03881a80c806002080f807603701800b804001a), (20,0x1c407003341700ae04001c40de06a03000c003e01a), (27,0x3ab1b0c3880fe07e83e41e40f007603901c00dc06683001700a204c825810007c03501800b4056), (70,0x3880e006682e015c08003d01c40d4060018007c034017), (161,0x5e01f00e005702000ec071032818007002e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d84a68027603b2009d82d8802760806009d825c80276094a009d824680276085e009d827f802760126009d8138821ba012307190048c1c74012301010048c25440123071f0048c03c4012309810048c022c0191008f838c8023e0e3a008f80808023e0182008f80618023e0d8a008f84b48023e1276008f81ee8084a006f047d001bc135c006f041d001bc1354006f047b001bc106c006f049b001bc1364006f0935001bc1c84006f0085001bc0624006f06f9001bc1d54006f06fb001bc1bfc006f0759001bc1c24006f070b001bc2274006f074d001bc16e4006f01d9001bc23dc006f05650443400d60e3600358304800d60c1a0035838f800d60e3a0035838c800d600860035800e800d60f760444800cc1c6c00330015000cc183c00330719000cc0b8c003302e5000cc182c00330609000cc0ed40033071d000cc04040033071f000cc0e94003303d3000cc0f7c00330387000cc0064006b059b001ac167c006b05a1001ac00d4006f008d001bc1acc006f010b001bc0434006f0111001bc08cc006f0693001bc01c4006f093d001bc0f14006f002f001bc00c4006f03dd001bc00dc011f037d0047c030c011f04370047c251c0951008d81e3802360e36008d800a802360c1e008d83048023607a6008d81ef80236070e008d838c8023605c6008d8172802360c16008d81da802360e3a008d8080802360e3e008d824d8023609ba008d8042802361212008d841480236005a008d84878023607ba008d81e880dfa006b071b001ac183c006b060b001ac1834006b03b5001ac1c64006b0043001ac0374006b00e1001ac10fc006b082d022740066074a0019838d800660e320019800a8006605c600198307800660c12001981e98006607be001981c38006611b600198172800660c16001981da800660bf2001981dd800660e3a001982ad8006602020019838f80066003200358359800d6021600358086800d6021e00358088800d602260035808a800d603aa00358119800d6003a00358358800d60d2600358038800d6078a00358017800d6005a00358018800d600520035801a8023612a2008d801b802360d8a008d81d880236017a008d849d8023601c6008d82de8023612f6008d80ec802360b62008d8201802360972008d825280236091a008d8217802360126008d8138821ba006f03dd001bc03c4006f037d001bc0324006f00850254400d6078a0035838d800d60e3200358171800d605ca003581da800d60e3a00358080800d607a2003580d6800d6018200358061800d606f600358362800d612d20035849d800d6092600358105800d60f4a01748014c1c640053071d0014c04040053095b04b8400760406001d8086800760e36001d8307800760c16001d830680076076a001d838c800760086001d806e8007601c2001d821f8007610a2044e800cc1c6c0033060f000cc182c00330609000cc1834003303b5000cc1c640033071d000cc156c00330101000cc11140033047d000cc1074003304d5000cc11ec0033041b000cc126c003304d9000cc010c00330721000cc24d400330085000cc0624003305c1000cc1be40033084d000cc1d54003301d9000cc1bec003305b9000cc1bfc0033074d000cc1d640033089d000cc1c2c0e110015838c800560e3a00158080800560e3e0015838d80056126e001582b4800560d52001582b8800560206001580ea800560466001581248005613120015800a80066028200198265800660c2e0019800c800760956001d81a680076003a002981d1800a600a20029822e800a604e600298198800a6053600298300800a60c0a00298167800a605ee0374800ec2624003b0719000ec1c74003b0101000ec1c6c003b0937000ec1aa4003b0571000ec15a4003b0103000ec0754003b0233000ec0924003b0015000ec0504003b04cb000ec0f84003b016d000ec1314003b0477000ec105c003b0115000ec042c003b0107000ec0e94003b03d3000ec0074005301a50014c0834005306c50014c091c005302450014c16dc005300a50014c0f64005301d70014c077c005300e10014c05bc005301bf0014c0704005304c90014c01c4005301210014c0f2c005306590014c1304005303610014c0f04005303230014c110c0053004d0014c012c0053052904c3400761312001d838c800760e3a001d8080800760e36001d849b800760d52001d82b8800760ad2001d80818007603aa001d8119800760492001d800a800760282001d8265800760032001d825580076069a001d838f800760c2e001d80b680076098a001d823b80076082e001d810180076022a001d8089800760216001d8084800760ab6001d82fb80076074a001d800e800a60052003584ab800d6006a00378349800de00e2003780b8800de02de0037801b802360d8a008d81d8802360a6a008d8053802360f26008d80468023e08ba008f81398023e0662008f84c28023e059e008f830080a6a011b01090046c1514011b06870046c1d8c011b03970046c0eac059d00378265800de098a0037823b800de082e003782b4800de07ba0037811e800de028600378071800de0cb200378296800de06ea003781e1800de06620037822e800de00b200378375800de0a6206de801ac1c64006b071d001ac1c7c006b071b001ac17dc006b0101001ac24dc006b0569001ac1aa4006b0571001ac040c006b0109001ac0754006b0203001ac0924006b0989001ac05b4006b0015001ac08cc006b0141001ac132c006b0617001ac0064006b04ab001ac0074006b03c7001ac0d34006b03e1001ac11dc006b0479001ac1064006b0417001ac24d4006b06f9001ac1d54006b06fb001ac1d74006b0705001ac1c24006b070b001ac1444006b04c5001ac131c006b0721001ac0e94006b03d3001ac0e7c006b0047001ac010c006b00e1001ac0234006b0443001ac050c006b020f001ac00dc006b03c3001ac0cc4006b032b001ac0c94006b045d001ac18a4006b06eb001ac0c7c006b039d001ac0a2c006b028d001ac096c0559) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x71b000cc00540033060f000cc1c64003302e3000cc182c00330609000cc1834003303b5000cc17ec003305f9000cc1c7400330101000cc0e94003303d3000cc0064012300350048c0244013b009d0052c1acc014b010b0052c0434014b010f0052c0444014b01130052c0454014b02030052c1ac4014b06930052c01c4014b09170052c00bc014b002d0052c00c4014b008f0052c027c014b067d0052c0ec4014b00a50054c029c0153034d0054c0b3c015302d10054c09c405b900a782d08029e0b3e00a782cd8029e082600a784a38125a014b05a10052c167c014b059b0052c253c0975009f838d8027e0c1e009f83058027e076a009f838c8027e010a009f806f82522013b03c7004ec1c64013b071d004ec156c013b0101004ec1114013b047d004ec135c013b041d004ec126c013b04d9004ec1374013b04db004ec0214013b0185004ec154c013b05c3004ec20e4013b0093004ec14f4013b0099004ec02ec013b045f004ec1ac4013b0917004ec0cc4013b04d3004ec246c09590091800a80246006a0091800c802460e3600918307802460c160091830480246076a009182fc8024607760091838c802460e3a009182ad802460202009181d280246006e00918359802460216009180868024602220091808980246022a009180ea802460d62009183498024600e20091801780246005a0091801880246011e009184a8802460122009d8362802760762009d804d80276017a009d8071802760b7a) (ReplayFast.packedGroup 0 0x33))))
def a3 : List (Nat × Nat) := [(10,0x3880e006682e015c080038818006001f), (12,0x7101c00cd05702000fc0710350180078030017808003e01a), (14,0x38814107002e410007103000c003e017), (20,0xe205f02e012e09602b810007e03e81c40c004e026010407803001780b403e010), (26,0x3880e005c82000e2060018008003e017), (27,0x7c03801800a804001c40d4064030010007c03701900c005e016), (70,0x7101c00cd05702000fc07d03881940c004001e00c005e01f), (71,0x1c409d04d823c07e03e01bc0c005f02700f007002f010007c03400f), (79,0x38817807002e4100071032818005e027), (83,0x2500e005602a00e206a03281800700300160098014006)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd84aa8003602e2000d80b780036005e000d801880036001a0019804280066114a0019822780066085e0019805480066128e07a88006c1294001b04110006c10fc001b01d70006c1afc001b09490006c05640f55000b838f8002e0e3a000b838c8002e0936000b845281362000b071b0002c0054000b060f0002c182c000b06090002c1834000b03b50002c17fc000b05f90002c1c64000b071d0002c0404000b00350002c0064000b04170002c11dc000b04bf0002c1314000b04430002c1264000b04c90002c040c000b00810002c0624000b01070002c042c000b010d0002c0454000b07c10002c1b04000b01570002c0564000b000d0002c00140017000b0046c0234012300550048c014c0f35008d838c802360086008d8040802360e3a008d808080236074a008d83db802360d26008d803880236116a008d84cb802360b2e008d829a81b12006b071f001ac1c74006b0575001ac15cc006b0571001ac15dc006b04ad001ac1374006b045f001ac136c006b0367001ac0cc4006b034d01ba400660e360019800a800660c1600198304800660c1a001982fe800660bf20019838c800660e3a00198080800660e3e0019800c800d6074600358077800d600a20035801a80236074e008d8031802360122008d8222802360936008d80468027e08be009f803f8027e0352009f81508027e0f9203f68048c1c6c0123060b0048c18240123060d0048c0ed4012307190048c1c74012301010048c040c012300810048c04440123043f0048c021401950035838e800d6003200358029800d600aa00358028800d60e3e00358077800d60a76003581d1800d60e360035800a800d60c1e00358305800d60c1200358306800d6076a003581dd800d60e32003582ad800d60202003581e9800d6006a009180488027e0b4e009f82d28027e0352009f804f802960d6600a580888029603aa00a5841380296019200a5801980296005a00a580428029601be00a581f880296094a00a5821f8029608b200a5835f8029604de00a580ab8029602b200a58369802960f2a00a58198802960fee00a580c78129a013f060f004fc182c013f0609004fc1834013f03b5004fc1114013f049b004fc1364013f0085004fc0624013f067d004fc02a4013f00cf004fc0354013f00ed004fc07f4013f07c7004fc038c013f07b9004fc0014013f01db004fc05640f350091800a80246006a0091838e802460032009180298024600aa0091838f8024601e600918077802460a760091838d802460e3200918172802460c160091830480246076a00918080802460122009f83598027e020e009f80868027e0222009f81018027e0466009f80528027e0b36009f82cf8027e0b42009f804f802ae127a00ab833e802ae019600ab8018802ae128e00aa8052c0054014b00190052c14ec014b071f0052c1c74014b00ef0052c0154014b00530052c00d4014b00910052c1c6c014b060f0052c182c014b06090052c1834014b03b50052c1c64014b01010052c02940167054b0059c022c016700850059c037c016704a50059c12840167043f0059c1afc016701570059c05640f5500a5800a80296076a00a5838d802960c1200a5800c802960a7600a5838f802960e3a00a580778029600aa00a5802980296006a00a58048802960d6600a5808a80296022600a5808880296021a00a58083802960c1e00a5838c8029605ca00a58305802960c1a00a58080802960cfa00a5806580296035a00a580188029612d200a58052802ce015600b3841a802ce106e00b383d4802ce012600b38054802ce0312044e8055c00b4015703990055c06c4015703d10055c1c74015700510055c0e8c015703a50055c11bc015704a70055c1164015703310055c25ac12d900a5801880296035a00a5800a80296006a00a5838e8029600a600a58028802960a7600a5838d802960c1e00a5838c8029605c600a58305802960c1200a5830680296076a00a581d28029607a600a581ef80296070e00a5846d802960e4200a582dc802960e9a00a5844e802960e1600a58384802960e0a00a58380802960dfa00a5845580296014a00ab841a802ae0f5200a9829f821fa014b071b0052c0054014b060b0052c11bc014b095f022c402460e3600918307802460c1600918304802460c1a009181da802460e320091838e802460ab60091808080246088a0091826a8024608f60091824d8024609b20091801b80246010a009180c4802460aa6009182e180246105a0091841c802460126009180ed8024601aa009184c380246006200ca800cc1c6c00330015000cc183c0033060b000cc18240033060d000cc0ed400330719000cc1c7400330101000cc0064012305a50048c028c012301a90048c0244014b009d0052c040c014b00810052c0444014b043f0052c02140cf9009d838d802760c1e009d8305802760c12009d830680276076a009d838c802760e3a009d808080276006a009d8359802760216009d808880276022a009d8358802760d26009d833e802760d8a009d82cb80276010a009d806f80276094a009d820880276087e009d845a81afa012301a90048c028c012303d30048c126c012304d90048c0214012301890048c0324012308250048c073c012305b500e0400660e360019800a800660c1e00198305800660c120019830680066076a001982fe800660bf20019838c800660e3a001982ad8006602020019838f800660032009181d380246011a00918081802460102009180418024600fa009180868024602260091800e80246087e009182278024607d20091821d80246010a009180c48024604de00918071802460126009181508024603b2009182a9802460a9e0091817a80246115a009184bc81102011b03a70046c1c6c011b00150046c183c011b060b0046c1824011b060d0046c17f4011b05f90046c1c64011b071d0046c156c011b01010046c1114011b00790046c010c011b007f0046c117c011b00370046c0fdc011b008d0048c09bc012304db0048c0cc40531) (ReplayFast.packedGroup 3 0x1980d280066041a02468006c0014001b071b0006c0054001b060f0006c182c001b06090006c1834001b071d0006c002c001b00190006c15c4001b00810006400660e3e0019838e800660e320019821f80066114a044e8006c0054001b03b50006c1c64001b071d0006c0404001b071b0006c1824001b060b0006c183c001b00050006c002c001b01030006c0074001b01110006c06bc001b03e10006c1834001b071f0006c0034003300ef000cc03cc003300c7000cc01a40cd5000d838c800360e3a000d808080036035e000d8005800360206000d812480036124a000d8089800361246000d80888003612a2000d810180036021a000d8085800360e3e000d838d80036074a000d83498003600e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19820b8006608ee0019823c80066097e00198263800660832001982628006608860019824c800660992001982b88006602060019839080066126a001980218006603ae0019808980066040600198124800660df2001980a18006601c6001983aa80066010e0019837d800660eba00198382800660e120019838580066113a001983a6800660b72) (ReplayFast.packedGroup 1 0x5838c800160e3a000582ad8001602020005838d80016002a000581da800160c1a00058304800160c160005830780016000a000d81f080036001a))))
def a4 : List (Nat × Nat) := [(2,0x1c4070033415c080038818006001f), (5,0xe203e01c00c005402000fe071030010006002f), (78,0x1c407002e410007e03901c40dc06002080f006002f015008003e01a), (84,0x15009801c00c0052026010006402c005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15381d88054e0136015380628054e096a015380668054e05aa015382f68054e0dae015381cb80b4a026f03d3009bc100c026f04f1009bc00b4026f0151009bc0314026f00cd009bc073c026f06d7009bc06fc026f0397009bc008c026f03cf009bc1a7c09710133838c804ce0e3601338070804ce01ba01338022804ce008e0133829c804ce075e0133838f804ce0c2201338304804ce05f601338002804ce0e3a01338080804ce074a01338086804ce005a01338062804ce01a601338066804ce039e013380fe804ce045a01338037804ce0dc601338099804de013601378050804de01e20137809b8054e02860153836b8054e003e015380558054e02f607a880a1c13cc028704b100a1c13d40287038300a1c0b540601014181e9805060156014180e080506079e01a0809fc07b4027f07b5009fc0f0402b901378371804de07be013782e0804de043a013780f7804de0b2a0137836e804de02f607aa8099c1c640267071b0099c0384026700dd0099c1c74026701010099c00b4026700c50099c07f4026706e30099c0e94026700d30099c01bc026700470099c14e4026708250099c165c02670133009bc2514026f094b009bc1714026f017b00f7404ce0e320133838e804ce0202013381d2804ce005a0133838d804ce01ba01338062804ce01a601338037804ce104a013382cb804ce01c2013380fe804ce0dc601338066804ce008e0133829c804ce0ab6013382e0804ce03de013380f6804ce02f6013383d2804ce0f5601338048804ce0b1a013380a6804ce0ed201338469804ce007a013381d5804ce0a4e07ac8086c0fec021b04070086c1004021b03ef0086c24a4021b07210086c1bf4021b07010086c1c14021b07090086c1c2c021b089d0086c1d34021b00b30086c16e4021b01810086c1b8c021b02050055402ce02f600b38055802ce039e00b38102802ce0d9200b383f0802ce07e600b382e0802ce05aa00b38202802ce070603008055c0f4c015701c10055c04dc0379000d838f800360e36000d817d800360c12000d8034800360e32000d8070800360c22000d8002800360e3a000d80d880036001a00ab82dd802ae0a0a00ab8276802ae07fe00ab827e802ae014a00ab8016802ae076200ab804d802ae096a00ab816a802ae0bda00ab8180802ae060600ab8169802ae070600ab8152802ae072e00ab8280802ae08ce00ab8402802ae02d200588006c06c4001b071f0006c1c6c001b02fb0006c1824001b00690006c14e4001b06110006c0014001b071d0006c0034015704030055c1c940157048d0055c10c4015704f10055c00b4015705190055c24d4015701510055c027c015700a50055c0ec40157009b0055c03c4015704b90055c0b54015705ed0055c0c04015702d30055c22cc015703970055c24f401570221036b40296005a00a5838c802960e3600a5806e80296008a00a5829c802960e3a00a5808080296019600a5804880296019a00a5836b80296002e00a5800f81e3a013f002d004fc06b4013f01b1004fc1c7c013f071b004fc0bec013f0609004fc01a4013f0719004fc0114013f0539004fc1844013f071d004fc1e94013f05b9004fc1d34013f089d004fc1c2c013f0709004fc1c14013f0701004fc1bf4013f0757004fc0244013f009b004fc0284013f0965004fc1ea4013f02d5004fc20f4013f0303004fc0a940e850091838c802460e360091806e80246008e0091838e802460202009181d2802460196009184158024601a60091803780246078a009182cb805d2001b03d10006c1c7c001b071b0006c0bec001b06090006c01a4001b07190006c0384001b00dd0006c1844001b00050006c1c74001b01010006c0e94001b000d0048c0604012305c30048c1b8c012301f70048c0814012301fb0048c07f4012302390048c245c012300870048c00b4012300cb0048c01bc012300f10048c0f140123093d0048c0234012304ef0048c13cc012304f50048c1094012304830048c0e0c0ff1008d80cb8023602a206748043c0fec010f04070043c0fcc010f01970043c0b54010f03010043c0c0c010f03830043c0a94010f04050043c0fac010f0169000c401a60552081c8006c06b4001b07190006c0114001b05390006c0ebc001b071f0006c1844001b071b0006c1824001b02fb0006c0014001b05f70006c1c74001b03d30006c003400d303b10034c026c00d300a10034c259400d307a90034c0b5400d305ed0034c220400d3038f0034c0c0400d303030034c0b4c00d302d10034c0a9400d303970034c09d400d303cf0034c174c00d302f90034c0dbc00d306550034c0d4400d3064b0034c193400d302b90034c0a1c0c0d000d80d6800360f4a000d80d8800360e32000d838d8003601ba000d802380036000a000d838e800360202000d81d280036001a00698415801a6019600698069801a600de006981e2801a60b2e01748006c06b4001b07190006c1c6c001b00e10006c0114001b00430006c011c001b05390006c1c7c001b06110006c1824001b02fb0006c1c74001b055b0006c0404001b002f0006c00b4001b07a90006c003400d300150034c00d400d304070034c101400d303830034c0bfc00d303010034c0a9400d302d50034c0fac00d307f101f9400d60c220035840782232002b03df000ac1704002b020b000ac1b14002b085f000ac0804002b01b300f740036035a000d83d4800360f3e000d80d88003607a2000d8308800360c12000d817d800360f56000d833880036077e000d82e2800360a8e000d8006800560dba001580f78005603da001580d980056036e001582c480056002a0035800c800d6129600358362800d6027e00358099800d609d600358277800d609e60035827a800d6084a00358241800d60d8e003581c181fe2003303df010c40056046a001583b58005602660015842d8005609620015844080fea001b01ad0006c1ea4001b01f50006c1db4001b05270006c216c001b06870006c2594001b02d50006c2204001b03030006c0a9407d5) (ReplayFast.packedGroup 3 0x13d836b804f60156013d800f804f602f607a88020c23ec008306850020c0e5c008303930020404d603fa01358371804d6045a0135809e804d60362013580d6804d60f3e013583d5804d60f5201358338804d60b8a0135836e804d60a8e013580f7804d603da013583b4804d60366013580db804d60b1201358293804d610b60135800c804d6026a01428099c1534026704810099c0fb4026701510099c00b4026700cb0099c0334026706d70099c00ec026700210099c0e4c02670685022a400360e3e000d838d8003605f6000d83048003600d2000d838c8003601ba000d830880036000a000d838e800360202000d8006804ce026e013380998054e0b7e015382768054e07fe015384128054e005a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd8034800360266000d807080036008a000d8023800360a72000d830880036001a013581d1804d601de01358028804d600aa01358029804d600ce01358065804d6019a0135809e804d6026a015382018054e00820468809ec0ffc027b00410233404d603fa01358371804d6039e01358066804d60ab60135809a804f6021a013d8020804f608c6) (ReplayFast.packedGroup 1 0x360e32000d838e800360202000d8002800360e36000d830480036073e000d80218003601ba000d838f8003605f6))))
def a5 : List (Nat × Nat) := [(6,0xe203e01c00c105702a413208003f01c40d406002000f0070030017808003e017), (10,0x1f008003e81e40ec071037816c07c03c01d80e005401a), (12,0x5f010007d03a01b00b803c), (26,0x70030417c0bb05c02a412207e03e0180080018), (32,0x11006082e013a09a04c8258120030010006002200e), (52,0x6082f81760b80548264122040), (67,0xbe03801980c105f02f01700a904c824010007e03a01c40ca06002000f0058010), (70,0xb802000e20680328134060011), (72,0x7102bc0ae03f018009c03c01800bc05402000f806802e00e), (79,0x1d58afa1c4070030415c0a905102640fc07203881bc0d4064030014008003c01800bc04402000f806802e011), (82,0x1c405701f80e2060027013407803001780a804402000f806802e011), (85,0x5c010007103701a009a030), (89,0xff07c03801820be05e02e015209004001e40ec071037019c0c004d02000f807603701800bc04c010), (134,0x3e01c00cc06082f81780b8054824010007e03c81d80e407103701a80c004001f00ec07003701800bc04c010), (153,0x1c00cc06082e015c09904b02400e206001f00c005e026011808003e018), (155,0x1f00e0066030415c0a904802000f0071037018007c030017809804001f), (159,0xbc05601f008003c81d80e806002b0150070018), (160,0x5c02d808003e01c40dc06a034019006002c), (161,0xe0066030417c0bc05c02a40fc07c030013008002c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5100aac119c02ab02a500aac23ec02ab06f300aac0bfc02ab039700aac0f0c02ab038300aac1b5c02ab050100aac088404390153838c8054e0e3a015380808054e074a0153840981b12025f00050097c06b4025f00870097c0544025f01b10097c00b4025f071f0097c1844025f071b0097c1824025f07190097c1c74025f01010097c0e94025f07a30097c1e94025f079f0097c04f4025f00710097c01b4025f053b0097c0144025f00550097c014c025f03c50097c1ea4025f06710097c05d4025f001f0097c15f4025f058f0097c1b5c025f01390097c07c4025f08090097c2244025f01b30097c04bc02a703c300b5404f602a2013d8039804f601a6013d801d804f6007a013d81c9804f6072e013d8011804f612ca013d816a8206a021b07190086c1c74021b055b0086c0404021b071f0086c0e94021b00e30086c03a4021b00ed0086c01c4021b00ef00654021e09de008782118021e0902008782128021e0906008782768021e0e420087849a8021e0b720087837c8021e0e9a008783aa8021e113a0087837d8021e0e5a0087837f8021e0e0e07028007c1c7c001f071b0007c0bec001f06090007c01a4001f000d0007c1844001f00050007c1c64001f071d0007c0404001f03a50007c0fec001f04070007c1004001f03ef0007c24a4001f03ff0007c1c84001f06fd0007c1c04001f07050007c1c24001f070b0007c2274001f074d0007c0434001f03d10007c06b4001f000f0043c16e4010f05c30043c065c010f0087009ec04f402a7007100a9c01b402a706e300a9c03bc02a700f300a9c0f1402a700df00a9c1b2c02a700cb00a9c101402a7022d010f4021e0172008781138021e122e00868086c0fbc021b09290086c1bf4021b07010086c1c14021b07090086c1c2c021b089d0086c1d34021b03ff0086c1004021b07210086c0fec021b010d00a9c076402a705b900a9c060402a705c300a9c065c02a708a900a9c02ac02a7023700434043607de010d8494804360dfa010d8380804360e0a010d8384804360e16010d844e804360e9a010d81ff804360802010d839080436021a015380458054e0b72015382e18054e027a06e28007c1c7c001f071b0007c0bec001f06090007c01a4001f03ef0007c24a4001f06fd0007c1c04001f07050007c1c24001f070b0007c2274001f074d0007c1454001f03ff0007c1004001f07210007c0fec001f06110007c1c64001f071d0007c156c001f01010007c06b4001f00c30007c2574001f05b90007c238c001f05c30007c065c001f084d0007c04f4001f01e90007c003c02a7014f00a9c19d402a701cd00a9c08dc02a7091700434003e0782000f838c8003e03b6000f82e18003e0062000f80178003e0e3e000f838d8003e05f6000f83048003e00d2000f81f28003e07da000f81fd8003e0742000f81d78003e0e3a000f82ad8003e07f2000f812c8003e0d1a000f81f58003e02a6000f82bf8003e02ba000f80b08003e0f1a000f800780556071e0155808e805560ab201558012805560a86076e80a9c1c7c02a7071b00a9c0bec02a7060900a9c01a402a703a100a9c0f0402a703f900a9c096402a7068d00a9c0fac02a7071d00a9c184402a705c300a9c04f402a7071900a9c076c02a703fb00a9c065c02a7003100a9c00bc02a703e500a9c0ffc02a703ed00a9c1b7c02a7089900a9c217402a7058700a9c021c02a702250378404f603f6013d811c804f6122e00868006c1c6c001b06090006c1c7c001b02fb0006c0014001b07190006c1c74001b01010006c0f4c001b00430006c0374001b00e10006c0034027b0449009ec113c027b0135009ec028c027b01a9009ec0644027b067d009ec073c027b022d009ec06fc027b0151009ec0fa4027b0035009ec170410f501358455804d60dfa01358380804d60e0a01358384804d60e160135844e804d60e9a01358225804d6089a01358390804d6089e01358002804d608920135838d804d60c120135838f804d605f60135838c804d60e3a01358080804d600de013581f4804d6005a013580a8804d601a201358062804d6039e013580fe804d60d2201358371804d602f605b88068c145401a301ad0068c257401a305b90068c238c01a306e30068c08140119006f8455801be0dfa006f8380801be0e0a006f8384801be0e16006f844e801be0e9a006f8225801be089a006f8390801be089e006f8493801be006a006f821d801be0b82006f80cd801be02d2006f800c801be0472006f8371801be03de006f80bd816e2001b07190006c1c6c001b00dd0006c010c001b039f0006c1824001b071f0006c0bec001b00050006c1c74001b01010006c0f4c001b00690006c003400df00a30037c06a400df01370037c032400df00cd0037c073c00df006f0068c0e8c01a300510068c019c01a300d1009ac0104026b0463009ac0544026b019100df4034607f600d181f580346015600d1834280346030e00d1812c80fe200df07190037c1c6c00df00dd0037c1c7400df01010037c003400df00a30037c06a400df00c90037c07f400df00d70037c073c00df00d30037c034400df00050037c1c7c00df02fb0037c182400df00690037c04dc00df05a50037c168c00df059d0037c0e7c00df00430037c04cc00df00e10037c011400df00470037c14e400df06110037c0e9400df03d30037c209400df02090037c16d400df02110037c070400df01bf0037c061c00df01350037c01bc027b013d00a9c054402a7014d00a9c0d140285013d8002804f60e36013d8304804f60a72013d81cf804f60e32013d8023804f60086013d8022804f601c2013d838e804f60202013d806e804f60266013d809b804f60192013d8068804f603fa013d81e9804f6039e013d80e0804f6030e013d809a804f607f6013d81fc804f60cde013d812c804f60122013d8342804f60f32013d81f5804f60dba013d836d8016a026b002f009ac00b4026b03fb009ac0fe4026b0259009ac1a14026b03eb009ac1b7c026b0215009ac00940d0d) (ReplayFast.packedGroup 3 0x3a500b0c021c02c3013d00b0c01c402c3006d00b0c0e8c02c300ef00b0c014402c3005500b0c0f1402c300cb00b0c05d402c300cd00b0c1e9402c306d700b0c115402c30397047d40556001e0155801680556001a0155838f805560c220155838d805560c120155817d80556000a0155838c805560e3a0155808080556074a01558086805560a960155804480556017e015580aa805860302016183718058603ee016181028058603f60161811c8058600e20161804680586122e0161807980586127a014280aac06b402ab002d00aac1c7c02ab071b00aac0bec02ab060900aac01a402ab061100aac001402ab071d00aac021c02ab012f00aac16ec02ab05bf00aac141402ab015300aac0e8c02ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18100b6c05ac02db007100b6c03bc02db00f300b6c032c02db01cf00b6c035c02db022d00b6c023402db091700b6c24f40285016b80c0805ae0c22016b8304805ae05f6016b805c805ae0392016b845d805ae122e016b80468050a02c301ad00b0c06c402c3002d00b0c1c7c02c3061100b0c1c6c02c3060900b0c1c6402c3071d00b0c040402c3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x71b00aac0bec02ab060900aac01a402ab000d00aac184402ab000500aac1c6402ab071d00aac040402ab03a500aac055402c305bd00b0c037c02c301db00b0c058402db) (ReplayFast.packedGroup 0 0xaac003c02ab002d00aac1c7c02ab))))))
def a6 : List (Nat × Nat) := [(6,0x3880f8070030415c0a904001f80e206002000f0070030017808003e017), (7,0x1c407c03801820ae054826410007e03c81c40d406002000f0070030017808003e010), (55,0x7c03801820be05d82e015209804882000fc07603881a80c004d02000f0070018), (67,0x38019806a03301900c004c), (104,0xeac70307c02000f207603881bc0d404d01c00c005e011), (134,0x71015c07601c00c005e026010007c02c00e), (151,0x1c407c03801820ae054824010007e03c81d80e407103781a80c806001800bc04402000f8058022006), (154,0x1c407c03801820ae054826010007e03b01c40d406002000f0070030017809803e018), (158,0x8f83801820bc05c02b815209003901c40de064030013407c030017808002200e), (169,0x1c405701e80e204001e00c005e02a010007c03400e), (170,0x1c407c03801820ae054826410007e03c81c40de06a030010007803801800bc04001f), (181,0x23e0e006603041760b705702a410007e03c81c40ca06002000f807603701800bc02200e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3af0072c1c7c01cb06110072c1c6c01cb06090072c0bec01cb00050072c1c6401cb071d0072c156c01cb01010072c0f4c01cb002f0072c00c401cb00c30072c058401cb088d0072c249c01cb016f0072c05dc01cb00f90072c0f1c01cb059f0072c060401cb05c30072c065c01cb084d0072c076c01cb00e5007ac14ec01eb00f3007ac014401eb0055007ac10ec01eb046d007ac062c01eb0987007ac22e401eb0383007ac087c01eb0783007ac088c102900e5838c803960e3a00e5808080396018600e582ad803960b8600e584268039603b600e581ec803960b3e00e581e3803960e3e00e5838d8039605f600e5830480396124e00e5830880396111a00e5806080396006200e580178039607a200e581d780396074a00e5807f80396117200e5809a80396101600e583c180396031600e5840c8039600ea00e58072803d601ea018d804781bba0317046d00c5c0e0c08d50135838c804d60e3a01358080804d60e36013581ef804d610be013581c6804d612ce01358105804d600ea013580fb804d6044e013583dc804d60032013580ac804d602d20135820581e6a01ff0927007fc184401ff088d007fc102401ff0453007fc00d401ff043b007fc0e0c01ff0169007fc217c01ff0019007fc082c01ff0225007fc1b7c00b500f9838c803e60e3a00f982ad803e6001e00f9838f803e60e3600f9817d803e60c1200f98308803e6000a00f98006803e602c200f98446803e6124e00f980d6803e6005e00f98018803e6018600f980b7803e602ee00f9807c803fe0a7600ff8079803fe00a200ff821d803fe08ce00ff8236803fe0f5200ff81c1803fe0a7e00ff8235803fe0b8200ff80cd803fe043e00ff8111803fe0ed600ff82908013a01f30719007cc1c7401f3055b007cc003c01f3071f007cc1c6c01f302fb007cc182401f30611007cc001401f3000d007cc058401f3088d007cc249c01f301ad007cc00bc01f30031007cc030c01f3016f007cc05dc01f300c1007cc0ebc01f30101007cc0e9401f30135007cc16f401f301db007cc1e7401f30171007cc03e401ff00ff00c5c061c031701e500c5c1bbc0317007500c5c01340317004b00c5c14fc031703930009405de0a9201778249805de087a0177822a805de07060177829e805de091e017782e0805de0336017780b4805de0ed60018807cc1c6401f301db007cc16f401f3071f007cc1c6c01f302fb007cc182401f30927007cc184401f3088d007cc06b401f3071d007cc040401f303a5007cc05c401f300ff007cc1bbc01f30077007cc01d401f300f900bbc07dc02ef022700bbc1b1402ef07b900bbc056402ef01e300bbc05e402ef019b00bb405e607ba01798405805e610da01798236805e60706046a80bbc006402ef020b00bbc05a402ef040b03d5403fe0b7a00ff80d6803fe0f4a00ff80d8803fe0ab600ff81e2803fe127200ff80ba803fe0b0a00ff82cb803fe0f5200ff8362803fe0a7e00ff807b803fe01fe01778118805de00b6017783fe805de12f601778236805de06da046a80b8c1c6402e301db00b8c16f402e3071f00b8c1c6c02e302fb00b8c182402e3092700b8c1c7402e3040900b8c00d402e3043b00b8c170402e3019b00b8c250402e3016900b8c08940031013580d6804d6036201358007804d6001a0135838c804d60e3a013582ad804d602020135838d804d6074a0135809a805c601c601718072805c601d20171807f805c603fe01718117805c60dde01718362805c60b2e017182df805c602e2017780d9805de02e60177828e805de08aa0177845a805de0a7a004c80b9c16fc02e7071900b9c260402e707a500b9c170402e7080900b9c24e4003101718071805c603fe01718072805c6109a017183dc805c60b8201718405822d202df071900b7c1c7402df055b00b7c040402df042300b7c120402df044900b7c13d402df04ed00b7c021c02df046300b7c0e0c02df03c700b7c060402df05c300b7c014402df053d00b7c13cc02df084d00b7c21f402df019500b7c076c02df08b904034058601860161801880586005e016180d680586075e0161838c805860e3a016182ad805860202016181f48058607f6016182008058607de016184948058607da016181ff8058607ca01618390805860dfa01618380805860e0a01618384805860e160161844e805860e9a0161828a805860b72016184ae805860302016182e180586032e01618426805861172016181ec8058603b6016183c18058602c2016f802a805be0f36016f84c3805be02b2016f840a805be03e601e880b0c0f9402c303ff00b0c0fb402c303e700b0c101c02c300c100b0c00c402c3002f00b0c06c402c303d100b0c1c7c02c3061100b0c1c6c02c3060900b0c0bec02c3071900b0c1c7402c3010100b0c055402c303f300b0c0b5402c3030100b0c0e0c02c3040500b0c217c02c3020b00b0c0f7402c3079b00b0c0efc12c10155838c805560e3a0155808080556122e015582ab805560172015584b3824c2001f000d0007c1c7c001f06110007c1c6c001f06090007c0bec001f00050007c1c64001f071d0007c0404001f03a50007c0f4c001f00690007c003c02ab002d00aac055402c308cd00b0c058402df018100b7c248402df00ab00b7c070402df019900a140586005a016180b680586074a0161838e805860e3e0161838c8058602020161846680586074201618002805860ab6016181e98058602c2016f8069805be00e2016f81d1805be01de016f8028805be122a016f8043805be02a2016f836b805be037e016f81cb805be0046016f81e7805be0d3e016f847d8116a02c303d300b0c254402c300c500b0c031c02c3008b00b0c022402c3009b00b0c021c02c3015100b0c02ac02c301bf00b0c061c02c303cf00b0405b60e32016d838e805b60202016d838f805b6074a016d8039805b6019a016d8038805b601de00c680b0c054402c303af00b0c1b5c02c3003b00b0c0e5c02c3001700b0c007c02c3039300b0c1a7c02c3001100b0c104c0f05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7581d7801d601f200758408801d60196007580a9801d601be00758037801d600ea016182e080586002a0161833d8058602ae0161807f8058603360018807fc05a401ff06dd007fc102c0f55007583ce801d600ea00ff803b803fe031600ff80bc803fe0a360818807cc0b6c01f30077007cc06b401f303af007cc184401f30609007cc0ec401f3009b007cc259401f305ed007cc0b4401f302d3007cc0f3c01f30397007cc09e401f302b9007cc0f2c01f3064b007cc230c01f308ad007cc062c01f3053d002e403d6080200f581f7803d6125200f581ff803d60e4200f5837e803d60b7200f58380803d60e9a00f58382803d6113a00f5838581c2201cb01ad0072c06c401cb000f0072c003401cb) (ReplayFast.packedGroup 2 0x1d60e320075838e801d60ab600758007801d60e3e0075838d801d605f600758304801d60c22007580d6801d601ea00758446801d6000a00758043801d6124e007580bb801d6103a007581d2801d601ca00758006801d6020200758038801d6044e007580fb801d601a6))))
def a7 : List (Nat × Nat) := [(7,0xe203e01c00c105702a413208003f01e40e206a030010007803801800bc04001f), (58,0xe203e01c00c105702a410007e03c81c80e206f03501900c004001e00e006002f010007c034010), (114,0x3880f8070030415c0a904001f80f207103781a80c004001e00e006002f010007c02000f), (122,0x38012006a03301900c0010), (127,0x5e01f00e004e02000fa07903b01c80d406603201800ba05a02b0134070022), (154,0x7102020f807b03c01dc0e004e026010007e03e81e40e807203601a00c005602680f007002a011008003e01a00c802800c004), (170,0xe203fc1ec0ee03f01c40d806501800bc05a02a010007c034019), (182,0x38811105701b806002f010007c02c00e), (183,0xe204041f00e0066030413809804001f80f207103501980c004c01e00e004c02000f8058014006), (184,0xe203801820a904c024410007e03c81dc0e206a03301900c004d02000f004402000f8060014006), (185,0xe205f02f011e04001f80f607903601a80cc064030017c09c03c011008003e016), (187,0x4041c00c104e026010007e03c81c40c004d01e00e0064023), (197,0x80838018209c03f01f00c001c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12e807fc1c7401ff0055007fc14ec01ff08b5007fc0f1401ff071f007fc03bc01ff0719007fc040401ff010d007fc032c01ff01db007fc033c01ff0175007fc013401ff054103cc403a608a600e983658114201cb002d0072c1c6401cb071d0072c040401cb03a50072c0f7c01cb05c10072c066c01cb021f0072c089c01cb02210072c08b401cb02390072c01b401cb06d70072c032c01cb03c50072c1b6401cb001f0072c152c01cb00890072c1e3c02e900758016801d607360075838f801d60c220075838d801d60c120075838c801d60e3a00758080801d6074a00758038801d601f2013c8012c0034004b071f0012c1844004b071b0012c1824004b02fb0012c0014004b07190012c1c74004b01010012c0e94004b03d30012c01d4004b00250072c060401cb00e50074c233401d309210074c02ac01d301c10074c0664028500e58012803960b8600e580c0803960b3e00e5838c803960e3a00e5808080396000a00e5838f803960e3600e5817d803960c1200e5830880396001a00e5803a80396009600e5800780396006600e58072803a6111a00e98493803a601d200ff80cb803fe015600ff80e3803fe039200ff80e7803fe040a00ff8371803fe03d200ff806f803fe019200ff8078803fe01de00ff843c803fe0d2600ff80c5803fe006a00ff8405803fe116a00ff829e803fe02ca005a8074c00c401d3002f0074c00cc01d305c30074c060401d305a10074c167c01d303c70074c1c6401d3071d0074c156c01d3071b0074c108c01d304490074c13d401d304630074c05bc01d303830074c014401d3053d0074c02f401d300df0074c13cc01d308410074c0654117100e580c080396078e00e5838f803960c2200e5838d803960c1200e5817d803960e3a00e581f48039607f600e5820380396080200e581f78039607fa00e580cb80396015600e5836880396115200e580e480396040a00e5811b8039602a600e5837180396127a00e581ec8259a004b07190012c1c74004b01010012c0014004b071f0012c1c6c004b02fb0012c1824004b06110012c0034004b00750012c012c004b000f0012c0e94004b00b30012c2234004b09270012c0b6c004b00870012c009401cb08cd0072c02ac01cb03cb0072c01bc01cb00d30072c01c401cb00510072c062c01cb05c10072c066c1195006f81d7801be018a006f8063801be075a006f804d801be057e006f82f6801be0be2093e8012c1c64004b071d0012c156c004b071f0012c1c6c004b02fb0012c1824004b06110012c0404004b00b30012c2234004b09270012c021c004b01770012c00bc004b00310012c01bc004b005d0012c009401cb053b0072c03cc01cb00510072c1ea401cb018b0072c14fc01cb03df0072c170401cb019b0072c087c01cb02230072c1dac01cb05210027401760b76005d82df801760a0a005d8233801760706005d829e801760a02005d80cd8017602d2005d810f80176044a06f08025c156c0097008b0025c2454009701d90025c05ec0097009b0025c038c0097084d0025c0744009705c10025c02ac02850025801880096005e0025838f800960e360025817d800960c120025838c800960e3a00258080800960c220025805980096124e0025844680096075e002582ad80096010e002580bb8009600de0025802580096031600258405800960a7a002583d480096004a005d802e8039600c200e580e380396009a00e5802780396015600e580f3803960a4207608025c1e74009700310025c1c6c009707190025c0f7c009705c10025c066c009700e50025c037c009700e90025c21e40097021f0025c061c009701e50025c088c0097004d0025c012c01ff053f007fc0e4c002500e982e0803a6006200e98017803a6006600e9838c803a60e3a00e98080803a60e3e00e98078803a6041600e9833e803a601a600e88072c00cc01cb019b0072c039401ff05c1007fc0f7c01ff0031007fc00bc01ff0719007fc1c7401ff055b007fc040401ff071b007fc038c01ff00bd007fc217c01ff020b007fc03a401ff01f7007fc089c01ff06e1007fc006401ff0157007f403a60f4a00e9838c803a60e3a00e98080803a6074a00e98377803a6078a00e980ba803a60b0600e98357803a60db200e983d4803a603e600e9829f8013201cb05c10072c0f7c01cb07190072c1c7401cb01010072c0e9401cb00e90072c07fc01cb022f0072c1bbc01cb0173010f401be0e32006f838e801be0ab6006f838f801be0e36006f817d801be0c12006f8308801be111a006f8493801be02ee006f80b8801ba016703fb0059c101c016700f50059c022c016701d90059401d6001e00758006801d60e3e00758308801d60e3600758304801d605f600758002801d60e3a0075838c801d6074a007580d8801d6035a00758072801d600ea0161829d8058601e6016180288058600aa016180b0805e602f2018d844680636124e018d80c5806360876018d846b8230202f3018100bcc167c02f3071f00bcc184402f3071b00bcc182402f302fb00bcc001402f3071900bcc1c7402f3010100bcc0e9402f303e900bcc0fec02f308f100bcc065c02f3093d00bcc054c02f303b30476405860e3e01618308805860e36016183048058605f60161838c805860e3a016182ad805860202016181d280586010e0161807a80586111a016184938058602ee016180c58058608ce016181ef805860b82016180cd805860f4a0161810f80586044e0161811c8058600da016181e28058610120174803ac039400eb000d003ac1c7c00eb0611003ac1c6c00eb0609003ac0bec00eb0005003ac1c6400eb071d003ac040400eb03a5003ac0f4c00eb0071003ac01dc00eb00b9003ac072400eb00f9003ac01d402c3018100b0c22ec02c3091700b0c050c02c3019700b0c06ec02c3015300b0c223402c3092700b0c00d402c3018b00b0c14f402c306ad00b0c04ac0d0d015382038054e080a015381f98054e07060153816a80c0201f305bd007cc16fc01f3010d007cc02fc02a5) (ReplayFast.packedGroup 3 0x12f817d804be074a012f8224804be09ea012f8478804be0d96012f849e813ca01ff01ad007fc06c401ff03d1007fc009401ff000f007fc003401ff071f007fc1c6c01ff02fb007fc001401ff071d007fc021c01ff0075007fc14ec01ff00ef007fc03cc01ff0051007fc015401ff0053007fc039401ff00ff0097c0f54025f05050097c10b4025f04f70097c119c025f05010097c0e0c025f03670097c1a2c025f032f0097c19840d0100ff8002803fe035a00ff8043803fe036200ff81e8803fe005a00ff81cd803fe0e3e00ff8308803fe0e3600ff8304803fe05f600ff838c803fe0e3a00ff8080803fe074a00ff809e803fe00da00ff81e2803fe01d200ff807f804be0a96012f8044804be01be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x71b0072c0bec01cb00050072c1c6401cb071d0072c040401cb03a50072c0f4401cb01b10072c03fc01cb059f0072c060401cb05c30072c05ac01cb00710072c01b401cb053b0072c03bc01cb00f30072c015401cb00530072c0f1401cb012f0072c023401cb00e500b0c081402c300e900b0c22d403d1012f80c0804be0b3e012f838f804be0e36) (ReplayFast.packedGroup 0 0x72c009401cb002d0072c003c01cb000d0072c1c7c01cb))))
def a8 : List (Nat × Nat) := [(18,0xe203e01c00c105702a410007e03c81c40d406002000f0070030017808003e010), (37,0x7c03801980c105f02f01700ae05482000fc07903881b80ce06002000f807603801b80c005e016), (46,0x4041c00c104e02000fc073038818009a03c01d808003e019), (55,0x12e07403801700b005702a40dc06a03301900c003e01d80c005e00e), (58,0xe203801820ae05481c40de064030013408003c01c00c005e02000f806802c011), (89,0x7c03801980c105f02f01700a904802000fc07903881b80d4064030010007c03b01b80c005e010), (114,0xe203e01c00c105702a410007e03c81c40de06a030010007803801800bc04001f), (116,0x3b81c00de06082f817609803f01f00c0018), (124,0x71015c07303881bc08003c01c00c005e02000f806802c00e), (169,0xe006082f81780b805482400fc07c0300100058010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fb0007c0e141119000d838f800360c22000d838d800360c12000d817d80036000a000d838c800360e3a000d808080036074a000d80068003e001e002580d480096004a00358016800d6104e00358466800d611a200358069800d601ae00358038800d6074600358028800d6009600358278800d6006a00388025c0f4c009701910025c0544037d003980d4800e60146003981e9800e608c6003980a1800e6032600398350800e60162003980df800e60ac6003981cb800e60072004b847d8012e009e0448801ac06a4006b018f001ac170411910025800680096000a00258012800d609e2003580258100a004b000f0012c06a4004b071d0012c028c004b03cd0012c0034004b071f0012c1844004b071b0012c1824004b02fb0012c0014004b07190012c0404004b03a50012c0f4c004b0025001ac0644006b0035007fc209c01ff08cd007fc034c01ff00d7007fc06fc01ff0071007fc03cc01ff0051007fc1dfc01ff0125007fc016c01ff00b1007fc054c01ff088d007fc249c031500b181d9802c200b705c10464400d60e3a00358051800d6004a003580c8800d60b4a0035838f800d60c220035838d800d60c120035817d800d60e3200358080800d607a600358019800d6005e00358018800d601fe0035808c800d6111a00358493800d600d20035801a8016e1016005b80c58016e00a2005b829e8016e0056005b80308016e00ee005b807b8016e009a005b83498016e0d8a005b8108822d20057005b0015c00ac0d0d011981e6804660e3e01198308804660e36011983048046605f60119838e80466080e011982008046607de011981f38046607fa011982028046602a6011981c18046606ce011981d98046605fe0119809880466025e011981f58046600a201188098c197c026306610411404be0e3e012f8308804be0e36012f8304804be0bee012f8340804be0d06012f814a804be069e012f82f88181a023303b3008cc0f94023305a7008cc1c640233071d008cc156c02330101008cc0fac023307eb008cc009c0233078f008cc200402330803008cc1f74023307df008cc0f1402330211008cc1b6402e900ff8018803fe005e00ff80d4803fe0e3a00ff8051803fe0b4a00ff82d3803fe075e00ff838d803fe0c1200ff838f803fe05f600ff838c803fe0ab600ff8080803fe07be00ff8104803fe0b8200ff844d803fe10be00ff810f803fe121a00ff81e5803fe030e00ff829d803fe00a200ff802a803fe047200ff81d6803fe01be00ff833d803fe01fe011984938046605b6011982308046604ae02ba807fc0f0401ff0223007fc0fe401ff03eb007fc00f401ff03e9007fc055c01ff0159007fc1e6c01ff0987007fc1dac01ff05210027400f60742003d812c81a32004b071f0012c1844004b071b0012c1824004b02fb0012c1c64004b071d0012c0404004b04f50012c0fec004b088d0012c249c004b03830012c118c004b04f30012c0144004b018f0012c0824004b05c1042f4003e001a000f80028003e0e32000f838e8003e0202000f838f8003e074a000f81e98003e001e0025827e800960916002582178009609e200258012800f60096003d8201800f6026e003d8016800f602a2003d8045800f60112003d8466800f602da003d801e803fe037e00ff800b803fe003e00ff80cb81ea20097042f0025c142c009704fd0025c1c7c009706110025c1c6c009706090025c0bec009707190025c1c74009701010025c2234009709270025c01a4009708b30025c0e0c009704690025c113c0097019b0025c01440097053d0025c05a4009706f10025c0184009700770025c08940097004d0025c1bb4009700190025c086c009703c10025c1abc0097058b0025c057c0097020b03cb40096000a002580078009609e20025828580096001a0025838f800960c220025838d800960c120025817d800960e320025838e800960202002581d28009607a2002580128012e0806004b80168012e009600ff8072803fe0a1200ff8459803fe0d9600ff8180803fe078a00ff816a803fe00da00ff825c803fe017209168072c001401cb04f10072c065c01cb04030072c054401cb002d0072c10c401cb048d0072c0ebc01cb071f0072c184401cb071b0072c182401cb02fb0072c1c6401cb071d0072c040401cb03a50072c0f7c01cb05c70072c233c01cb08210072c19d401cb09170072c0f2c01cb01830072c12e401cb04e50072c0b5401cb05ed0072c0c0c01cb08af0072c0ae401cb03b10072c096401cb08ff0072c0b4c01cb026701584012e000a004b80078012e09e2004b80068012e004a004b82018012e02a2004b80168012e035a004b80d88012e07a2004b82178012e0a16004b82458012e09fa004b81d78012e0e3e004b83088012e0e36004b83048012e05f6004b838c8012e0e3a004b80808012e074a004b83d28012e0f3e004b803a8012e027a004b802a8012e00a6004b80368012e0ce2004b81e28012e0d96004b80ba8012e0a12004b82c98012e0336004b80868012e0112004b83d48012e003e004b836b8012e0272004b80e18012e0262004b833a8012e023208928012c0f44004b050b0012c1c7c004b06110012c1c6c004b06090012c0bec004b07190012c1c74004b055b0012c0404004b03a50012c2234004b09270012c01a4004b08b30012c11a4004b044f0012c05a4004b00510012c14f4004b06ad0012c1bc4004b00c30012c0304004b00770012c039c004b00f70012c038c004b06c50012c0f6412cd000f80068003e0e3e000f83088003e0e36000f83048003e05f6000f80028003e0e32000f838e8003e0202000f81d28003e07a6000f800780096004a004b80168012e01ca004b8025803fe119a00ff80b6803fe000200ff80c0803fe124200ff8055803fe038200ff80cc8050a0003039b0000c0f4c000300870000c0544000306d70000c06fc0003003b0000c0e5c000300170000c008c0003001f0000c0f3c0003069f0000c11cc000304b50000c104c000304410000c00040f51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11983498046604360119800c804660d5e011981e2804660416011982e4804660f320174807fc0f6c01ff071b007fc182401ff071f007fc0bec01ff0407007fc100401ff03ef007fc22dc01ff03fd007fc0d5401ff08f9007fc1fd401ff088b007fc0dac01ff065d007fc192401ff033b01b2400e6000a0039838f800e60e360039817d800e60c1200398308800e6001e003981ed800e60e320039838e800e6020200398021800e601ba0039801a800e6004a00398019800e6036200398337800e6039e00c4801ac1844006b088d001ac01a40d35002581ed800960e3600258304800960e3e0025817d80096080e002582008009607de002581f380096116e002581f480096105e03fc8007c13d4001f) (ReplayFast.packedGroup 2 0x1760336005d81ef8017607b6005d838f801760c22005d838d801760c12005d817d801760e32005d838e801760202005d807f80176111a005d84938017600d2005d801a80176070a005d802e80186086e00618236801860a7a006180b4801860056006180308046600ee0119811280466009a))))
def a9 : List (Nat × Nat) := [(0,0x5c02200e0066030415209804001c40dc06a03301900c0030017808002200e), (6,0x1c407c03801820ae05482000fc071030010007803801800bc04001f), (7,0x7c83801980c105f02f017007e0300130080010), (18,0x3880f9070030412007e0300138030010), (21,0x8e027009a03c0100074034014), (26,0x30417c0bb05c02a412207e03c0180080018), (28,0x1c407c83801820ae05482000fc0710360180080030017807c02e010), (30,0x3601920c105c02a413a099), (37,0xb802000e206e0358134060011), (45,0xbb05702000fa07903701b007c03b01800bc03600e), (46,0xe203e41c00c105482000fc07d038818009c04d02000f007002000f806802c010), (88,0x4b00d803c01800b405400c), (114,0xe203e01c00c105702a412008003e81e00e20650300100078030017808003e016), (127,0x3880f9070030415209003f018009c010), (152,0x4001fe0fd07a83c819e0be05b828812407e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75803a8056601de015980b08056609760159825e8056606ce015981aa80dfa00eb071f003ac184400eb000d003ac00e400eb00ff003ac055c00eb03db003ac22cc00eb071b003ac182400eb02fb003ac0c0400eb02d5003ac04e400eb0151003ac027c00eb002d003ac1c6400eb071d003ac040400eb03a5003ac01d402b3007100acc02e402b301c900acc245c02b3067500acc12ec02b304bd00acc0f2c02b3065900acc0d5406c90157801c8055e001a0157807f8055e02a20157804f8055e005a0157838c8055e0e3a015780808055e0e3e015781d28055e07a6015780cd8055e02ae01598466806fa02af000d00abc00e402af00ff00abc027c02af019b00abc018402af002d00abc0e6c02af03db00abc1c7c02af061100abc1c6c02af060900abc0bec02af071900abc1c7402af010100abc0e9402af03d100abc055c02b303a300acc14ec02b300ef00acc03cc02b3005100acc056402d708db00b5c0bfc02d7030100b5c0b5402d7015f00b5c058402d708e700b5c12d402d7096500b5c0d5402d7093d00b5c0dec02d7022700b5c0f1400d9016180118058601620161805a81b5a02bf071b00afc182402bf071f00afc0bec02bf02a500afc11b402bf040d00afc115c02bf082f023240566035a015980d4805660336015980a880566005a015981cd8056607b60159838f805660c220159838d805660c120159838c805660e3a01598080805660bee015981d28056607a6015981c2805660926015982828056608da015980ac8057e0d36015f84738057e11c2015f825e8057e0bda015f84578057e0796015f81af8057e067e015f80dd8057e0c0e015f846a8057e038a015f81ce81bb202b3019b00acc0f7c02b308fb00acc1bcc02b3039700acc0f0c02b306d700acc08840435015780068055e00720157807f8055e0336015780a88055e013e015780168055e0736015781ed8055e075e0157838d8055e0c120157838c8055e0e3a015782ad8055e02020157838f8055e074a0157803a8055e00e2015782d08055e0b8e015780398055e0172015780698055e0392015781138055e00320157836b8055e00760157848b8055e0cea0157849e8055e02d2015780b38055e002e0157800f8055e0726015781e58055e0b5a015780c18055e01e2015783b28055e1022015780658055e0a6e015781ce8055e075a015783c88055e057a0157815d8055e0742015783018055e0bda015784738055e095e015781c28055e06aa0696807fc00b401ff03db007fc1c7c01ff0611007fc1c6c01ff0609007fc0bec01ff0005007fc1c6401ff071d007fc040401ff03d3007fc13bc01ff0423007fc120401ff04f5007fc109401ff0483007fc13b401ff005d007fc0e1401ff0355007fc23e401ff0935007fc1c8401ff0301007fc1be401ff02d5007fc1d5401ff04b1007fc1bec01ff06ff007fc1c0c01ff0707007fc1cb401ff089d007fc1d3401ff00ff00abc13cc02af036700abc196402af037f00abc1a0c02af03cf00abc194c069d00ff81d0803fe005a00ff81cd803fe0e3200ff838e803fe020200ff81d2803fe11ba00ff846f803fe11a600ff82ab82412013f0039004fc00b4013f039b004fc0034013f03db004fc1c7c013f0611004fc1c6c013f0609004fc0bec013f0005004fc1c64013f071d004fc0404013f039f004fc010c013f00dd004fc0174013f0151004fc027c01ff08b3007fc0c0401ff02d5007fc04e401ff0119007fc06c401ff00ff00abc03bc02af005100abc032c02af00cd00abc1b5c02af003b00abc008c02af03930344404e6079e013980cf804e609760139825e804e606ce0139832c80dda01ff0719007fc1c7401ff0101007fc1c6c01ff0609007fc0e6c01ff039f007fc010c01ff00dd007fc04bc01ff00ff009cc02940273009b02204027e0e32009f838e8027e0202009f80028027e0e36009f83048027e0072009f81cd8027e073e009f80218027e01ba009f80978027e0e3e009f80068027e005a009f802e8027e02a2009f80228027e0a72009f81ef8027e0336009f808c8027e0352009f80d68027e013e01398077804e601e601398029804e6019601398066804e6045a0139836b804e6127a0139810f804e6003e013982dd81ea2025f0133021e4046607a60119806280466039e01be804fc1c6c013f071d004fc1c7c013f0719004fc0404013f0005004fc0034013f0039004fc00b4013f0043004fc0174013f0611004fc1824013f02fb004fc06c4013f009f008cc0c04023302d5008cc03fc0233043d008cc11040233009b0052403fe074a00ff838f803fe0e3600ff817d803fe11b600ff838c803fe01ba00ff8021803fe073e00ff81cd803fe0c1200ff838e803fe020200ff8099803fe014a00ff804d803fe097a00ff820a803fe08ea00ff8417812ca013f01a9004fc06c4013f0039004fc1c6c013f071d004fc1c7c013f0719004fc0404013f0005004fc0034013f002d004fc010c013f005d004fc0544013f0539004fc0f6c013f0611004fc0e14013f069b004fc124c013f0507004fc10e4013f0495004fc1414013f00a5004fc1c84013f0935004fc027c01ff03b1007fc026c01ff00f1007fc24f401ff04bd007fc088401ff02d5007fc17b401ff06d7007fc0e5c05a5005d81cd801760c22005d83048017605f6005d82778017609ea005d8212801760906005d822480176070a005d84178017605fe005d81808017609d6005d81528017605aa005d80d880176029a005d823180176114204b0801cc0034007303db001cc1c7c00730611001cc1c6c00730609001cc0bec00730005001cc003c0073005d001cc22cc0073088d001cc03fc00730153001cc067c00730039003040176000a005d838f801760e36005d817d801760c12005d830880176001a005d8007801760e3a005d80cd801760072005d80308017601fe005d802e80466111a011984938046600a2011981c2811b200c307190030c1c7400c301010030c1c7c00c303a50030c00cc00c301b10030c23340cdd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x71d003ac1c7c00eb0719003ac040400eb0005003ac003400eb056d003ac15bc00eb00db003ac00e400eb002d003ac017400eb02fb003ac182400eb0035003ac036400eb0561003ac157c00eb055d003ac184400eb03a5003ac113c00eb050b003ac123400eb0431003ac13fc00eb0137003ac0f4400eb01b1003ac13e400eb0075004fc1424013f08b3004fc0d9c013f06cb004fc04c4013f02ff004fc0f14013f0681004fc0a94013f006d004fc0f0c013f0469004fc01dc0de10075827e801d602a200758016801d60e3e00758308801d60e3600758304801d60e320075838e801d60202007581d2801d607be007580cd801d6104200758072801d6119e00758350801d6027a0075833a801d6097200758038801d607960075816a801d60bda00758077822ba00bb005d0278400e60e3e0039838d800e605f600398304800e6006a00398308800e6000a00398201800e6001e00398012800e6116e00398030800e60602003980cd800e605aa01388006c1c7c001b06110006c1c6c001b06090006c0bec001b07190006c1c74001b01010006c0e94001b03d30006c0034007303db001cc00e400eb002d003ac027c00eb00ff003ac054400eb0157003ac22cc00eb0301003ac0b5400eb0139003ac01d402b308cd00df401d60e3e00758308801d6001a0075801c801d601fe007580ab801d607b600758459801d60e3600758304801d605f600758180801d605aa0075809c801d6005a0075838e801d607a2) (ReplayFast.packedGroup 0 0x3ac1c6c00eb))))
def a10 : List (Nat × Nat) := [(6,0xe203801820ae05482000fc071030010007803801800bc04001f), (28,0x3880e006082b815208003f01e00e206002000c005e02000f806002c010), (46,0xe006603041760b705702a40fc078038818009804001f00ec06002f010006002200e), (48,0xe202b8100071036013c09a030017808003e016), (58,0xe203e01c00c105702a410007e038818008003c01800bc04001f), (140,0x2b810007103701b00a003e01800bc04c00e), (151,0xe006603041700ae04b02400e206001f00c005e026011808003e018), (156,0x8003e41c00bc05d82b00fc07c03881b40c004d), (175,0xe204001f20f2070030414209903f018009c01c), (176,0x1c40d804d01e00c005e02d015008002200e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe583aa803960eb600e58380803960e0a00e58384803960e1600e5844e803960e9a00e58072803fe122a00ff8454816e201cb04110072c128401cb046f0072c1c7401cb009b0072c00c401cb002f0072c1c6401cb055b0072c0f4401cb01ad0072c23ac01cb085b0072c055401cb03d903f44036e0b8200db80188036e005e00db838c8036e0e3a00db82ad8036e020200db824b8036e08e600db825a8036e082600db80428036e031200db847b8036e113600db80ec8036e106e00db80498036e013200db80e58036e0d2600db80558036e078a00db81e88036e01820844804fc1704013f019b004fc0f7c013f0719004fc1c74013f055b004fc026c013f08fd004fc217c013f046f004fc1adc013f04a1004fc11c4013f04a3004fc1044013f0209004fc082c013f0935004fc1c84013f06f9004fc1d54013f075b004fc1c04013f0705004fc1c24013f070b004fc2274013f074d004fc0174013f0915004fc22a40b71005d828a801760136005d81e980176035a005d84ae801760b72005d842d8017611c6005d83f680176122e005d83bb80176029e005d80fd8017602360898801cc00340073071b001cc18240073071f001cc0bec00730719001cc1c7400730101001cc010c007300dd001cc00e400bb005d004fc1294013f0403004fc21c41095005d801c801760e32005d838d8017601ba005d802180176000a005d800680176001e005d80cd8017607be005d838f801760c22005d83048017605f6005d838e801760202005d804880176087e005d81f880176111e005d8440801760136005d802e8027e0196009f80798199a012305c10048c1c640123071b0048c0384012300dd0048c14e40123071d0048c04040123071f0048c0624012308e50048c07bc012302050048c07e4012306750048c20d4012308c70434401760b82005d801c801760e32005d838d8017601ba005d802180176000a005d800680176001e005d80cd801760e3e005d8308801760c12005d817d801760e3a005d808080176074a005d84798017600ba0091847280246018a009180c48024603fa009184478024601360852802ec1c6400bb071b002ec038400bb00dd002ec0174012304970048c12d40123082d04b240176035a005d80d8801760e32005d838e801760202005d82e080176117a005d838d801760136005d847e8017611da005d80488017608de005d825081e9200730719001cc1c6c007300dd001cc011400730043001cc0e7c00730539001cc00340073071f001cc184400730609001cc0bec0073071d001cc04040073002f001cc019c00730039002ec129400bb04fd002ec122c00bb0403002ec212c00bb044f002ec218400bb088d002ec026c00bb090b002ec21cc00bb0859002ec11a400bb02550342400e600ce00398017800e60e320039838d800e601c20039806e800e6008a00398021800e6008e0039829c800e6000a00398006800e6001e0039838f800e60c2200398304800e605f60039838e800e602020039802e800e611e60039801c8223200bb05c1002ec1c6400bb071b002ec038400bb0043002ec1c7c00bb0611002ec182400bb02fb002ec0ecc00bb005d004fc01d4013f0189004fc07bc013f02050055401d6111e03f0802ec019c00bb002f002ec1c6400bb071b002ec038400bb00dd002ec011400bb0043002ec14e400bb071d002ec040400bb01a9002ec06b400bb00c1002ec017400eb043d003ac210c087d005d806080176035a005d80d48017600ce005d8017801760e32005d838d8017601c2005d806e80176008a005d802180176073e005d829c801760e3e005d8308801760c12005d817d80176000a005d838e801760202005d8440801760266005d842180fc2007305c1001cc066c0073071b001cc18240073071f001cc0bec0073071d001cc23cc00730039002ec017400eb0497003ac215c00eb0189003ac032400eb00f1043c401760e3a005d82e080176121a005d80cd801760136005d847e80176113e005d833e801760942005d810580176039e005d801a8017602f600aa801cc1704007303df001cc1c74007301a9001cc06b4007300c1001cc00540073085f001cc16fc00730035001cc125c0073082d04b2400d60b820035838c800d60e3a003582ad800d611fa00358237800d610b6003583f4800d60d42003583d4800d60f56003582a381d9a001f071f0007c1844001f071b0007c1824001f02fb0007c1c64001f071d0007c156c001f01010007c13d4001f049d0007c0fec001f000f001ac0214006b056b001ac2234006b04f1001ac0e0c006b0189001ac13cc006b05c1001ac23f4006b089b001ac12c4006b0881001ac0b64006b0449001ac0c0c006b0043001ac0a9c006b084d001ac118c006b01d9001ac14f4006b0087001ac154c1071000d838f800360c22000d838d800360c12000d817d80036000a000d838c800360e3a000d808080036074a000d8006800d60aba003582b6800d60ade0035806d800d601b20035801c800d6005a0035802e800d602a20035803a800d6006a009f84598027e11b6009f817f8027e0602009f816a8027e0272009f80308027e0232009f81e88027e013e00e580388039600da00e5802880396078a00e580af803a2013f071d004fc01cc013f00b9004fc1b5c013f06a1004fc0084013f015f0220400d600ea0035838d800d60e3a0035838f800d60e3200358080800d6000a00358006800d60ada003582b7800d601b60035801c800d6005a0035802e800d601b2003582b0800d60aba00358308800d60c120035817d800d6074a003581ef800d6033600358410800d600c200358350800d6006a009f846d8027e0602009f816a8027e097a009f820a8027e08ea009f82598027e105e0440801ac1c7c006b071b001ac0bec006b0609001ac00d4013f0611004fc1c64013f071d004fc0404013f03a5004fc0e14013f069b004fc124c013f0437004fc1414013f04bd004fc0b54013f0303004fc1f9c013f02a5004fc2354013f046d004fc00840fb1) (ReplayFast.packedGroup 3 0xdb838f8036e0c2200db838d8036e0c1200db817d8036e0e3200db838e8036e020200db81e98036e11e600db84468036e071a00db806d803fe074600ff829d803fe01de00ff8079803fe00a200ff810f803fe044600ff8115803fe045a00ff8072803fe11fa00ff8350803fe016200ff8237803fe08b200ff82b1803fe0aaa00ff81cb803fe0f0600ff84be803fe102a08e88072c125c01cb04b50072c021401cb08290072c25940cf900db82e08036e006200db80178036e033600db81ef8036e0e3200db838e8036e0ab600db80808036e01b600e5804d8039611fa00e5804f8039610be00e58237803960d6e00e582508039608e200e5825180396082200e5810480396126a00e58390803960df2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x133842f804ce04160133807f804ce11020133816c804ce08120133821e804ce06060133843b804ce054e043a807fc1c6401ff071d007fc040401ff055b007fc213c01ff0407007fc0fb401ff03e5007fc03d401ff0847007fc251c01ff009903494036e0b8200db80188036e005e00db801c8036e000a00db80068036e001e00db80cd8036e07be) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x133817d804ce0c1201338308804ce07660133803a804ce11ee013380ec804ce03120133844d804ce010a01338427804ce006201338017804ce07be013381e8804ce0182) (ReplayFast.packedGroup 0 0x4ce0e320133838e804ce0ab601338080804ce0b820133838f804ce0e36))))))
def a11 : List (Nat × Nat) := [(6,0x7101c00c105702a410007e038818008003c01800bc04001f), (7,0xe203801980c105402000fc071030013008003c01800bc03e010), (26,0x3880f807002b015008003e81e40ec07203881b00d406603001680ac03c01c00c005e02d0150048014006), (28,0x7101f00e006082b810007e03e81c40c004001e00e006002f010007c02e010), (46,0x75638182b010007903a01c80e206f03601a80c005a02680f007603801800bc05a02200c0048014006), (58,0x70030417c0bc05c02a00c004001600a0030010), (72,0x7101f00e005702a010007d03c81c40d806001e00e006002f014807c02e00e), (79,0x3880e005702b015008003e81e40e206002680f807803801800bc05a01a00c0058014006), (109,0x1c407c03801820ae05602000fc07d03c81c40c004001e00e006002f010007c02000f), (114,0x12e07002b015008003e81e80e206001f00f007003701800bc05802a), (127,0x1c407c03b81c00be054024010007e03e81e40e206a033018009c03c01c00c0054029013008003e01a00b0040014006), (153,0x7101f00e006082b415008003f01f40f207103781b00c004e02000f0070030017808003e01a00c005802000f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf980d6803e601fe00f9807c804f6109e013d81d0804f6026a013d8446804f605b2013d8405804f60606013d8153804f602ee013d80c5804f610c6013d8028801c201ef00c5007bc073c0155008f838f8023e0e36008f817d8023e0c12008f83088023e0e32008f80068023e0072008f801a8023e0e3a008f80028023e001e008f80308023e010a008f80c48023e01ca008f80758023e0202008f81d28023e07a6008f80198023e01f2008f81d08023e026a008f84468023e05b2008f81818023e054e008f80c58023e00a2008f829e8023e0056008f803b8023e01ce008f807b8023e038e008f83778023e011e00aa809ac1c7c026b0611009ac1c6c026b0609009ac0bec026b05f7009ac101c026b0401009ac0fbc026b03e7009ac0ff4026b0405009ac0e0c026b0367009ac04c4026b02ff009ac0c04026b083f009ac1a04026b0683009ac0a54026b02cd0303403e60e3e00f98308803e60e3600f98304803e605f600f9838e803e6026a00f98203803e607d200f98202803e601f2013d81c1804f600a2013d817f804f6054a03ea809ac2234026b08810458403e60e3e00f9838d803e605f600f98304803e60c2200f98030803e60e3200f9801c803e60e3a00f98080803e6080e00f98202803e601f2013581c1804d606ce0135803b804d60fe60884807fc1c7c01ff071b007fc0bec01ff0609007fc184401ff0061007fc1c6401ff0039007fc010c01ff00e1007fc221401ff00f9007fc223401ff08810458403e60e3e00f98308803e60e3600f98304803e605f600f982fb803e60e3a00f98203803e6080200f981f7803e607ce00f981f4803e607fa00f98202803e6070600f981b3803e6026200f9817f803e6060200f98340803e60d0600f98152803e6078600f98166803e607d600f98378803e6073a06068075c0fcc01d704bb0075c12f401d70383044640396033e00db82a78036e012600db805d81a8200c3068f0030c223407e1003982b5800e60ade04a4801ac0014006b000d001ac003c006b071f001ac1844006b071b001ac1824006b02fb001ac1c64006b071d001ac0404006b03a5001ac036c006b0035001cc129400730403001cc021400730871001cc12e40073084b001cc0b6400730303001cc0a9c00730469001cc0144007301690356400d601b600358002800d6001a00358007800d603360035801c800d600c2003581ef800d60e320035838e800d602020035838f800d60e36003581d2800d60b8200358465800d6117a003580d6800d6006a00e58072803ae01de00eb8079803ae00aa00eb810f803ae044e00eb8116803ae047200eb8036803ae019600eb81e2803ae101200eb82a5803ae010a00eb806f803ae02ea00eb8250803ae129207a48072c0ecc01cb05c10072c066c01cb071f0072c184401cb071b0072c182401cb02fb0072c1c6401cb071d0072c040401cb03a50072c01c401cb08c30072c062401cb0139003a400d6074a003580cd800d60e3e0035838e800d60b8200358465800d6035a0035838c800d602020035845e800d607be0035838d800d601d60035829d800d601de00358079800d600aa00358029800d6043e00358113800d6045a0035811c800d600da00358065800d601ca00358404800d6010a00358044800d601be00358250800d201d703a50075c066c01d7071f0075c1c7401d705c10075c232c01d701ad0075c1c6401d701010075c0f7c01d708210075c22f401d7071b0075c01c401d700f90075c089c01d708c30075c22ec01d7021f0075c062401d709650075c03c401d7046f0075c104401d706a10075c02c401d708110075c006c10b500db80028036e001a00db80078036e033600db801c8036e00c200db81ef8036e0e3e00db83088036e0e3600db83048036e05f600db838c8036e0e3a00db80808036e005e00db80188036e01b600eb8252803ae09fa00eb8245803ae085e00eb8201803ae010a00eb804a803ae097200eb8425803ae110200eb816c803ae015200eb8181803ae054e00eb8234803ae00a200eb829e803ae02d200eb8015803ae00ee00eb8073803ae044a00eb849d803ae043600eb81058201a012b0085004ac156c012b090b004ac2154012b0861004ac153c012b01a9004ac06b4012b00bb004ac03ac012b013b004ac0614012b01b7004ac20cc012b0095007fc038c01ff079f007fc1e9c01ff051f007fc148c01ff03d9007fc078401ff0677007fc16040ce100db80188036e005e00db801c8036e000a00db80068036e001e00db80cd8036e07be00db838f8036e0c2200db838d8036e0c1200db817d8036e0e3200db838e8036e020200db82e08036e01b600ff807f804d60a7601358079804d600a20135810f804d6045201358099804d607e20135822c804d605b20135815380c0a026705c10099c156c026700850099c213c026701890099c23dc026700930099c20d40267089b0099c0764106d00ff806d803fe0b8200ff8002803fe001a00ff8007803fe033600ff801c803fe00c200ff838f803fe0c2200ff838d803fe0c1200ff817d803fe0e3200ff838e803fe020200ff8099803fe027200ff8042803fe031200ff807f804d610f201358055804d601e2013580e78032201ff0719007fc1c7401ff055b007fc040401ff05c1007fc1c7c01ff071b007fc0bec01ff0609007fc184401ff019b007fc04e401ff08f7007fc076c01ff01d9007fc0f6401ff0189007fc226c01ff03a1007fc021401ff00a9007fc213c01ff0031007fc00bc01ff03d3007fc0f4401ff00c1007fc03fc026b088d009ac0b64026b0303009ac0a9c026b0177009a404e607e20139816c804e6060601398153804e608b20139829e804e602d201398015804e6044a00188099c036c026703b30099c1704026700050099c00340267000f0099c066c026700390099c01840267071f0099c18440267071b0099c1824026702fb0099c1c640267071d0099c0404026700750099c0214026701890099c04cc02730879009cc02ac027300f1009cc073c0191) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xff842c803fe020200ff8485803fe035200ff804d803fe0a0a00ff821b803fe092600ff81ed803fe0e3600ff8304803fe006600ff8017803fe006200ff804a803fe008600ff8033803fe10ea00ff834d803fe103e00ff819181a3201f302e1007cc22dc0601008f82548023e07e2008f81c282232006b000d001ac1c7c006b0611001ac1c6c006b0609001ac0bec006b0719001ac00e4006b00350047c023c01f30403007cc22cc1119008f838c8023e0e3e008f838d8023e05f6008f83048023e0c22008f80068023e0072008f801a8023e00c2008f80428023e000a008f80078023e0e3a008f82ad8023e0202008f81d28023e07a6008f80c48023e01ca008f80758023e011e00f9807b803e60362) (ReplayFast.packedGroup 2 0xbb838c802ee0e3e00bb838d802ee05f600bb8304802ee0c2200bb8047802ee010a00bb81ed802ee0e3a00bb8080802ee07a600bb807c802ee111a00bb81c2802ee097a00bb8438802ee070a00bb825e802ee0e3200bb8042802ee0e3a00bb842a802ee017600ff8495803fe072600ff82b5803fe10c2))))
def a12 : List (Nat × Nat) := [(26,0xe203e01c00c105702000fc0710300100078030017808003e010), (28,0x1f00e00540180072037), (48,0x70030417c0bc05c02a00fc07c0300100050010), (71,0x7c83801820be05e02e015007e0300100050010), (74,0x15007e03e81e00e4071027013407c03c01d80e006e03001780b405202200b0048014006), (93,0x7101f20e006082b81580a803f01f40e20600268100078030017808003e010), (109,0x5401c40d806801e00ec07003001780b4052026), (114,0x5401c40d004d01e00ec07003001780b4052026), (117,0x70030417c0bc05c02b00fc07c0300100058010), (123,0x2b810007103701a009a03e01800bc04c00e), (124,0x7803801820be05e02e015c0ac05402400fc0780300100060010), (153,0x12807c038015008003e81e40e206001f00f007603801b80c005e02900b0048014006), (154,0x3880f0070030415c0ad054027813009003f01f00c004e02000c0040010), (156,0x70030417c0bc05c02b415008003e81d00d806002681000780280100068032010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca807cc1c6401f3071d007cc040401f30189007cc021401f3002d007cc03dc01f301ad007cc06a401f301b1007cc1c7c01f303a5007cc219401f30071007cc01b401f300ef007cc015401f303c5007cc032c01f30175007cc073c01f3008d03d24039e0e3200e7838e8039e020200e780c48039e010a00e780168039e006a00e780688039e01ee00e780d68039e035200e780d88039e07a200e7801c8039e073600e7838d8039e0c1200e7838f8039e05f600e780028039e074a00e7829c8039e073e00e780218039e01c200e780978039e105a00e780528039e0b7600e782828039e0a0200e780f78039e0d9600e780fb8039e078a08668068c1c6401a300850068c00e401a3002d0068c1c7c01a3071b0068c0bec01a300050068c1c7401a301010068c0e9401a304ef0068c108c01a304810068c13d401a304250068c120c01a304ed0068c13cc01a307210068c219401a309350068c0e0c01a303670068c1be401a307550068c1bec01a306ff0068c1c0c01a307070068c1cb401a3089d0068c1d3401a300d10073c043401cf006d0073c0f6401cf03c501be40346031200d1838c80346010a00d1838e80346020200d1838d8034601c200d1843480346105a00d182b28034601fe00d180498034601aa00c4802fc003400bf0025002fc00d400bf0719002fc00e400bf002d002fc1c7c00bf0611002fc1c6c00bf0609002fc0bec00bf0005002fc1c7400bf0101002fc0e9400bf049d002fc1a3c00bf046f002fc12a400bf06b7002fc128400bf0471002fc128c00bf0411002fc129c00bf02ff002fc24d400bf0721002fc0d9c00bf06f9002fc1d5400bf075b002fc1c0400bf0705002fc1c2400bf070b002fc227400bf074d002fc017c01a3008b0068c037c01a300dd0068c02ec01a308cd0068c02ac01a3004b0068c06040b7100bb80d48034200bf04a9002fc00b400bf071f002fc1c6c00bf02fb002fc1c6400bf071d002fc040400bf03a5002fc017c0177010d005dc0f640177037f005dc0df4017703d1005dc0f14017700c5005dc034c00d9005f80a88017e0822005f82508017e08de005f80168017e0736005f838c8017e0e3a005f80808017e0e36005f81d28017e008e005f80218017e01c2005f821f8017e054a005f822c8017e00a2005f80108017e0dae005f83ec8017e0fa6005f802f802ee03e200bb836d802ee02ca0058801ac1c64006b0039001ac00b4006b039b001ac0014006b071d001ac0404006b071f001ac0e94006b0035005dc1294017704f1005dc13f40177048b005dc10bc01770085005dc242401770151005dc066c01770119005dc06c4017701a9005dc06b4017707a7005dc02940177010d005dc0f64017701e1005dc164c0177006d005dc01cc017706d7005dc00ec01770017005dc007c0177000303d4402960e3200a5804280296005a00a5838e80296008a00a580488029600a600a58050802920123039b0048c20dc012307a90048c001c0123001f035e401de02a2007781e9801de0376007780e1801de03960077836b801de01260077800b820da006b0719001ac00e4006b002d001ac1c74006b0101001ac1c7c006b071b001ac0e94006b05c1001ac22f4006b0035003bc021400ef0189003bc242400ef00770048c05440123019b0048c024411890077838c801de010a0077801c801de000a0077838e801de0e3600778211801de090200778276801de010e00778434801de03b2010c801ac00b4006b0719001ac1c74006b0101001ac1704006b08bd001ac00e4006b0005001ac1c7c006b071b001ac0e94006b049d001ac11bc006b06b7001ac1284006b0471001ac128c006b0411001ac0544006b019b001ac24d4006b0721001ac240c006b06f9001ac06b4006b0755001ac1d6c006b0701001ac1c14006b0709001ac1c2c006b089d001ac1d34006b00d1001ac16e4006b00e1046040096001a0025838f800960c220025838d800960c120025817d8009607a60025801a8009607b600258012801de116600778446801de080e00778202801de01f2007781aa801de06ce0077832c801de0fea007781bf801de06ca0077835c801de07a20077832780d4a004b07190012c1c7c004b071b0012c0bec004b06090012c1844004b000d0012c00d4004b008f0012c15ac004b00850012c0f6c004b00050012c003c004b071d0012c0404004b03a50012c0f7c004b019b0012c02ec004b0025003bc223400ef0881003bc0b6400ef0385003bc1a6c00ef0303003bc124c00ef0437003bc141400ef0043003bc0a9c00ef00a9003bc11b400ef0051003bc14f400ef0169003bc00ac00ef06ad003bc01dc01cf00e7009ec0894027b002f009ec00c4027b093b009ec086c027b020b0403400960e32002582b580096010a002581ed800960e3600258304800960e3a00258080800960e3e00258203800960802002581f78009607fe0025849480096116e002581aa800960e420025837e800960e0200258382800960e120025838580096113a002583a680096004a013d8484804f601fe013d807b804f60796013d80bf804f606ca013d807a804f607ae08bc8012c0fbc004b09290012c1bf4004b07010012c1c14004b07090012c1c2c004b089d0012c1d34004b03ff0012c1004004b07210012c1c6c004b04070012c0d54004b03db0012c22dc004b03e70012c066c004b03df0012c1c64004b056b0012c0214004b071f0012c1844004b06090012c0bec004b071d0012c0404004b05f70012c0f4c004b00330012c00bc004b00310012c0ff4004b0025009ec20bc027b07f5009ec010c027b00a9009ec0f74027b036b009ec20a4027b00ff009ec04f402ab00a300aac19f402ab01cf00aac08b402ab077f00aac06fc02ab0123010d404f607de013d8494804f60dfa013d8380804f60e0a013d8384804f60e16013d844e804f60e9a013d81ff804f60802013d8390804f607ca013d81f6804f61066013d8395804f60156013d839b804f6038a013d82fa824ba01ff0515007fc25741209) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc50073c034c00d9002180a8800860e320021825280086010a002182178008609160021827e800860072002180168008607360021838e8008602020021802180086089e002181528008608d20021802880086004200e7836b8039e0fa600e7804b8039e019a00e782b18039e018a00e784138039e012600e780d88039e035a00e780c28029200bf000d002fc009400bf0035002fc1c6400bf0039002fc00b400bf071f002fc1c6c00bf02fb002fc1c7400bf055b002fc040400bf005f0073c021401cf01890073c034401cf00f70073c0f4401cf00e7007cc213c01f3010d007cc0f6401f301db007cc04f401f300f900aac10dc02ab080b00aac10cc02ab036701bf404f60a9a013d841a804f601aa) (ReplayFast.packedGroup 2 0x10c00940043002d0010c00340043071f0010c18440043071b0010c1824004302fb0010c0014004307190010c1c74004301010010c0e94004300390010c00d40043005f0010c1294004304f10010c142c004305090010c22cc004300850010c0d9c004302ff0010c008401cf010d0073c0f6401cf037f0073c0df401cf03d10073c0f1401cf))))
def a13 : List (Nat × Nat) := [(16,0x7101f00e006082b810007e038818008003c01800bc04001f), (18,0x7101c00c105702000fc0710300100078030017808003e010), (59,0x5402000e407103601a80d006602680e006002f0148098044020009004401c006), (72,0xa803901a80cc06402680e006002901300880400120088038014006), (82,0x71015c0a803f01c80e206a03301900c004e02680f007003001780a404402000f805c024011), (93,0x75638183e010007903b01c40de04d01c00c005e011), (104,0x7101f00e006082b815008003f01f00f2071030013006002f014808003e011), (127,0xeac70303881bc0c802f), (158,0x1f00e005702a00e206001f00e006002f014809804600e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e4800bc1c7c002f071b000bc0bec002f0609000bc1844002f000d000bc0e9c002f0303000bc0b54002f081d000bc0bfc002f0005000bc1c64002f071d000bc0404002f08b7000bc0fec002f0407000bc1004002f03ef000bc0ffc002f0929000bc0fcc002f03db000bc15bc002f0383000bc1c84002f06fd000bc067c002f0405000bc1c04002f05c1000bc1c14002f0709000bc1c2c002f089d000bc1d34002f00170010c23b4004308bd0010c03fc01650017838f8005e0e360017817d8005e0c12001781d38005e103a001781f78005e12520017837e8005e0e02001783828005e0e12001783858005e113a001783a68005e0c220017817f8005e116e001782038005e0706001782028005e0b82001781fd8005e06060017816a8005e07e6001780cf8005e0e3a0017804d8005e0802001781ff8005e0e42001781ed8005e07ca001781f68005e0e32001780808005e005e001780188005e00c60017842f8005e04120017800b80086115200b2800bc1454002f05c1000bc067c002f009b000bc0f4c002f01ad000bc03fc002f095d000bc216c002f0181000bc1fb4002f0917000bc1ddc002f022b000bc04a40031000d838d800360c12000d8002800360e32000d838e800360202000d81d28003607a6000d80068005e004a001781cd8005e005a001780108005e07b60017801a8005e010a001782b58005e00be001784598005e01ce001780a88005e008a001780868005e0b7a001781ec8005e00e6001780368005e12220017807b8005e0232001780b68005e01a6001781e58005e02fe001780c88005e0dae0017801d8005e00e2001781b28005e002e0077800f801de00060077829d801de0cb20077824781ea200db07190036c021400db056b0036c054400db00730036c00b400db010d0036c0f6400db05bd0036c0e9400db071f0036c1c6c00db02fb0036c236c00db03db0036c1c7400db01010036c06c400db01a90036c06b400db014d0036c1e9c00db006d003bc160c03c1007381e9801ce030a007382a9801ce032e007380dd801ce039600928036c06b400db01a90036c0f6400db05bd0036c054400db002d0036c0e6c00db03a50036c1e9c00db00f90036c078400db01b30036c164c00db006d0039c01cc00ef0099003bc1b5c00ef003b003bc024c00ef0017003bc000c106d004581e980116000a0045802f8011601ce004580a8801160e320045801a80116010a004580168011607360045838d801160c120045838e8011602020045838f801160a72004581cf80116008e0045802180116008a00778097801de00ee00a5848880296114e00a5807b80296023200a5806680296029200a580bf80296030a00a580c8802960dae00a580528049e002e0127800f8049e024e014783df8051e0f0e014783518051a00ef0719003bc1c7400ef0101003bc001400ef071b003bc182400ef039b003bc00d400ef0085003bc0e7c00ef0043003bc04bc00ef0045003bc14e400ef03d3003bc017c00ef00e7003bc15ac00ef002d003bc06c400ef01a9003bc06b400ef00a5003bc167c00ef0185003bc065c00ed00e781ed8039e116600e7838d8039e0c1200e7838f8039e05f600e7827a8039e09e600e781aa8039e06ce00e7832c8039e06fe00e7847a8039e06ca00e7834b8039e079600e7832780d0200bf0719002fc00d400bf056b002fc021400bf03db002fc00b400bf071f002fc1c6c00bf02fb002fc001400bf071d002fc040400bf03a5002fc242400bf005f0073c054401cf019b0073c046401cf01b10073c06a401cf01ad0073c029401cf010d0073c16f401cf03d90073c039c02ab08db00aac053402ab07a700aac03e402ab058300f0405360c12014d817d805360752014d82a680536081e014d824980536090a014d806580536105e014d80678053601aa014d8496810f201f303d9007cc16f401f30151007cc00b401f3039b007cc0e9401f307a7007cc078401f30593007cc01b401f30073007cc072401f306d7007cc00ec01f30675007cc005c01f3001f007cc000c106500e782de8039e033600e780a88039e005a00e781cd8039e074a00e781c28039e092600e7821b8039e109200e780368039e00e600e780e48039e0dae00e7801d8039e0cea00e7800b8039e003e00e78001820ca014b07190052c15ac014b00850052c0e6c014b071b0052c1824014b071f0052c0bec014b071d0052c0404014b05390052c0e7c014b00430052c04bc014b00a50073c141401cf044b0073c0e141061005f80168017e0e32005f80428017e0ad6005f838e8017e0e3e005f80808017e1212005f81ed8017e0e36005f83048017e05f6005f80028017e09de005f82118017e0902005f827a8017e084a005f82418017e09da005f83908017e070a005f81aa8017e126a005f837c8017e0eaa005f837d8017e0dfe005f83818017e0e0e005f83968017e113a005f83a68017e01fe005f84888017e114e005f80e78017e09be005f834b8017e07ae005f832e8017e0cb6005f845e8017e1046005f844a8017e09d6005f80bf8017e029a0690801ac0f6c006b002d001ac1c6c006b0609001ac1c7c006b02fb001ac0014006b03d3001ac1274006b04a9001ac0544006b0385001ac0d54006b0035002fc129c00bf0367002fc196400bf037f002fc23d400bf0365002fc1a5c00bf03cb002fc193c068100358002800d6093a0035838c800d60e3a00358080800d60e3e0035838d800d6074a003581e9800d603360035801a8017e0232005f80df8017e01ba08cc801ac11bc006b0471001ac1044006b06b7001ac24d4006b06f9001ac1d54006b075b001ac1c04006b0705001ac1c24006b070b001ac2274006b074d001ac1284006b04a3001ac1c84006b071b001ac12a4006b0355001ac0e14006b0609001ac1c7c006b02fb001ac1c64006b071d001ac0404006b03a5001ac0f44006b01b1001ac03fc006b037f001ac0dec006b049f001ac0f74006b03c5001ac20bc006b093d001ac10fc006b0227001ac010c00d9) (ReplayFast.packedGroup 3 0x8bd0036c017c00db00450036c06fc00db01cf0036c08dc00db00c70036c03c4043d005f82e08017e0ade005f81e98017e0302005f80dd8017e039e005f81028017e046e005f80f78017e127a005f806f8017e01e200ca8022c06b4008b056f0022c0544008b03af0022c00d4008b009b0022c008c008b00250022c02c4008b03ad0022c037c008b00b50022c0734008b01fb0022c00fc008b06750022c07b4008b03930022c0f2c008b03c10022c0af4008b06990022c17c411590035825a82592004b009b0012c008c004b00cb0012c035c01610021827a800860962002181c2800860706002182788008609e6002182b7800860b82002180ce80086117a0021847680086010e002180d68008602f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x71834d801c60972007183e5801c60bbe0071804d801c6004600718012801c60162007181d6801c6016a007180e6801c604560071801f801c60cea007181c9801c607960071815e801c60bde00718334801c605220071814f801c611f6007181e1801c60baa0071810d801c607ba02f88036c066c00db03df0036c054400db03d30036c170400db) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6d8010801b602a2006d803f801b600f6006d81d7801b6074e006d8308801b60c12006d817d801b60bee006d81ef801b60336006d8036801c6111200718246801c60862) (ReplayFast.packedGroup 0 0x1b60e32006d838d801b60e3a006d838f801b60202006d8002801b6005a))))))
def a14 : List (Nat × Nat) := [(6,0x3880e006082b810007e038818008003c01800bc04001f), (11,0x7101c00c105702a410007e038818008003c01800bc03e010), (16,0x8083801980c105d82dc15c0ac04001f80e206002600f807803b01b80c005e00e), (18,0x5701b009a03e01e00ec06002f016809802200e), (26,0x7002b00e206f032018005e02c), (34,0x7c03801700b705702b01520a004802000f207403881bc0d806a032018009a03e01e00ec06e030017806002200e), (47,0x1f00bb05b82b810007d03c81c40d806502800f807803b01b80c005e00e), (54,0xe204041f00e006082b81580a904802000fc07d0388180078030017808403e011), (57,0x15008003881940a004d01c00c0052026), (115,0xe203e41e00e0066030415c0a803f01f00c004c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d30036c19fc00db028d0036c0e4c00db025f0036c216400db01bb0036c072c0f8d006581ef8019607a6006582e08019600be0065845e80196002e00658042801960312006580dd80196039e0065811b801960196006580788087a002f046f000bc1adc002f04a1000bc11c4002f04a3000bc1044002f0935000bc1c84002f06f9000bc1d54002f075b000bc1c04002f0705000bc1c24002f070b000bc2274002f074d000bc03fc002f05b9000bc022c023100118002800460e320011838e800460ab600118080800460e3e0011838d800460846001182408004609ea0011824e8004609da001181c280046010a001182b580046121200118278800460b820011845e8004610d20011847b8004603b200868007c0024001f071b0007c1824001f071f0007c1844001f02fb0007c0034001f03a70007c0bfc001f03030007c0014001f07190007c1c74001f01010007c003c002300170008c066c002300110032c019400db03db0036c023c00db03850036c22dc00db00850036c21c400db02d9025e401960e3a0065838c8019600ca006d8252801b60806006d8042801b610e2006d816c812e200cb071f0032c1c7400cb05c10032c22f400cb00650036c239400db01810036c05ec00db01890036c11bc00db06b70036c128400db04710036c128c00db04110036c24d400db07210036c1be400db05b90036c1d5400db074d0036c1d6c00db089d0036c1c0400db070b0036c1c240e090065838e801960b820065845e801960e320065801c801960e3e0065838d80196035a006580108019605b20065801180196010a0065847e8019612120065825a82592004700390011c11bc004706b70011c1284004704710011c128c004704110011c125c004709350011c1c84004708ed0011c1be4004700ff0011c1d540047074d0011c1d6c0047089d0011c1c040047070b0011c1c240e09002181f88008601ea00218042824220023071f0008c1c6c002302fb0008c1824002306110008c0034002303a70008c0c0c002302ff0008c0024002300050008c003c002300170008c1c640023071d0008c0404002300330008c00bc002300310008c01940023006300084005e0e3e001783088005e0e36001783048005e05f60017838e8005e0e32001780308005e1166001780428005e0ad6001780c48005e01ca001780758005e05b2001782038005e070604048008c1c7c002306110008c1c6c002306090008c0bec0023071d0008c1c6400230011000bc0f6c002f008f000bc0e14002f08b7000bc15ac002f0493000bc10dc002f0505000bc0b64002f0095025e400460336001181ef800460e320011838e800460ab6001181e9800460072001181c680046002e001182e0800460022002180108008e05b200238011801b608de006d8250801b60822006d824b801b60136006d8454801b6013e006d842f801b6122a006d8104801b610b6006d83d4801b60d42006d829f81d9a004707190011c00e40047071d0011c0624004708fd0011c02ac004704130011c072c02650021801c8008607e2002181f28008603120021809980086039600aa8008c1c640023071d0008c005c002300c10008c030c00210017801c8005e094a0017827e8005e0916001782178005e08060017804a8005e05b204b88008c06b4002301a90008c0f44002307190008c00e40023019b0008c0f7c0023071f0008c1c6c002302fb0008c1c740023055b0008c17040023085f0008c16fc002303dd0008c082c00230011000bc1684002f0181000bc2134002f03d9000bc076c002f0379000bc005c004302d90010c0084004708fd0011c01cc004705530011c20e4004704150011c104c004704b70011c029c004704b30011c053c004709870011c1b1c004701f90011c0efc1131002182d0800860b820021838c800860e3a002182ad8008608220021824b80086013e0021848b800860aae002184c381d9a002f0719000bc1704002f071d000bc156c002f0039000bc0604002f084d000bc076c002f03d9000bc1684002f03f1000bc0f9c002f03e5000bc2584002f0837000bc01cc002f0839000bc04cc002f03bf000bc053c002f0987000bc07e41131001182e080046035a001180d48004603360011838c800460e3a001182ad8004601ea0011816c8004612ca0011847e8004611d6009e8004c1c6c001306090004c1c7c001306110004c0bec0013000d0004c0e9c001302ff0004c0c0c001300050004c1c640013071d0004c0404001303d30004c0ebc0013081d0004c0b54001300170004c00b40013007b0004c01fc001300210004c0544001300110004c0f6c001303850004c22cc0013069b0004c124c001304390004c1254001304370004c1414001304bd0004c207c0013019b0004c026c001300230004c0094001307cb0004c02c4001303ad0004c0224001300b50004c07340013003f0004c19d4001303930004c0f2c001302bd0004c1a34001305ef0004c0c8c001306690004c2354001303950004c00240fdd0011838c800460e360011838e800460e3e0011808080046000a0011816a80046005a001180108004600fe0011803d80046074e0011803680046031600118458800460bbe00118008801c6008a0071804d801c6033e00718011801c6018e0071806b802c2008b04bd0022c0e0c09750011838c800461166001182b7800460e360011838e800460e3e0011808080046000a0011816a80046005a00118010800460c2200118304800460022004580cb8011611da004583f1812ea002301ad0008c06a4002301b10008c05440023002d0008c0ebc002307190008c1c74002301010008c1c7c0023071b0008c17dc002300350008c026c0023019f0008c008c002300250008c0114002300b10008c152c002300890008c0374002305bb0008c0f5c002300b90008c02d4002301cd0008c03ec0023013b0008c1e740023079f0008c181c0023003f0008c19d40023096f0008c0adc002301870008c0154002300530008c004400e306710038c148c0ced) (ReplayFast.packedGroup 3 0x65838e801960202006582fb80196007200658032801de094a0077827e801de091600778246801de08620077834d801de010a00778484801de0bbe0077808c801de0352007780d6801de0f4e00778036801de073e00778175801de050200778038801de07ae00778303801de0be600778165801de0cd20077814880a8200e303df0038c1c6400e3071d0038c156c00e301010038c1c7c00e303a50038c01c400ef00cb003bc03c400ef00ef003bc087c00ef0227003bc08bc00ef006b003bc038c00ef059300f0401c607be0071838c801c60e3a007182ad801c602020071838f801c6074a00718069801c601da00718116801c601c60071810f801c603c200718079801c60b26006a8036c177c00db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69b0038c124c00e304390038c125400e305050038c12a400e305df0038c021400e3056b0038c242400e301190038c01b400e301a90038c06b400e3039f0038c0bac00e302810038c1e9c00e30071003bc0f5c00ef0607003bc17cc00ef02cb003bc19a400ef02910150401960022006580cd801960e3e00658308801960e3600658304801960e32) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2e10008c00b40023071f0008c18440023071b0008c1824002307190008c1c74002301010008c17dc002300110032c054400cb019b0032c019400e303db0038c0e1400e3) (ReplayFast.packedGroup 0 0x2303d30008c0e6c0023))))))
def a15 : List (Nat × Nat) := [(4,0x3880e006082b815208003f01c40c004001e00c005e01f), (7,0x3880e006082b810007e038818008003c01800bc03e010), (8,0x1c408083801820b105702a014009d04001f80fa07103000f006002f00f8070030011), (11,0x7002b815008003881b00d4064030014007c03701800bc05000e), (16,0x3801760ae054024010007d03881a80cc06001f00ec07003701800bc02000e), (17,0x7c038016e0ae05602a010007903881bc0d806001f00f007603701800bc05000e), (34,0x8083801820ac03f01f00c002c), (54,0x4041c00c105c02a014009d04c825810007e03881b00c005001800a404c018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x718350801c60162007182b2801c602560018801fc0c64007f0257001fc00fc04f5006d81e9801b60242006d80be801b6037e006d82dc801b6039e006d805180322007f0319001f4019e0336006781ef8019e0156006780068019e039a006780e78019e046e006782b28019e0d42006780648019e095a006781d88019e01e2006783098019e0bda0067816b8019e0436006781698019e02d2006781368117a00a704d30029c134400a7019b0029c0f7c00a703f70029c11ec00a7047d0029c106c00a7041d0029c24d400a706f90029c1d5400a706fb0029c1bfc00a707590029c1c2400a7070b0029c227400a7074d0029c135400a704d70029c1c8400a703d10029c03fc00a705c70029c004400a701b70029c16b400a705ab0029c060c00a704cf0029c095c00a703190029c014c00cf027b0033c09fc00cf02d70033c0e5c00cf04ad0033c02bc00cf013b0033c08ac00cf06730033c04b400cf021f0033c0ee400cf05990033c19c400cf01690033c0c4c00cf07890033c117c00cf03070033c0e3c00cf026303344014e0b8e0053826e8014e0e36005381aa8014e0336005381ef8014e07ee0053838e8014e074a005381d38014e007e0053816b8014e095a0053848b8014e0172005381158014e00320053810f8014e02d2005384b38014e08be0053815181112007f03a7001fc095c007f071b001fc182c007f07e7001fc09f4007f027701574004609aa0011826b800460e420011823d8004608fa0011820d80046083a0011849a800460df2001183aa800460df60011837f800460eb200118384800460e160011844e800460e9a0011807f800460b8e0011828a8004612ba001181e8800460336001181ef8004607ee0011838f800460e360011826e8004605fa0011838e8004607a60011800f80046095a001183098004605ae00118008800fe007e005380dd8014e046e0053800c8014e043e005381e18014e02d2005381ee8014e08be005384b98014e04da005383638014e0bca0298801fc0fdc007f03bd001fc053c007f027b001fc095c099d001f82e38007e0336001f848b8007e0aae001f80e68007e0456001f83bb8007e0cea001f809480062002303a70008c13740023071b0008c0d540023019b0008c0f7c002303f70008c0e94002303d30008c0044003f0445000fc0abc003f0277000fc0054003f01bb000fc0724003f0237000fc259c043d001581fb80056077a001580a78005604fa0015812b8133a0023019b0008c1c6c0023060b0008c0f4c002302a30008c1f9c0023045f0008c133c002301690008c053c002300190008c08dc037500098002800260006000982688002603360009838d800260c16000981d78002608f60009823e8002608360009820e80026126a0009837c800260eaa0009837d800260dfe000983ac800260e120009838580026113a000983a68002609aa0009826b800260e420009838e800260e32000981e9800260ade000982e0800260012001181d680046017a001180458004601be0011806180046001e001182dc80046079a001181048004611360011843d800460796001180c380046046e00118115800460f020011826780046037e001180928004604ae001180588004605760011816b812b2001f03db0007c0604001f06e30007c08140155000981ef800260006000981e98002607b6000981c3800260b82000980198002609a6000980028002609a2000980cd8002608f60009823e8002608360009820e80026126a0009837c800260eaa0009837d800260dfe000983ac800260e120009838580026113a000983a6800260a220009826a8002609ae000983908002609ba0009838c800260e3a00098080800260e3e000980048003e121a000f80068003e0302000f80bd816e2001b019b0006c02ac001b08790006c073c001b00f10064400260b820009838c800260ade000981ed8002607be0009828a800260e3e0009838d8002605fa0009838e800260ab6000980808002607a2000980d480026035a000980608002601fe000984ae80026030200098411800260c320009830d80026000e0009800480036109a000d81ec8003603b6000d81bf800360e8e000d81ee800360ea2000d802a8217a001307190004c15bc001303db0004c1c74001301010004c1c6c001300470004c0384001300670004c1d1c0013001503a84001e0e26000783888001e0e7a0007832081caa000700050001c1c640007071d0001c04040007071f0001c1c6c000703a50001c0f4c000702fb0001c1824000706110001c0034000703a70001c0c0c000702ff0001c00240007000f0001c0e6c0007002d0001c01ec0007007f0001c0b840007086b0001c0044000708b30001c1a3c0007080b0001c22c4000703db0001c15bc000700850001c04f4000701890001c0194000701510001c03dc000700730001c06a4000701ad0001c01b4000703cf0001c000c000f05050003c0e0c0a010003838c8000e0e3a000380808000e0312000380428000e005a0003807b8000e035a000380d48000e0ade000380a88000e00e6000382ef8000e07b6000381d98000e07360003838f8000e10ca000380388000e00a6000381d88000e0142000380038000e0722000380018007e0f8e001f804b8007e007e001f81cb8007e11b2001f81508007e059e001f82ee8007e0522001f82f9819a2000f039b0003c20dc000f07a90003c024c000f0007000fc007c00ef0097001f4014e0e32005380428014e005a0053838e8014e0202005380658014e01aa0053807e8014e0126005383e38014e12de005382a88014e00060053802981ea200e301890038c1c6400e300850038c15bc00e303db0038c1c7400e3071b0038c0e7c00e300e10038c21a400e3028d0038c159400e303c10038c024c00e301f90448401b6010a006d809e801b60ab6006d81e9801b600da007180dd801c6073e007180e5801c6039e00718427801c60126007183e3801c60196007182a8801c600060071805081ea200cb04f50032c0e0c09e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x169003bc184c00ef05ed003bc1b1c00ef045f003bc197400ef05e503034018e03a6006380e28018e0e320063838e8018e02020063838f8018e04120063844d8018e0d8a0063848f8018e0ace006381d18018e00a200638031801de095a0077822f801de0c2600778136801de12fa007783768111200cf019b0033c0fdc00cf047b0033c11f400cf041b0033c107400cf09350033c1be400cf07550033c1bec00cf06ff0033c1d6400cf07090033c1c2c00cf089d0033c1d3400cf04d50033c135c00cf07210033c1c7c00cf071d0033c019c00ef0071003bc12b400ef02d7003bc00fc00ef04cf003bc060c00d9007180cd801c607a60071804d801c60cfa007180e7801c601ae00718116801c6037e) (ReplayFast.packedGroup 2 0xef0237003bc073400ef019b003bc0f7c00ef071b003bc182c00ef071f003bc137400ef02fd003bc107400ef04d7003bc11f400ef05f7003bc1c7400ef03d3003bc0f1c00ef05c7003bc245c00ef093d003bc1b4400ef0019003bc12b400ef03dd003bc25cc00ef))))
def a16 : List (Nat × Nat) := [(1,0x1c4070030415c08003f01c40c004001e00c005e01f), (3,0x3ab1c140d4066), (4,0x1c407002b815209104001f80fa079038818008003c01800bc03e00f), (6,0x2ec15c08003e81d00e206e034013407c03c01d80c005e026), (7,0x8003c81d80e206e0328134070030), (8,0x1c407c838019e0c0054823810007e03e81c40de068030013408003c01800bc03e010), (10,0x7003001600a904702300e20600288134080010), (15,0x7202000fa071034019409a03c01d80c005e02d), (31,0xe203e41c00cf06483001600a904f024411c010), (41,0x3880f907003301800a904702000fc07d03881bc0c004e02000f006002f00f8040014006), (49,0x1c40b8838018009104001f40e206b034018009204001e00e006002f015007c02c00f), (50,0x8083801980c103f01f00c004c), (51,0x3880f9070033c1800ae054827811c08003e81c40dc060026810007c03c01800bc04c010), (54,0x1d58e060ae04001c40dc06c034819009203e01d80c005e026), (56,0x4001f40e206e02680f807803b01800bc05a026), (59,0x1c40b883e41c00cf06002a410007e03e81c40ca060026810007802f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53838d8014e0c160053820e8014e08fa0053838e8014e074a0053813e8014e04f6005381cb8014e074e0053813b8014e08be005381578014e00a2005381d08014e00a6005982f68016604ca00598135801660f9a06688029c117c00a704d50029c135c00a707210029c11ec00a7047d0029c106c00a7041d0029c24d400a706f90029c1d5400a706fb0029c1bfc00a707590029c1c2400a7070b0029c227400a7074d0029c03fc00a705c30029c065c00a701a90029c12b400a707fb0029c017400a700b70029c059400b10011826c800460b86001180c080046032e0011826e80046083a0011826b8004607a6001180a780046022e001180dd80046040a001183b9800460dc6001180f4800460756001181ec8004602b6001181bc80046088a00118363800460bc2001183308181a001300030004c0fdc0013071f0004c1c6c001304dd0004c0bf4001300050004c1344001307190004c1c74001301010004c0e940013019b0004c0024002300530008c0d54002300110038c01c4012b05c7004ac2394012b03cb004ac060c012b04cf004ac023c012b02d7004ac12b4012b009b004ac245c012b00d700634023e07ee008f812b8023e0e36008f83058023e075e008f820e8023e08fa008f800f8023e0576008f82698023e075a008f80a58046200e3019b0038c0f7c00e303f70038c11ec00e3047d0038c106c00e3041d0038c24d400e306f90038c1d5400e306fb0038c1bfc00e307590038c1c2400e3070b0038c227400e3074d0038c135400e304d70038c1c8400e3071d0038c1c6400e3008f0038c0b5c00e304ad0038c026c00e30071004ac031c012b008b004ac199c012b020902dc4023e0e32008f838e8023e09aa008f826b8023e0e42008f823d8023e08fa008f820d8023e083a008f849a8023e0df2008f83aa8023e0df6008f837f8023e0eb2008f83848023e0e16008f844e8023e0e9a008f80318023e0796008f81ed8023e07ee008f838d8023e0c16008f838f8023e0bee008f80368023e075a008f806e8023e011202ec8036c1c6400db071d0036c135400db04d70036c1c8400db047b0036c11f400db041b0036c107400db09350036c1be400db07550036c1bec00db06ff0036c1d6400db07090036c1c2c00db089d0036c1d3400db00630036c0f2c00db03f70036c046400db006d0047c052c011f04cf0047c007c09a50063807b8018e0156006380458018e039e00638413816e2002307190008c1c6c0023071d0008c1c7c002301010008c000c002300050008c1344002303f70008c0024002300530008c0f7c0023047b0008c11f40023041b0008c1074002309350008c1be4002307550008c1bec002306ff0008c1d64002307090008c1c2c0023089d0008c1d34002304dd0008c0bf4002304d50008c135c002307210008c0e94002303d30008c0f44002301b10008c03fc002304d30008c004400c703cb0031c060c00c704cf0031c007c00c702d70031c12b400c7009b0031c245c00c700b90031c035c00c7022b0031c032c00c706650031c037400c703dd0031c03cc00c7006b0031c0f1412e5001f812b8007e0e36001f83058007e075e001f801f8007e0572001f82f781f12002301b10008c134c002304d50008c135c002307210008c11ec0023047d0008c106c0023041d0008c24d4002306f90008c1d54002306fb0008c1bfc002307590008c1c240023070b0008c22740023074d0008c03fc002300770008c14540023095d0008c066c002303f70008c1c6c0023060b0008c0ebc0023071d0008c0044003f001f0031c19d400c707c50031c12b400c7014f0031c17cc00c702510031c0b5c00c704cf0031c0cfc0571005380cd8014e08f60053823e8014e08360053820e8014e126a0053837c8014e0eaa0053837d8014e0dfe005383ac8014e0e12005383858014e113a005383a68014e09aa0053826b8014e0e420053826c8014e0b820053845e8014e00a6006384728018e0302006380bd816e200a703df0029c0f4c00a703870029c136400a7019b0029c182c00a703af0029c11ec00a7047d0029c106c00a7041d0029c24d400a706f90029c1d5400a706fb0029c1bfc00a707590029c1c2400a7070b0029c227400a7074d0029c145400a704dd0029c0bf400a704d50029c135c00a707210029c0f4400a701ad0029c03fc00a7095d0029c017c00a709130029c053c00a705ed0029c0b5c00a704cf0029c095c00a706d50029c225c00a702e90029c247400a7036b01bf40026000a000980018002609a2000980cd8002607be000981fb800260e360009830580026075e0009823d8002608fa0009820d80026083a0009849a800260df2000983aa800260df60009837f800260eb200098384800260e160009844e800260e9a0009838f8002609ba0009817e8002609aa0009826b800260e420009838c800260e3a00098080800260bee000981d28002607a6000981cc80026006600098017800260062000982698002600120053826c8014e06aa005380298018e00ce006381d68018e017a006380458018e01b20063806e8018e05da006380318023e0796008f80448023e05ae008f812e8023e095a008f815e8023e0c06008f81d58023e0be2008f81b08023e0da2008f8047802560d42009580c180256045600958267802560cca009581908025607ba00958363825ca011f019b0047c0f7c011f071b0047c182c011f071d0047c0f4c011f05b90047c0f34011f02090047c247c011f01bf0047c2464011f022b0047c1df4011f0123010d40226075e00898352802260576008981b080226049600898129802260c6202848031c00cc00c704d30031c1c6c00c7060b0031c0ebc00c7047b0031c11f400c7041b0031c107400c709350031c1be400c707550031c1bec00c706ff0031c1d6400c707090031c1c2c00c7089d0031c1d3400c704d50031c135c00c707210031c1c7400c700ab0031c01dc00c705b90031c082400c700630044c247c011304cf0044c12b4011302570044c17b41305) (ReplayFast.packedGroup 3 0x70b0024c22740093074d0024c03fc009301970024c14540093095d0024c0304009303d10024c00cc009304d30024c00c40093002f0024c1c7c009304dd0024c0d9c009306170024c0fdc0093071b0024c182c009302fd0024c1c640093071d0024c156c009301010024c17dc009304d90024c15bc009301810024c170c009300110024c133c009302570024c0c64009300530024c0b5c009304ad0024c155c009309170024c1fa4009307770024c02e4009301fb0024c1d9c009303d90024c0384009301db0024c046c0093011d0024c07a4009303790024c1e6c0093078d0024c0f04009303c50024c05740093004903534014e0e32005382b78014e0182005380188014e005e005381cc8014e07ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5381aa80dfa009304d50024c135c009307210024c11ec0093047d0024c106c0093041d0024c24d4009306f90024c1d54009306fb0024c1bfc009307590024c1c240093) (ReplayFast.packedGroup 0 0x49838f8012609ba004981b3801260e360049817e8012607a2004980248014e0702))))
def a17 : List (Nat × Nat) := [(4,0x7101c00ae05482000fc07d038818008003c01800bc03e010), (8,0x1fa0fa07c03b81c80e0067830017c0bc05c02c810007e03881940c004d0248100070030), (15,0x3880f9074038019e0c906002c01520a204f0248122010), (36,0x3880fd070030015208003f01c40de0600268100078030017807c02000f), (49,0x1d58e060ae04001c40dc068032013407c03b01b80c005e00e), (54,0x3880f907003001600ae054827810007103701b00c8060026810007c030017809802000e), (68,0xf907b03a01700b0054829813c09704902440f0016), (71,0x3880f907403801920c005802b815209e04001c40dc06c030013408003e01800bc02000e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27800d8009e123a002781b58009e06f2002783638009e0cba0027819080d82003702b5000dc0c140671001380168004e00060013823d8004e08fa0013820d8004e083a0013849a8004e0df2001383aa8004e0df60013837f8004e0eb2001383848004e0e160013844e8004e0e9a0013826a8004e09ae001383908004e000a001382688004e0e320013838e8004e02020013838d8004e09b2001380098006e012a001b80318006e02f6001b82dc8006e104e001b80e78012a002707190009c000c002704d90009c15bc002700050009c1344002701510009c00b40027047b0009c11f40027041b0009c1074002709350009c1be4002707550009c1bec002706ff0009c1d64002707090009c1c2c0027089d0009c1d34002705150009c1c7c0027071b0009c1374002702fd0009c1354002704d70009c1c840027071d0009c0404002703a50009c0f44002701a90009c03fc0027095d0009c02ec002708e30009c065c0027008d0009c0f64002700df0009c03840027005f0009c0724002701cf0009c136c002700cb0009c0d9c002700ef0009c0de4002703c50035400260e3600098305800260e3e000980018002609ba0009817e80026083a0009826b8002600120013826d8004e06ce001380098006e07b6001b81c08006e06aa001b832c8006e0d9e001b81be8006e06c6001b831a8006e0c5e001b8315818a2002700330009c1c7c002700030009c0024002704db0009c185c002703f70009c1c6c0027060b0009c11ec0027047d0009c106c0027041d0009c24d4002706f90009c1d54002706fb0009c1bfc002707590009c1c240027070b0009c22740027074d0009c1354002704d70009c1c84002700050009c1344002707190009c1c74002701010009c17dc002703a50009c0f4c002704d90009c15bc002700490009c0254002700630009c01740027017b0009c061c002702d70009c0974002705b90009c12b4002703cd0009c028c002708270009c0644002701cf0009c035c002701bf0009c19bc002709190009c02c4002703bd0009c0494002704d30009c197c002705f10009c0e5c0027001b0009c009c0027077f0009c181c0027045f0009c03cc002705e30009c1f1400270013004bc09fc012f03a70408402560ade009580c080256001e0095806f803da009304d90024c15bc009304dd0024c0d9c009306170024c182c009303af0024c11ec0093047d0024c106c0093041d0024c24d4009306f90024c1d54009306fb0024c1bfc009307590024c1c240093070b0024c22740093074d0024c1454009302fd0024c1354009304d70024c1c84009305f70024c0f44009301b10024c06b4009300ff0024c2574009304d30024c244c009300110024c0ecc009305ed0024c0b5c009304cf0024c095c009308970024c2474009303470024c0b0c05a10033838f800ce00060033826e800ce00120033826d800ce06ce0033838d800ce0c160033817e800ce083a0033826b800ce08fa003380198012609a6004980248025607b6009581c08025606aa0095832c802560d9e0095847c8025610460095831580d8a009300030024c0014009304d10024c0024009304db0024c0124012b0033004ac134c012b0031004ac00bc012b0399004ac1c7c012b04dd004ac0d9c012b0617004ac0fdc012b071b004ac182c012b02fd004ac135c012b047d004ac1c64012b071d004ac0404012b05f7004ac1364012b056f004ac0254012f03c7004bc065c012f0181004bc22a4012f000f004bc1b44012f0011004bc02ac012f04ad004bc0f64012f00df004bc0384012f0379004bc133c012f01c9004bc073c012f02d7004bc0f14012f0257004bc0c64012f00c9004bc09ec012f00ef004bc0e9c0d250095838c8025609b2009582b7802560e3e0095830b8025607ee0095838d802560c16009581d78025608f60095823e8025608360095820e80256126a0095837c802560eaa0095837d802560dfe009583ac802560e120095838580256113a009583a68025609aa0095826b802560e420095838980256000a00958268802560e3a009580808025600ba0095816b8025604ba0095825680256013600958038802560796009580bd80256030e0095826780256063200958009802560192009581d680256057a009582f8802560e82009583688025606b20095818280ce20027019f0009c1c740027009b0009c1c7c002706170009c0fdc0027071b0009c182c002703af0009c11ec0027047d0009c106c0027041d0009c24d4002706f90009c1d54002706fb0009c1bfc002707590009c1c240027070b0009c22740027074d0009c1354002704d70009c1c84002705f70009c1c64002700cf0009c073c002700d70009c2464002706a10009c02c40027065f0009c17c4002705630009c1554002703970009c009c002706070009c1e0c0027027f0009c117c002702950009c004c012b03a7004ac258c012b0445004ac010c009d007180cf801c60156007180e6801c6039e007181028014a00bb04d9002ec182c00bb03af002ec11ec00bb047d002ec106c00bb041d002ec24d400bb06f9002ec1d5400bb06fb002ec1bfc00bb0759002ec1c2400bb070b002ec227400bb074d002ec135400bb04d7002ec1c8400bb0713002ec017400e303cb0038c05ec00e301870038c133c00e302570038c228c00e302bb0038c0ad40e81005d826c801760156005d80e680176039e005d81028017600ba007180cf8014a00bb04d9002ec15bc00bb060b002ec0ebc00bb047b002ec11f400bb041b002ec107400bb0935002ec1be400bb0755002ec1bec00bb06ff002ec1d6400bb0709002ec1c2c00bb089d002ec1d3400bb04d5002ec135c00bb0721002ec12b400bb05ed002ec016400bb00c9002ec0eb400bb00df002ec0afc00bb0975002ec07ac00bb0253002ec111400bb0261002ec056c099d005981d880166014600598168801660b72005981a3801660696005981e48192200a7056f0029c026c00a706a10029c032400a705650029c037c03dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9838580026113a000983a68002609aa0009826b800260e420009826e80026000a00098268800260e320009838e8002602020009838f800260e36000982fb80026074a000981e9800260c16000980048004e005a001380a88004e0026002780138017e00ba005f808c8017e037e005f80198017e01ba005f80e68017e039e005f811b8017e119a005f848b8017e018e005f803d8017e00fe005f82568017e01e2005f822f8017e088a005f83098017e0bda005f849e8017e0bbe005f826d8017e0cb20606802ec0f3c00bb019b002ec136c00bb0617002ec0d9c00bb0381002ec196406ed003381e9800ce0232003380df800ce0116003380e7800ce104e05b88013c1374004f071b0013c0d54004f047b0013c11f4004f041b0013c1074004f09350013c1be4004f07550013c1bec004f06ff0013c1d64004f07090013c1c2c004f089d0013c1d34004f071f0013c0bf4004f04d50013c135c004f07210013c0f4c004f03d10013c06c4004f00ff0013c134c004f01970013c009c006701bb0019c01dc006704db0019c0d9c0067038101bf4009e0362002782698009e09aa0027826b8009e0e420027823d8009e08fa0027820d8009e083a0027849a8009e0df2002783aa8009e0df60027837f8009e0eb2002783848009e0e160027844e8009e0e9a0027807f8009e035a002781e88009e09ba0027838d8009e06aa002781ed8009e0c160027828a8009e0e3e0027817e8009e0796002780c18009e099e) (ReplayFast.packedGroup 1 0x980018002608f60009823e8002608360009820e80026126a0009837c800260eaa0009837d800260dfe000983ac800260e12))))
def a18 : List (Nat × Nat) := [(4,0x1c407002b815208003f01c40c004001e00c005e01f), (13,0xf607703a01ce0cf06482dc152066), (25,0x1d58e060ae04001c40dc06c032014007c03b01b80c005e00e), (36,0x1fa0f807003001760b705702a412208003f01c40de060026810007c03b01b80c005e00e), (41,0x5e025c12c07c02dc15c08003c81c40dc06c03400f807803b01b80c005e02d), (44,0xeac70307e83c81780b0056829014406401d80bc05802b), (46,0x1fe0f90700300176071036818009a040), (56,0x7c02dc15c08003c81c40dc06802680f807803b01b80c005e02d), (74,0xb705702000f2071037019409a03e01b80c005e00e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2781d28009e07be002780cd8009e00ba00278013801de09260077821b801de0a0a00778285801de0b820077800c801de043e007780b3801de01e6007783d5801de008e007780ed801de101200778071801de0186006a8013c1c74004f07190013c000c004f05690013c0404004f071b0013c1aa4004f01030013c08cc004f00050013c042c004f010f0013c080c004f000d0013c066c004f005d0013c0f4c004f03df0013c0e1c004f01ad0013c06a4004f03d10013c1c7c004f03a50013c0bf4004f07b30013c009c00ef0077003fc1c9400ff04fd003fc122c00ff048d003fc10bc00ff0431003fc1c8c00ff0935003fc1be400ff0755003fc1bec00ff06ff003fc1c0c00ff0707003fc143c00ff070d003fc01e400ff0359003fc0d6c00ff007b003fc1c3c00ff0733003fc1d2400ff061b003fc15f40e5d007b828b801ee0e76007b83a7801ee0ea6007b831e81cfa00f3037b003cc0dfc00f30639003cc0dac00f30733003cc1ca400f3074f003cc1d4c00f3063b039f401de07960077838d801de0e3200778354801de07a6007781ef801de070e0077838f801de05fa007781d2801de0f66007780d6801de0352007781e8801de0c16007782b4801de0e3a00778080801de0b82007780c3801de043e007782df801de07ba00778078801de01e600778390801de12e6007781bf801de0b72007781e2801de07b200778175801de05d2007783a6801de1316007780f6801de113a007781e0801de0e1600778384801de0e0a00778380801de0dfa00778455801de00c60077812c801de04a60077823f801de12520077804181ad200c703af0031c0af400c7060101454009e0e360027838c8009e0006002783548009e07a6002781ef8009e070e0027838f8009e05fa002781d28009e0f660027838e8009e0ad2002780808009e0206002781198009e000a002780858009e021e002781018009e001a002780cd8009e00ba002780d68009e0352002780d88009e07a2002783058009e03aa002780898009e0ab60027833a8009e0d3a002780098009e029e0027807a8009e09fa002782458009e085e002782188009e09f2002782728009e04ae002780138018e12e6006381bf8018e0d16006381e28018e07b2006381758018e077e006383d58018e008e006380718018e01860063837a8018e074e006380408018e00fa006382278018e0cfe0468802ec0f7c00bb0163002ec082c0435002781ef8009e0e36002783058009e0e3e0027838e8009e07a6002781ee8009e05de0027817b8009e06d6002784068009e0972002782f68009e05ae002784518198a002703df0009c1704002701ef0009c087c002703d90009c0f7406fd000d80d6800360352000d80d88003607a2000d838d800360c16000d838c800360d52000d82b4800360e3e000d82fb800360e3a000d8277800360846000d82408003609ea000d8212800360906000d82768003609e2000d827580036010e000d83908003605fa000d849a800360dc6000d848b80036000e000d837c8003607b2000d80ed800360962000d83aa800360c26000d82f6800360df6000d837f800360e06000d8383800360e5a000d8288800360012000d82798003606ce000d81bc80036078a000d819a800360d8e000d819b800360cc2000d83a3800360c0e000d83a8800360bc2000d802a80036131604488004c0f4c001303df0004c24f4001303870004c0f7406fd000380028000e0e320003838e8000e02020003838f8000e0e36000381e98000e0006000982688002608fa0009826b80026083a0009826a8002608f60009820d8002609ba0009839080026126a0009817e800260df2000983aa800260df60009837f800260eb200098384800260e160009844e800260e9a00098004800360936000d8042800360ad6000d8009800360c1e000d81aa8003600ba000d80138003600be000d80068018e030a0036802fc0f6c00bf04dd002fc136c00bf0367002fc0e0400bf0659002fc0df400bf037f002fc0d9400bf0683002fc0c5400bf0653002fc193c06a5003781e9800de07be00378006800de02fe003782dc800de079a00378051800de04120037833e800de0efe003780e7800de045a003780df800de0246021a8006c02ac001b000d001bc072c006f056500494009e09ba0027802e8009e09360027823d8009e08fa0027820d8009e083a0027849a8009e0df2002783aa8009e0df60027837f8009e0eb2002783848009e0e160027844e8009e0e9a0027828a8009e09aa0027826b8009e0e42002781e88009e01fe002784ae8009e00e6002780c28009e0aa6002780498009e004e0037826d800de06ce003781c080dfa004f02290013c171c004f00190013c04a40ee90013838c8004e0006001380048004e0936001382b58004e010a001380028004e09a20013838e8004e0ab6001380808004e0e360013826c8004e0312001380098009e0156002780e58009e039e002781028009e0126002780648009e10a2002782a98009e014600278070800da0027049b0009c1364002701890009c1c640027056b0009c02140027047b0009c11f40027041b0009c1074002709350009c1be4002707550009c1bec002706ff0009c1d64002707090009c1c2c0027089d0009c1d34002705150009c14440027071f0009c1c6c002704dd0009c0bf4002704d50009c135c002707210009c1c740027055b0009c0404002703a50009c0f44002701b10009c06a4002701ad0009c03fc0027095d0009c134c002700070009c065c002700730009c154c0027082d0009c170c0027014f0009c024c002708390009c0f64002700e10009c076c002700990009c07e4002702290009c1dd40027039d0009c07a4002703e30009c04a40027011b0009c0474002703c10009c0064002704db0009c0d9c002703790009c0f14002703350009c1b1c002703370009c19840027031b0009c1d1c0027032f0009c1d440027045f0009c0154002706a70009c01e40027006b0009c05740027002f0009c00c40f19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x40f003fc0efc0d8d0079838c801e60e3a007982ad801e60202007980f7801e603d600798071801e60b8a007981e0801e60a7200798023801e60086007983cb8057200ef0435003bc140400ef048f003bc10cc00ef0491003bc140c00ef0715003bc13ec00ef0387003bc24d400ef0723003bc0dec00ef037f003bc1be400ef0337003bc0dac00ef0755003bc1ca400ef06fb003bc1bfc00ef0703003bc1c1c00ef050f003bc1c3400ef0079003bc160400ef0749003bc1d4c00ef063b003d4009e000a002780018009e0e32002782b48009e0e3a002780808009e0e36002783548009e0206002780858009e021e002781018009e0466002780068009e035a002780d48009e0226002782ad8009e0e3e) (ReplayFast.packedGroup 2 0x49c1c7c012703670049c185c0127071b0049c0bf4012705f70049c1c74012703a30049c0144012702f90049c17ac012709430049c0214012706c70049c1aac0127040f0049c1bdc01270755037c40216065e0085834a802160bca0085813b80a6a00ff094b003fc251400ff))))
def a19 : List (Nat × Nat) := [(1,0xe2038015c08003f01c40c004001e00c005e01f), (4,0x2f80ff07c03d81dc0e006002f810007e03e81c40ca03c), (6,0x7102f817809604781f00e006602a410007e03881bc0c004c02080f005e01f), (9,0x5f02f010007f83e01dc0be04001f80fa07903601a0078038), (19,0xe203e01c00ae05482000fc07d03881bc0c806001e00c005e01f), (27,0x3ab1c0c1760ae05402000fa07103701b00c804d01f00f007603801800bc052026), (46,0xbe02000fa06c02d813407803b), (47,0x1f20f607803801800be05d82e015c07e03e01b80c0040), (49,0xe806c02e01520a604c8258110018), (59,0x1fe0fc07c03d81e00ee070030017c0bb04001f80f806a03301900c004e), (60,0x7102f013607c02000f207603901a00c005a02400e004c01f), (61,0x3a01bac1cc0e003501980c8060), (63,0x3fc1e40e006f833c0fc07c03d81a80cc06403001680ac012), (66,0x3f41aa0bc04e826812201c), (73,0x5d02e707101fe0fd07903801be0cf048818003e01b)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d8083801360bee004d8390801360b72004d83a680136113a004d8385801360126004d838480136066a004d819b801360e0a004d8380801360dfa004d8052801360166004d80578013601c2004d80f280136009a00b58363802d6012e00b582e7802d60d5600b58207802d60a1e00b5837b802d60e0e00b5837c802d60e0600b583aa802d60dfe06fa8026c1984009b00a70026c181c009b08ab0026c0e74009b00810026402be0e3200af838e802be0ab600af8080802be015e00e28059c1c6c0167060b0059c0ebc016707190059c0e94016703ad0059c030c016702bd0059c0afc016706f50059c0974016700830059c0fbc125100af838f802be0c2e00af838d802be0c1600af82fb802be0e3200af81cf802be008600af8455802be014e00af8363802be0bb200af8210802be0c0e00af812c802be07ae00af8145802be078201ec8053c1984014f05e1030340296075600a582f6802960d420964802ac06a400ab01ad002ac026400ab0027002ac001400ab0003002ac1c6400ab0569002ac1c7400ab0101002ac1c6c00ab06a9002ac040c00ab010b002ac043c00ab0203002ac08cc00ab000d002ac06c400ab01d5002ac045400ab0113002ac19d400ab014f002ac0154014b07250052c13f4014b048b0052c1234014b042f0052c10c4014b04f90052c1394014b07230052c24d4014b06f90052c1d54014b06fb0052c1bfc014b07030052c1c1c014b050f0052c1c34014b00a50053c0d64014f035b0053c01ec014f070f0053c1d24014f057d0053c1604014f072f0053c186c0e6500a5824680296091600a5821880296085e00a5849a802960df200a583aa802960df600a5837f802960e0600a58383802960a1e00a58386802960e3e00a582848029606ce00a5827e802960f4e00a5804c802960e4a00a58391802960e3600a5817e8029607a200a5838c802960ad200a5838e802960ab600a580808029606f200a581e280296066a00a5836380296066e00a5805080296014a00a780718029e03c200a782c08029e0e6600a7803d8029e067a00a7815a8029e060a03388052c1c7c014b05090052c185c014b048b0052c1c6c014b07190052c0e94014b00c30052c02fc014b06f50052c25bc014b03a70052c01f4014b03a30052c1a5408d100a1838d802860c1600a1838f802860bee00a1838c80286073e00a180238028605da00a183a480286056a007a802ac06b400ab01a9002ac001400ab0003002ac1c6400ab0569002ac1c7400ab0101002ac1c6c00ab06a9002ac040c00ab010b002ac043c00ab0203002ac08cc00ab000d002ac1a7400ab00f5002ac026400ab060b002ac041c00ab009f002ac0154014307210050c0f64014302e90050c16e4014301ef0050c1d34014305670050c15940143089d0050c1a840143070b0050c2594014307090050c17b4014307050050c25d4014307010050c0e4c014302530050c1bf4014308ab0050c02040143004300274027e0b76009f82de807ba01330647004cc18fc0133061d004cc190c01330627004cc188c01330625004cc19140133042b004cc122401330935004cc1c9c013306f9004cc1d0401330755004cc1d34013306fb004cc1bfc01330703004cc1c1c0133050f004bc025c0133057d004cc16040133073503974025e0e1a009782898025e0e8e009783a58025e0afe072e803fc1c6400ff071d003fc156c00ff0101003fc07bc00ff01eb003fc038c00ff05c5003fc0f0400ff0047003fc010c02b9005580d6801560352005580028015600060055838c801560ad20055838e8015602020055838d801560d5200558081801560216005580878015604060055811980156001a0055834e8015601ea005581e8801560e3e0055817e8015607a6005580d880156004e0055803b8015606ce005581bc80156078a00558305801560bee005581d2801560e42005582dc801560e9a0055844e801560e1600558384801560e0a00558380801560dfa005580498015600aa007f81d6801fe01be007f8061801fe05da007f80f5801fe0dea007f82ed801fe0782007f81d3801fe0102007f8363801fe1156007f82f0801fe04a60288802ac06c400ab01ad002ac06a400ab0721002ac16e400ab074d002ac227400ab0093002ac1c2c00ab0709002ac1c1400ab0701002ac1bf400ab0005002ac000c00ab0719002ac15a400ab071d002ac040400ab071b002ac1aa400ab0103002ac042c00ab010f002ac080c00ab0233002ac003400ab069d002ac03d400ab01d5002ac19d400ab014f002ac0f4400ab071f002ac0bf400ab03d3002ac009c00ab0077002ac0d9c00ab0379002ac0f1400ab060b002ac044c00ab0111002ac156c00ab03a5002ac015400ff06f5003fc032c00ff0081003fc03bc00ff08ab003fc01ac00ff0253003fc038400fd009382428024e090e009382148024e084e009383a28024e126a009382878024e0df2009383838024e0eaa009383818024e0dfe06fa802ac030400ab0399002ac06b400ab01a9002ac1c8400ab05b9002ac1d3400ab089d002ac1c2c00ab0709002ac1c1400ab0701002ac1bf400ab00f5002ac1c6400ab0569002ac1c7400ab0101002ac1c6c00ab06a9002ac040c00ab01d5002ac19d400ab03bd002ac0f4400ab071f002ac0bf400ab03d3002ac06c400ab0077002ac0d9c00ab0379002ac0f1400ab060b002ac080c00ab0115002ac044c00ab010f002ac042c00ab055b002ac01e400ab00550049c262c012708ab0049c094c0127007f0049c0384012706a70049c0e9c0127027b0049c09fc012702d70049c0e5c012700b104b2401fe03d6007f8071801fe0782007f81cf801fe0d86007f8145801fe0bc206c6803cc0cdc00f30335003cc1c8400f305b9003cc1d3400f3089d003cc1c2c00f30709003cc1c1400f30701003cc1bf400f30719003cc1c7400f30101003cc01e400ff01db003fc1d2c00ff070d003fc143c00ff0707003fc1c0c00ff06ff003fc1bec00ff0093003fc1b1400ff094b003fc147400fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d8001801360ad2004d838e801360202004d8354801360206004d810180136022a004d8089801360216004d82ad80136074a004d81e98013600ee004d830b8013606ce004d81bc80136078a004d8026802960b5200a582dd802960b7a00a582168029609ee00a582718029603da00a5836380296078200a58052802be01c600af8061802be017e00af837a802be12de00af81d3802be00fa00af81d1802be0d2a04668052c0e7c014b00430052c112c014b02590052c17840515004d81e2801360e3e004d830b80136030e004d81e5801360352004d80d6801360132004d80d8801360e36004d8305801360e32004d82b4801360e3a004d8080801360d52004d8081801360406004d808980136021e) (ReplayFast.packedGroup 2 0x296075600a582f6802960d420034801dc0ebc007702bd001dc0afc00770393001dc0974007700f5001dc020c0077002d001d4013600aa004d80c3801360e3e004d838d8013605fa004d80d480136035a004d804c80136004e004d80d88013607a2004d8305801360e32))))
def a20 : List (Nat × Nat) := [(29,0x8803a01c00b8054829814806a03301900c005002080c005e01f), (38,0x7101fe0f807b038015c0a904001f80f207103781b00c806001e00c005e01f), (42,0x3880ff07c038015c0a904001f80e206f03601a00c806001e00c005e01f), (60,0x1c40bc04e826c0ff07e83e01e40e006f833c12208003f01f00f207203501a00cc064030016809003c01c00a804c01f), (63,0x3881780ac04d81f008003c81d80d006002400e004c01f), (73,0x6ae07003380c004e), (75,0x6ec34c83681ac0d4), (76,0x1e60e003501980c8060), (79,0x5e01f008003c81cc0d0038), (80,0xe806c10e203d81c00d605f02a40d4066032018003e017), (82,0x9603801520a503881bc0d806403000f007602f), (83,0x3f41aa0bc05c02c8148099)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d8300801f60c06007d81d5801f60bda007d82f7801f60ec6007d83b8801f6095e007d825d801f6082a007d8259801f607e6007d82c6801f607c6007d81b3801f604ae007d81bf801f606f2007d8186801f60d8e007d8182801f6060e007d8188801f60636007d8324801f60cd2007d81b8801f6058a03428026c1c7c009b071b0026c0bf4009b060b0026c1c64009b06a90026c17dc009b03a50026c013400fb0367003ec0de400fb007d0057c0304015f00af0063c0284018f02ed0063c176c018f06c70063c2584018f04e10063c095c12e900af838f802be0c2e00af81a3802be058600af80578031e05a200c7816b80ff20183071f0060c0d9c018306170060c1c6c018302fd0060c182c018305f70060c18640183061b0060c187c018306610060c029c018307b10060c0154018303470060c0284018302ed0060c19b4018302850060c1924018305cd0060c17440183030b0060c1ebc062500a182f480286056a0648803ec0f1400fb071f003ec185c00fb071b003ec17dc00fb071d003ec105400fb04b3003ec1b1c00fb0661003ec029c00fb0607003ec110400fb05e5003ec262c00fb0051022d401360e3e004d838d8013605fa004d838e80136070e004d825d80136080a004d81bf801360c26004d816b8013605ee004d81b58198a004f00050013c000c004f07190013c15a4004f071d0013c0404004f071b0013c1aa4004f01030013c042c004f010f0013c080c004f02330013c0034004f01ad0013c06a4004f01130013c0f4c004f00270026c0264009b004d003ec124c00fb0439003ec125400fb0437003ec141400fb0717003ec0e2400fb050b003ec24d400fb0723003ec1be400fb0755003ec1bec00fb06ff003ec1c0c00fb0707003ec143c00fb00c1003ec01f4014302e9005040306092a00c1824980306087200c1821b80306126a00c1837c803060eaa00c1837d803060dfe00c18381803060e0e00c18287803060e1a00c1828280306013200c1838b803060e4600c18286803060a1600c1838d803060c1600c1838c80306079e00c180cf80306036600c1825e803060bda00c1805c8030607ae00c1832f8030603de00c180ed80306017e00c1805b81d22017f007b005fc1d4c017f06410394402f60c6600bd831a818a20173071f005cc185c0173071b005cc17dc0173071d005cc181c01730373005cc0ddc017303c3005cc18b4017302f7005cc0da4017302cf005cc0a5c0665007d80d6801f60352007d838d801f60c16007d838c801f60ad2007d838e801f60202007d8354801f60206007d8087801f6020a007d8052801f600fa00b981e5802e6036e003a8050c1c34014307190050c1c740143055b0050c04040143071b0050c0eb4014302e70050c0ad40143007b0050c02dc014300a1005cc1d24017301db0071402de0e1e00b78386802de0c3200b78310802de0e5e00b782bf81cca00fb0495003ec124c00fb0439003ec10dc00fb0935003ec1be400fb0755003ec1bec00fb06ff003ec1c0c00fb0707003ec143c00fb070d003ec141400fb0099003ec1c5c00fb0723003ec1e8400fb050b003ec1c6c00fb060b003ec1c6400fb0569003ec1c7400fb0101003ec1aa400fb0103003ec080c00fb01d5003ec044c00fb010f003ec19d400fb069d003ec053c00fb00f5003ec13a400fb0257003ec1f5c00fb007b003ec1c3c00fb007d005bc076c016f0749005bc1864016f0621005bc1cbc016f057f0399401f609d2007d812b801f60a16007d838d801f60c16007d838e801f603de007d803f801f60aca007d81d6801f60d42007d84ba812f2009b00270026c0014009b00030026c1c64009b05690026c1c74009b01010026c1c6c009b06a90026c040c009b010b0026c043c009b02030026c08cc009b000d0026c06b4009b01a90026c06c4009b03d10026c182c009b01090026c1c7c009b03d30026c013400fb03cf003ec067c00fb01b3003ec00d400fb0613003ec17b400fb00b5003ec0f6400fb0359003ec0d6c00fb007d005bc027c09f9007d804c801f600fa00b78392802de091600b78246802de085e00b78218802de0e4600b7849a802de00f600b7837c802de0e1e00b783aa802de0df600b7837f802de0e0600b78383802de0a1e00b78386802de0e9200b782be802de0b0200b78397802de0c360732803ec026400fb0721003ec16e400fb074d003ec227400fb070b003ec1c2400fb0705003ec1c0400fb06fd003ec1c7c00fb071b003ec0bf400fb0719003ec15a400fb05f7003ec1c7400fb01ef003ec159c00fb03d7003ec171400fb0607003ec176400fb00b7003ec0d9c00fb0375003ec18b400fb0629003ec0ca400fb0637003ec0be400fb05eb003ec250c00fb007d005cc0144005500b7804c802de091e00b78219802de092200b7838a802de126a00b78391802de0df200b7803d802de0eaa00b78387802de0df600b7837f802de0e0600b78383802de0a1e00b78386802de0e5e00b783a4802de0c3600b782c081cca016b071f005ac1c6c016b02fd005ac02cc016b0099005ac01dc016b0367005ac02bc06f100b3804c802ce09ee00b38049802ce0e4200b3844e802ce0b72074c8057c1c7c015f03670057c17b4015f06130057c1c6c015f02fd0057c182c015f05f70057c0154015f065f0057c1984015f06c70057c173c015f05dd0057c176c015f02f90057c0bb4015f02c30057c0ad40c91005583038015606ea005582ec801560c5a06c68026c1c7c009b071b0026c0bf4009b01a90026c06b4009b00990026c009c009b01b10026c0f44009b060b0026c0ebc009b07190026c000c009b05690026c1c74009b01010026c1aa4009b01030026c043c009b01070026c0414009b05f70026c0f4c009b00550026c0f2c009b01b70026c0294009b003b0026c0ba4009b00770026c0134015f06170057c0d9c015f04fd0057c122c015f04310057c13e4015f03790057c224c015f06c70057c1984015f00a70057c181c015f044f0057c0e74015f00810057c010c0dd9) (ReplayFast.packedGroup 3 0x1a90026c06c4009b03d10026c0754009b01110026c0e94009b03d30026c1b8c009b01810026c170c009b03d90026c037c009b00e10026c19d4009b069d0026c07a4009b00090026c0ef4009b014f0026c013400fb0627003ec195c00fb0401003ec140c00fb06e7003ec12dc00fb0379003ec095c00fb02d7003ec185c00fb05ed003ec01f4018300af0060c0ec4018302c90060c032c01830399013e402be0e3e00af838d802be0bee00af817c802be05a600af81d1802be04ca00af813681b3200fb0625003ec187400fb06e5003ec256400fb03c3003ec09b40665004d81e0801360e3e004d838d8013605fa004d81e3801360216004d838c801360ad2004d838e801360ab6004d8026801f60bce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d8284801f606ce007d81bc801f6078a007d8363801f60cc2007d8053801f60c0e007d8227801f60bca007d84c5801f600a204688026c1c7c009b071b0026c0bf4009b071d0026c1c64009b00030026c15a4009b01010026c1aa4009b01030026c043c009b00270026c245c009b00050026c042c009b02030026c08cc009b000d0026c065c009b) (ReplayFast.packedGroup 1 0x7d827f801f60862007d838f801f60e36007d817e801f60e32007d8354801f60bee007d838e801f60012))))
def a21 : List (Nat × Nat) := [(19,0x7101f00e005702a410007e03881bc0c806001e00c005e01f), (38,0xe203fc1f00e005702a410007e03c81c40de06001e00c005e01f), (42,0xff07e83e81e80f2076037c19e0bc05c02c814807c), (62,0x1c40be04781fe0f807b03b81c00cf05e02e014808003f01e00e2065030010407801f), (80,0x1e40ea07202dc1520a7), (87,0x1c407d037c17c0bc05802b41540a404f024812202c), (89,0x38019c06a03301900c004e), (90,0x7101fe0f807b03c01dc0ec070030015a0a904001f80f806a03301900c004e), (91,0x1ba8d320d7), (92,0xe204001fa0f407603801980b805682900f802c), (94,0x1e40df06e835012e092), (95,0x3a01bac1c80e003501980c8060)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3182b4800c60e3a00318080800c60bee003181e9800c6008e0031830b800c606ce00318026800c602a20031803e800c6005e00318051800c60cfa003181d6800c601ba00318176800c6057a0031815f800c60bb6003181c9800c605ae003181fc800c607de0031847f800c604b200318160800c607d20031817c800c601020031835d800c6052203ea8017c1c64005f071d0017c0404005f09510017c1c6c005f060b0017c0ebc005f05690017c03d4005f02d70017c0ae4005f006f0017c0e4c005f02570017c094c005f002f0018c00c40087041f0021c138c008704470021c1ea4008700810021c010c0107053f0027401f600d6007d81d6801f60192007d804d801f60146007d845f801f6096a007d8380801f60e42007d8382801f60b72007d8384801f60e9a007d844e81c2a00d703af0035c0af400d702bf0035c097405bd004d838d801360c16004d81d7801360e32004d838e801360202004d80438013609be004d805180136104e004d833e80136005a004d81d68013607f6004d812b80af2008f03af0023c13cc008f04e70023c0544008f04050023c095c008f02bd0023c0ae4008f03ad0023c0b5c008f00c90023c026c0975002781e98009e0382002780bd8009e07be002782e08009e043e002781c38009e10f6002781ee8009e010e002781bf8009e06fa002783378009e062a00b28006c1c6c001b060b0006c1c64001b00030006c15a4001b071d0006c0404001b06a90006c040c001b02330006c080c001b01d50006c043c001b010b0006c0014001b071f0006c0034004f00270023c0f1c008f01970023c245c008f00470026c141c009b04390026c1254009b050b0026c12f4009b01810026c184c009b05ed0026c19d4009b069d0026c053c009b04070026c13a4009b02570026c0b5c009b07d70026c25d4009b06490026c0acc009b02c30026c0b4c009b02650026c09ac0cd10047838e8011e0e32004780018011e0ad2004780808011e0e36004783548011e0206004780878011e004e0047848b8011e000a004780858011e0406004781198011e001a004780cb8011e0b42004782cf8011e078e004780d68011e0362004781e88011e0c16004780898011e020a0047838f8011e0bee004781e98011e05fa004780268011e0e4a004782468011e085e004782188011e09fe0047827c8011e0972004783918011e126a004783098011e0bda0047828b8011e0df2004783aa8011e0df60047837f8011e0e06004783838011e0a1e004783868011e00fa004781ec8011e06b2004781ad8011e0c920047839d8011e06d6004781618011e0a2a0047817c8011e0e9a004781d18011e008e006b8284801ae068e006b8168801ae059e006b816b801ae072e006b8201801ae0106006b801681b5a008f071f0023c1c6c008f02fd0023c0f44008f07190023c1c74008f055b0023c0404008f03a50023c0f7c008f005d0023c25cc008f03c50023c0cd4008f074b0023c011c00d700e30035c030c00d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4030021c095c008700430027c0eac009f05ed0027c1a840971004381d78010e057a0043815c8010e075a0043816b8010e01920043804d812e2004f000d0013c0f4c004f07190013c000c004f05690013c1c74004f01010013c1c6c004f06a90013c040c004f01d50013c0704004f03cb0013c06fc004f01210013c0444004f010f0013c041c004f00050013c05ec004f00270021c0d64008702e90021c00c4008705e70021c0eac008705ed0021c17c4008706a10021c1924008703cd049f400c60e3600318305800c6075e0031838c800c60d52003182b4800c60e3a00318080800c60e3e003181d2800c607a600318026800c600fa0031815e800c6057e003180a8800c60c2600318017800c607260031816b800c60146003181fc800c607ce003181f7800c60cfa0031847f800c604b20031806e800c607d200318040800c60d7600318027800c60556003181f5800c6073a00318148800c604ce02a08013c0034004f03d30013c1c64004f00030013c15a4004f071d0013c0404004f071b0013c1aa4004f01030013c0754004f01c10013c05ec004f03cb0013c06fc004f01210013c1c7c004f02fd0013c08cc004f01110013c043c004f01070013c0014004f00270018c00c4008705e70021c0eac008705ed0021c17c4008706a10021c12c40087093f0021c12bc0087066f0021c0f34008704b30021c1924008706d1000d400c60e3e0031838d800c605fa00318305800c6075e0031838c800c60d52) (ReplayFast.packedGroup 3 0x3cf0028c1c6400a3071d0028c040400a300a30028c209c00a305b50028c00b400a306c50028c0fec00a300510041c25640107026d02314020607a600818027802060156008181e58020602f6007c8027c12c4009f009b0027c064c009f067d0027c022c010d002780068009e0e36002783058009e075e0027838c8009e0006002782b48009e0e3a002780808009e0d52002780818009e03aa002780888009e021e002780028009e07a6002780df8009e0382002780908009e0796002780218009e02f6002780138013e0dce004f82778013e0132004f80a88013e0146004f82008013e0cfa004f812b8013e075a004f815e8013e0756004f82f68013e0d4204b68021c13c4008704e50021c05440087))))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x83808a8020e0226008380888020e000a0083838c8020e0e3a008382ad8020e0202008380558020e0d22008380288020e010e008381e48020e0116008380ec8020e0ef2008380628020e01c6008380f78020e03d6008381db8020e0a5e008382c88020e028a0083808f8020e0b82008382bc8020e034601408028c1c7c00a306130028c0ecc00a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1050016c0014005b00830016c0f2c005b01870016c06e4005b017b0016c0134005b01910016c00bc005b003b0016c00b4011703ad00624020e0766008381018020e03aa) (ReplayFast.packedGroup 0 0x16c0404005b06a90016c040c005b01110016c041c005b))))))
def a22 : List (Nat × Nat) := [(6,0x3880f807002b815208003f01c40de06001e00c005e01f), (19,0xe203fc1f00e005702a410007e03881b00c806001e00c005e01f), (22,0xe203e01c00b805b82b815a0a905202000f207103701b40c806002080f007603801b80c005e01f), (24,0x38812e08c03c81d00e006602b81520a605201c40dc06603201800a204802080c005e01f), (33,0x12e09603e01d00e006602e015c0a903c01c40dc06c030014409003e01e00ec06002f), (35,0x4b81f80e807003301700ae05482900f807103701800a204801f00ec06002f), (38,0x38812e07403801980ae05482900e206e03301900c004c02400c005e01f), (39,0x4b81c00cc05601c40dc06d032018009803e01d80dc06002f), (40,0x1c409d04b81c00cc05702b415207103681ac0c004c01e00c005e01f), (53,0x1e00e806002e015c0ac0548298148030), (62,0x4b81e40f007403801800b805702b01520a403701980c806001f00ec06002f), (64,0x5c025c0f207003301800b805702b01520a404001e40e206e03681900c003e01d80dc06002f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1241 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1241 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1241 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 16, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1241 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<208) : outRef i%2≠0 → outRef i/2<1241 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<208 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<208 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<208 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<208 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<208 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<208 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<208 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<208 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<208 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<208 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<208 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<208 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<208 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<208 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<208 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<208 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<208 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<208 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<208 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 25, newAt (1216+i.val)<208 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1241) : newAt i<208 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6379 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6379 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6379 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 16, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<6379 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<208) : outRef i%2=0 → outRef i/2<6379 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.H2 := by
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
