import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xa702930a382e1180c2dd6c1c21208b0215086425c06b07ba1ed87b3051456f051814706385b006345fe182011c17fc11a17ec47604d813704e0208050013c096025005e82db092c17703442e904301db0b602d10420107075c2520988253093409f07401cc072c18f05fc09802500fc else 0x30e4d5811a4d5730c5b626d31b306c89b0b6bb82ab2d242b70ac42ad0bc0b780bddb4b6cbdb216c29aed359422e2c2c2330998c9007d8c8a07d0c866c81b096bb015d2bfc15f05801272df01252dd41232dc845b10f843d232c74010d49c611444501d1c43622e873e6c21aeb0a305cb) else (if page < 3 then 0x120c47d11f048011fc47a120848149811a311f92116dcc2c90b1db67486d21208f827109d11a90671ade6df5b706d95b4f6ccdb256c39af13924f242750e256dbdb646d39b246c347c5325c7bf3f9db6e6d8c5d31850b841834f322e0c466310046511acd6330dc46330d846f30e8464 else (if page < 4 then 0x38fce333900e3c49d13aa38f93cf6b0d1ec339cd7b35e0d7f35e939535dcd7e35f5ba72f68c5231611b631513923140c5631551b44e9db926da5b526cddb296bd528b28b8a2c28a8a284a689e627b09ee49a89ef49ac9eb4b6c9ed4c1c8db237c8dc238876a1dc91ae1db876d1dc12d8 else 0x5695be96f9dbdd6f05b966e31b846de1b6d6d59b3b6cb5b156be5048410903f4cbdbe86dddb6c408501d4064ff53fdcffb3fe8ffd6f95bdb6e51b8a6e09b766dadb546ce5b2b6c4daf73d74f5a3d5cf563ce8f373ce4f3b6e4db756da9b534a30e603974e5b39652a0371ce3438f5275))) else (if page < 7 then (if page < 6 then 0x380d89f59d967a3524d3834d588458ecc7c63618d3633d8be3068c253074c2056f587c62858996250a325aa96b05ed16a660616b55eed7ba5aa17f95fe16ae5ec49aa22797bf1c6871c5ae441b56a159b5665661567561b599565c0b31672598d65f5979638588d5b905b55b756ad5a6 else 0x67656e15b81a1a5b699dc680925549312504831207482920867c19e04665192464d196669d9c366a59ab43250d7433d83e64ed82164197d7401d00a401978a3d0cf483d08f473d04e6339996c862f56c65b398ef5b358b45b098b35b459045b418b75b0d8b663b16cc63ad8b23804e11) else (if page < 8 then 0x6a8599f6689a776a8d4db53654b552cd4b469a1a9b6995a676a69a696a71aae65a996c51d594750a142550814235089925648d910644da256a51a9963e18fe6851a7d63f5a136a498c7632d3a14e2d372612184b611984c68ad32860b983368818076035a0c4bb12eb5f416e25b719df else (if page < 9 then 0x1c3c7001b886c71a6468a1944637104440e10143fd0fcc3e90f803d60f143a70e5c35e0d2433453854be5225480515d44e50d13f34f953d34f093ae4e7137d4cd13204bf12a647551b8457ce8f390cd803270c592e24b3b297c9f1239477515a44850c2827a06954e4666d99e69cda75 else 0x48d522b48091ff47c518e463118042d10af427d099423508041dd06e37ecdf837ccdee37a0ddd373cdc336e8dad3498d223474d183448d0633e4cf0338ccd832b4af92bbcaca2aa4a9b267c99a264898c260c97725b0963256092c246c8f72254892220c87b219c84e20908121f74712)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2ce0aeb2ba93ac4ea53944e407c61f247c81858618185d2d716f05bd4b052bf4b680e7447407f3fa08d435a0fe63c84f1f16fcb3a16dd0352cc80bd2cb80bc2cb05b616c45af07b81d204800fe028409702440857105c3d70b548a518545b510940b501d3fa4d5534f4d1533f4919243 else 0x8d54b15e1d6a34359046285103b5551a816ab58e067f58e16751a876a11a82622d85f6a15a7c69e17645d7975d5d7196160058f165819385f218bf64dd76b6231958621d885620587f5d356fd5bd56f45c415ef55b55344b21399513143e50e543832691d34f411d24eacb864ea13a6) else (if page < 13 then 0x18381675c257365cd169a0521760587d71550914ad53297545ccd549644825704e8c23524d70b5a6570015e169d5a6c58556812f510b4f33596d719593988e575ce1d2c3976c3870e563970a2d30650d2431d0c3084d4ae18a822f085cb4a28789ac26b8a2928ad0433968f582f6d097 else (if page < 14 then 0x4f20000466d47d50d94376574fd864d4f16537d4bd7109c4070f1c2f70b9c2b70a5c287099c257091c227085c207079c1d7071c176fe843040f057f1ce057b1134a1d3950f5b3d4c29a3ffd0d104fd655617829b61807934e216945b0015204490b028557505d4574e5d8d58e494558d else 0x2a4b0802ac20508a0227564c20261e81636175280285c7513d44afd5a918135765551690c49d0054a75004c02900a0027006802031e8b592d5cb5c2c805f11664591166c59502350123a70b283850d4d43650d82398a7a4bf53754aa92d649693874e9138e4e353034c092ba4fd93ca))) else (if page < 18 then (if page < 16 then 0x3210e3a08dc57c0a3ce5211c50ba02c8f2f4e1800b31700b51774c1c562ce41407c4474fbd38905850bc176cd5a17681540ae13b90af0d7c0a14760433927205053f44e112e5614d0be34f45d005790bb3f8c00e08d02aa350028a09ed0bf1e480a72d0c29d0af50bd356422417280ba else (if page < 17 then 0x68dd91841693855880b06450c57608e0c2d30cc73062e42922c3589027c96ff5848a9d2d4473b07bc044041813b685420335445c3623cf2d1d349d6173c74c1e0561a0a801501d38159285858015b858323087341d14c3b2d201652c00d50085997f3a949cd3914039399d8983d71a35 else 0xe203870e68b0961ecf1d1e0976838e4e4861652dd4b91aa40944f5e04582ae592c27f528970653c973e42b84325cfc2b35c7968a111573911b4c5709549fb5c75720393d71f322d756531d8355ce18c81150e1911542a70a1cd7035915a209597535c490ad53214bf5d490985cc5a36)) else (if page < 19 then 0x8e54174b40c6201e8d6651a13825a4c1f13fb971b5c44e005a45702359d73a5cf16955a30d4a5c28b7d02a974110e9495524825443b96a262e17165d5415b055d6fe5a482f45e19767594572e0bd568d388044f5c9cc6338850fc26a17170f20e1041253c75d1cf2e5c88d525c99730 else (if page < 20 then 0x382ccfd51c5746328004836892054e0cb0f2d2ce0c3828e123a0545a040cc4206a4df05d293815d8975831f8e80348cfed3784e7f2c3141335d0c6b30890f23834e2405d81a85c60c445d00b4430b972d0b582e526a48a926d4a3e35096a0350c1e11b4c62d2180115227426a5c912d2 else 0x1c4543f50e430f4c5d2198fec09bc166078872b1c60ca51184b4506694c95cec42a0ac84525ca13a54b98b4e2d30b4d4bd048b26cd7665019405262d7324ff16983090c415241744)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x1a6001c02f81070006003c07c809f016e00f4016806700f20074004809b000a045c00b803b015e24740998097022623dc0148049013204fc0768057009e00ac02c8073009a020402980310016007c04a8033004e00fc04880710216008c012801b002201840068069002a02840888051014a004c01a8021 else 0x63808b008a00e402e80ad0082016c08e804300320004086809d)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x13804e0138033013804e0070010013804e013800800d004e013800a00f4049011801d008004e0064004007c01b0138024013804b0110047004803600b004a0138001005001801380350078025004c00d00380000058032003004300b4007000800b00e8009005c03100f802f00ec042 else 0x13804e0138039013804e013804e0138021013804e013804e013804e013804e013804e013804e00fc04e013804e013804e013404e013804e013804e013804e00dc04e013804e00ac048013804e0138003013800600e004000c002300a00150138011013804e013004e013804e013801a) else (if page < 3 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e008804e013804e013804e00a404e013804e013804e013804e013804e0138045013804e00b804e009c0050138041003c04e00f004e013804e else (if page < 4 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e else 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e))) else (if page < 7 then (if page < 6 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e else 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e) else (if page < 8 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e else (if page < 9 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e else 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e else 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e) else (if page < 13 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e else (if page < 14 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e else 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e))) else (if page < 18 then (if page < 16 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e else (if page < 17 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e else 0x13804e013804e009804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e)) else (if page < 19 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013802a013804e013804e013804e013804e013804e013804e013804e else (if page < 20 then 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e else 0x13804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e013804e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x23c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3c09e02f00f803e01a00b003af807c02e00fbe01f00d805fe01b00b803e3a1198e027007802000e806802800c8e02700b803c010007403400c8e02700b803c00e806802800c8e02700b803c010007402800cba01d00a80363409a02d007803801b009002ad80ec03e01bb603b00e806fb00f80740371804c00e004001900b00500111804c016007002000c80580291804c016007001900b00500111804c016007002000c805001164042019004d9010806402b64032017004d9010806402f5c06e01f00bee01f00b801eb80dc032017dc032017003ee01f00c805f8814406201188024006002000880380180088802400a002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401c0088802400a00300100044018008a203100880368808402200da20110068026880c402200fa20110078036200f00680261c08e02700b803c00f005001a780bc03e00fbc03e00f003de01f007802e780bc02200fbc03e011007de011007801fe011007801fe011007802f1016804401b3405a01d006cd016804401b6807402200db402200d002da01d006802ed0088034017d008803401724052019004d20190088026900c802400b9008802400b48044012007,0xf4e0eea0e860e220df40dc60d9a0d840d200cbc0c580bf40bc60b620b340b060ad90a750a1109ad0949091b08ed08bf089108630836080807db07ae0780071c06b8065405f0058c052804fa04cc049e04700442041603b203840357032a02fc02cf02a20276024a021d01ef01c101940167013a010d00e100b300860059002d0000) else (0x10406202f014f101880bc05b880bc05a0118203101780b7101780b40532f096cbc2532f08fcbc23b2f08ccbc2232e05700f806002f015009801d2e05701b807c03001780a804d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801dbc05e027007ef01780ac04fbc06202f007cb42532d08fcb423b2d08ccb4223c40da031016cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a0240066d016809401bac07602f015f602f015802f580ec05a02bec05a02b005f602f01680ae5211d948466521119402a007003001480980480089402a00d003801800a404c0249402a00d003801480980480089402a00d003801800a4048008ce037013801f380dc05e027dc05e027003e701b80a404fb80a404e007dc05e029013e1020808402384042019008c101080640238408202100ec1010807403308074032011c2041010807f0808403e0118202100f80470808403e0198403e019008c1010807c03b0807c03a0198f84663e1118f027807c02000f806802c00e8f02780bc03e010007c034016,0xce90cbb0c8d0c600c320c050bef0bd90bc30bad0b970b810b1d0ab90a5509f1098d095f0931090308ed08d708c108ab089508670803079f073b070d06df06b206840657062a061405fe05e80584052004bc0458042a03fc03cf03a103740347031902eb02bd028f02610234020601d801aa017c014f012100f400de00c800640000)) else (if page < 3 then (0x710308144023c40a2049008e10288124023c40a204d008e102881340234409a049008f1028813c023840a204f008f1030814409f840a204f024d10278134023c40a204f026d3c25f4e06701b80bc050027812801d4e06701b80bc04f025011801d4d096fd036817409b840ba051026d3019806c028013409404400651026811401b4409a04b006f1034814409344092045004d1421f4109bd0425f41096d042534108fd0423b4108cd0422340060020008203e01e00e0061fc07e03b01bfe03b01b807ff01d80dc05f3b097cec25b3b094cec23b3b08cdd81ec07601bbb03d80ec0577603b015806eec0f603d01dcdc25f37096cd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805edc0ee03f01bdb80fc06e027e2031014804788104062029820310148047880c405a011e204101880b7880c405a029c405a029008c101880b4053c406202f008f101880bc053880bc052011,0xae30ab50a870a590a2b09fd09cf09a109730945091708e908bb08a5084107dd07c70799076b070706d906ab067d064f06390623060d05f705e105cb05b5059f0589052504f704ca049d04870471045b0445042f040003d103a20373035d034702e302b402850256022701f801ca019c016e0140011200e400b70089005b002d0000) else (if page < 4 then (0xfe06f03580bf881bc09e02ffe07103780bf881bc0ce02fe206f033813ff81c40de067e206f03580bff81c40de06bb68426d80ec03e01c00da06a0320132d80ec03801b40d406402600b3e81b40ca02de206d02680b7e81c40da02de206d03280b7e81c40da065da06b02680b7e81b40d602de206d03580b6d2147b403a00e00690330190090028f206902480a7c81c40d2029f20710348127c81a40ca029f207103481974819c092029f206903380a7881a40ce029e20690338127c81c40d2067b08506c212db084a6c211fb08476c2111b0038010006102f01700b0050b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020c205f02c8147f817c09e01ffe05f02b807ff817c0b601ffe05f02d813ff81840be01ffe06102f813f0817c0ae01ffe06102f815f0817c0b601ffe06102f816ee815409a01dc205d02a8076e816c09a01dc205d02d8077c8164092019f206102c8067c81840b2049f205902a8067081640aa019f205902b8067c81840b2057,0xc700c420c140be60bb80b8a0b5c0b2e0b000aea0a860a2209f409c60998096a093c090e08e008b2089c0838080a07dc07ae07800752072406f606c8069a066c06560640062a061405fe05e80584052004bc045803f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x1520990488226fe179bf85c6fe161bf853efe141bf84eefe137bf84befe12dbf84a6fe11fbf8476fe119bf8446fc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0ec06e02f00fbf81ec0de05fbe85e6fa12fbe84b6f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40e806c02e00f3d81ac0b603bfe07b02d80eff81ec0d603bfa07b03580eff81f40f603bbc85c6f2161bc8506f213bbc84def212fbc84b6f2129bc847ef211dbc8466f2111bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038fe07703380dfc81dc0ae037f207703380dff81e40ee037b88506e212fb884b6e2129b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030e206d0348146dc0ee03801bc0d406602700bbf81bc09e02ffe06f03380bff81bc0ce04f,0xbc90b9a0b840b6e0b580b420b2c0b160b000aea0ad40abe0aa80a920a7c0a660a02099e093a090c08f608e008ca08660802079e07700742071406e606b806a2068c06760660064a0634061e060805f205dc05c605b0054c04e80484042003f203c4039603680352033c0326031002ac024801e40180011c00ee008a005c002e0000)))) else (if page < 7 then (if page < 6 then (0x7702f815e0aa053023805dde0b1057829ec415e0a7047d882bc15608fec05e02c015a0aa05200b3b01780b005682a811802cec05e02b41540a404600b3b41620ad052d882b414a08dea05702b01560a204500abac1760af055f582ec15a0abbb05782b4157e20e905882a6e01600a90530290110028e805c02c01520a605200a3a01700a90530290110028e805c02c01520a604400a2c41520a7044d882a414e0a5e705b82bc14fce0b7054829edc15e0a9053f0028413c09c04c0240041820a104c82470414209d048e0828413a099a104e8264123c20c1050827f0414209f048f0828413e099c1050827c1334209f04c82478414209f04ee0828413e09da104f82741234209f04e8266f814009f04d025811c01ebc05002741340940460073841b20a104cdc028013209604a0220031b00b804c825812808800c6082c4142091d0058024411c08c044004344142091044e8824411a089a10488234113a20a1048823e8412208f044d0824411e08dd1067824411f4209f048823f3815c09e047822810c00ecf057827c11f9e0af048823f3c13e091047d7827c12208fdd066827411b5a09d048823764192099044d402601200890430210011920a904c822724152091044e48264122089,0xe570e010dd20da30d740d1e0cc80c720c430c140bbe0b8f0b600b310b020aac0a560a0009aa097b094c091d08ee08bf0869083a080b07dc07ad077e074f072006f106c2069306640635060605b0055a052b04d5047f045003fa03cb039c036d033e030f02e002b10282022c01fd01ce019f01700141011200e3008d005e002f0000) else (0x78834419a0c9f1068833c123c20d10678247c41c20d1067e8833c192091f1068833c193e20d10678337b81bc0d0067832818c04eee068033c1940c6047013bb81bc0d0067832811c04eec06e034019a0ca0620133b01a00cd065031011804cec06e034019a0ca0460133b01b80cd065031011804ceb0678334197e20e90688327a01b00d00648318188048e8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123641920c7062f3833c1920c7d1066832418bca0cd06483170417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102020c10588287fc17e0bb05bdf82ec16e09fbf05d82dc15ff40be05e02ec1640aa04d7d82ec15603bfb05f82ec0777e0bb05580efd817c0b805b82c814c096f705b829c06fee0bf05b80defc16e0a701bfb82e416e037b905b829c06fe00b105702b01500900187803001620ae0560240061e20b10548247c41820b1054e082c4152091f105882b4123e20c105882b7041620ad048f882c415a0a9b105682a4123820b105682a7c41620af048f883041620afc105882bc123e20b105782a6c415e0a9048e082c415e0a9f105882bc15b620af0568247041620af056d882bc15a0a9be05802bc1540a604700bbb817c0b005782a814c02e,0xecf0ea00e710e420e130de40db50d860d300cda0c840c2e0bd80b820b2c0afd0ace0a780a2209cc09760947091808e908ba0864080d07b607860757072806f906a306740645061605c0059105620533050404d5047f042903fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000)) else (if page < 8 then (0x4041fa0f9078c041fe0f1060c041fe0fd060c041fe0fd070c041fe0fd078c001fe0fa07b03b817c07e8003fc1f40ee06f02f80fd0007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f90107e83d41bb0107e83d41dbfa0fb0768377f41f60f506efe83ec1ea0ed8083f41f60dd8083f41f60ed8083f41f60f5fd07d83ac177fe0fd07d82ee000f907a03a01b00b803c7f83e41ee0b78003c41dc0ec07403400e10007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2020f106882c7c41da0d1058f883bc19e0aff1077839c15fe20ef075833ffc1e20ef075c041fa0f1076fe83b419a0adfd07883b415bfa0f10768337f41e20ed072fe83b41d60adfd07683ac19bfa0f107683afe41d20c9054f883a41ce0a9f607703a01ce0c6053019bd01d80e807283101480648003841bc0dc06c03400c1010708344143010708364143c20dd0688287841be0dd050f0837c1ba0d1fe070037c1b40d604f017bfc1be0cf04fff83841be09fff070837c19ffa0dd0668277f41c20dd04efe83841ba0cdf807003641ac0d40640163e01c00d906b0350130058f906c8324133e20e10688247c41a20c9048f883841a20c9,0xe6f0e3f0e0f0ddf0daf0d7f0d280cd10c7a0c240bcd0b9d0b6d0b3e0b0f0ae00ab00a800a500a2109f2099b096c091508be0868081107ba078a075b072c06fd06ce069f066f0640061105e205b305840555052604f704c80472041c03c5039503650336030702d802820253022401f501c601970168011200bc008d005e002f0000) else (if page < 9 then (0x7e026012607c00c78026012607000c66026012604c00c60026012604000c57026012602e00c56026012602c00c4f026012601e00c4e026012601c00c7f024c12007e0087e024c12007c0084982400e6010f004982400e0010e004982400c0010ce049824009c010cc0498240098010c80498240090010c00498240080010ae049824005c010ac04982400580109e049824003c0109c0498240038010980498240030010ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05dd902ce881472c09792049c7023d880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3201993009c880463c01f1a00d89004c041fc0f807803801800808083f41c20c18083f41e20c18083f41e20e18083f41f20e1,0x93b08ff08c30887084b080f07d30797075b071f06e306b40678063c060005c40588054c051004d40498045c0420040b03f603e103cc03b703a2038d03780363034e03390324030f02fa02e502d002bb02a60291027c02670252023d0228021301fe01e901d401bf01aa01950180016b01560141012c011700c00090006000300000) else (0x3c019c093038013b8019c093030013bf819809303f0133f019809303e0133c01980930380133f819009303f0123f019009303e0123c01900930380123f818009303f0103f018009303e01030012607302078030012607002070030012606002067030012604e02066030012604c0206403001260480207f02b812607e0177e02b812607c0177c02b812607801757024c0e602ef0057024c0e002ee0057024c0c002ece057024c09c02ecc057024c09802ec8057024c09002ec0057024c08002efe056024c0fc02cfc056024c0f802cf8056024c0f002cac04981cc059e00ac04981c0059c00ac04981800599c0ac0498138059980ac0498130059900ac0498120059800ac04981000595c0ac04980b8059fc09303f008fc0126070011e0024c080023ae04980b804758093016008ff813c09303f007bf013c09303e007a7812607300f78027812607000f70027812606000f67027812604e00f66027812604c00f64027812604800f60027812604000f57027812602e00f56027812602c00f4f024c04601efe04e024c0fc01cfc04e024c0f801cf004e024c0e001ce004e024c0c001ccc04e024c09801cc004e024c08001cae04e024c05c01cac04e024c05801c9e04e024c03c01cfe04c024c0fc018,0xe7e0e420e060dca0d8e0d520d160cda0c9e0c620c260bf70bbb0b7f0b430b070acb0a8f0a530a1709e809ac0970093408f808bc08800844080807cc079d0761072506e906ad0671063505f905ca059b056c053d050e04d204960467042b03ef03b30377033b02ff02c302870258021c01e001a40168012c00f000b40078003c0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x1a40ca025d6023ce023e6067d6067d6065ce065b604b00ddf02d806ee816c0375c08e017be05700bd902b805ef81640af5408a015b205500af502c8156e81640ab6c0af46063019809c048023801a880c40320150098048022d10188054026012008a004fa03d01dfa03b00efa03b016c101e80efc80e406f04072037ea015ea0259402bd407b9405a025b404a005ca029012d2025002da029012d500e8056a806402bd00c80565806c017580340171c02e007b802400f50068016a009002e802400bc00bd00e5bc58e07a60d0bfc0fc04981f80f9fc0f804981f80f1f80f804981f00f1fc09303f01cff81e009303f01c3f01e009303e01c3c01260730387f038012607e0307e038012607c03070024c0e6060f0070024c0e0060fe067024c0fc04efc067024c0f804e,0x94d092c0918090408f008dc08c808b40893087208510830080f07ee07cd07ac078b076a0749073506de06870630060f05ef05cf05ae058d056c055805440531051d04fc04dc04bb049b047b045a0439041a03f903d903b80399037a035b033d032d031502fd02e502a9026d0231020201c6018a015b011f00e300b40078003c0000) else (0x9600f007603001780b405200c8003f41f40f1070833417807cde05f028013e09a04b54828013209604a0247841820be05e02e0160040bf03f810007f03d01a40ce03ef807002000f207403401840bc05802800e00417e07f02000fe076038818409e03ee606b033818e086fd07a8397f41f20f5eb06582afec1d60cbed07582afdc1ce0c7f7077839fdc1d20e7ef074839fb41ca0a5f207503981c80a2eb073f583979c1cbe6093db049eb824f54127fa0bd05dde82ec13b7a0bb056e082f4177f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094f5052fa82e6e414bca0ad052f282a414b5a0a9052d9824e6c1272e09395049d1824e4c1172608793042f903a8157c81d40cbf40f2075f6073ee073ea073de06b015ef035812fd81bc0d7b40d604bee06f033e9033809fb81a40cfbc0d2067,0x9c80964090008b7086e081807b4071d06ac0670064e062c060a05e805c605a405820560053e051c04e004cb04b604a1048c04770462044d042b040903e703c503a30381035f033d02f402df02ca02b502930271024f023a0225021001fb01e601d101bc01a70186016501440130011c010800e700c600a500840063004200210000)) else (if page < 13 then (0x15809e04c024c06e02c00bca015c0ac054024c0d00370180023f41c20c105e02741270007f83e81c80de05f02dc1560938003fc1f40e405f02ec16e0af055824ff41c20bc04e824c1238009802080f807003001000740320160047e03e01ea0e4049d60270126090046f202b01500a5049c001ee0f1076039c1600708003f41e80f107582ec0f90007f83e81ce0be05c02dc12607ef90768394178093ea05702b0156093ce04f024011e08a0434001e20ec074034015fc20cc05e024c05a011006e002400a004101f00f00700300100044018008a804980a2000fd07d03d01cc0be05d82bc14a09303e7f833c15e09f049ee02f013a093048fe838413e09d049c600c205701c00dc04001900a70833c13e093048e782ec16e0a004f824c1231c04e01ec0b603c0100074029900a80498240113b68d5e09303c81840b30004101f00f007002d0100074034014008e082dc082037de05f027c126091047f302b81500a7049df028013e0930477a83a01600a90537503681980cb0455c0100071036018409e030017cb00e206c01e00ec05e02d0127a03041760b70520252e008003881a00c204f01800bee007903881b80d006102800c2e008003881b80d005001858010006102f01700a0020f207502f816e0b205802a414c0a204b0220051c20c105f02ec1700af0548102000e106082f81780b804f8102000e106082f81760b804c81023803c01000740340140064001fa0fa07a03b017607cc0050827c12604000e00625803c01800b40540240064001840b805802800f004001d00a00325c06e01f00c005e02a0134001fc0f407603081780b005001f0083fc19e0be04f826812c08e00f7082f813e09a04b023803d6003c81c40c205e02c01400416004001840bc0580280082fc08003f81e80ec05e01f5c010007103601a00a0030bc02000f207603401600716803801a40cc06402400a3c018008a04302100e0040,0x15ed1597152614dd146c13ee13a5131b12df12a31267121011b91148110c10d01087103d0fe70f500f2e0ea30e670e2b0def0d8b0d4f0cf90c950c590c0d0b830b540b0b0acf0a930a570a1b09b70953090a08a6084207eb079406fd069a063605d2057b052404ce047703fa03a3032602c3026d020901b2015b010400ad00560000) else (if page < 14 then (0x73e38a83a80d55f8114086042002800c004d0c65b0640123b583e00f1da8e820f203975707901cb880bae200eb880b6e200dbb583f80fddac1f807ceac72fe7c717e286edd60689d5c687d1065fd0c65dd0865bcbc637cb8635cb4633c6c5fbc685f9c645f7bf45d3bf05d1bec5cfb4c57fdf86af0006102c013407802000e80500237e04001fc0f407602780fa3809c02e00f007602000f80740291e04f017807c037010007c0340199c04001fc0b804101c00dc06002000e80680292c02080f005a02a0120074023c008003f81d80e206102c013c07c020b803c010007103601a009e030bc03e010007903b01c40ca038bc03e010007903a017c0ae03897047816e0ae03700f806e030017808003e01a0074001e20c105d8244077c20c105f02e015a0a90204400e2061014808002200e0047702ec1600af053023bfc1e40ef072033c1450006102f01600a003e010007c03400eff07903c41de0e40514e80f403e01e00ec05401ae8070303501936016e0990498247b819e0be05782a414c09194046016e0a803400e006e03001480800320088c00e006e02000c8050022007fc078824c0f8040f804001e40ec07403081780b005001c00839418a0bc05c024fa41ca0bc05c024fa41ce0be05c02dc127fc0fc07d83a8127f00c805c0264126088fe07703801a00cf065031812604ee105b8264126088,0xfbf0f8d0f340f020edd0eab0e860e700e5a0e440e2e0e090de40dcc0db40d9c0d840d6c0d540d3c0d240d0c0cf40cdc0cc40cac0c940c7c0c640c4c0c340c1d0bad0b560ae50a7409dd097908fc0898083407d0072b06e1068b062705de0595051804cf04780446040a03b4031c02b8027c01f201b6017a013100f500ac003c0000) else (0x47013803c0100074034011002fc02b010007903b01c40ca03c01c00c005a02a0124b015803c01800b4054011002d6024009203c01800b4054024010004401c00c9782b007803001680a804001d00d00325811c05600f006002d015008003a01a0067383241700b705482901112005001e00c004001d00d005002200e00673831c1700b00548292500a803400c00520260047903c41de0e4067828b880cf05d813e800c005d820008203b0105e02300f805b826010007903401600700370100066f00f804001e40ec07402480e2500a802480e006002901300933c17c09f04d026412c091e006f83681ac0ce04f75036819c0cb0456b03381900c70437f03e01ee0e606b7203501980c805a02b0150044012e406a033019004401200500180096903901a80cc0640117202d01580a8022009002800c004b7808802400a0030012da022009002800c004b4808802400a003001236022009002800c004a2808802400a0030012fe0ea03d01b80d806b02500aa5e0e603b01b80d0067023009a520e603b01b80d0067023009a820e603b01b80d0067023009af20e403a01b00d00650220092fe0d603b01780b0057023005af207401e00e006402400a4b40e803c01c00c8048014bf81d007803801900900294103a00f0070032012005282084022009002800c0040017a905f02f007c03cea06fe0b20196ac32d05200931b17e415c02ebf45d105600b32f18d4180040cb86330600102e9169c14409e011007ae8169c144022e086d907003680c005ae046ed07001836d1abc1ac0d402b01536c1b0c1ac056d5c699067013b971c0c1cc0e40330193961c5c1cc066e5870307201938b1bb41c8064e086db06d016b811b641b405ad8469906a0153b51cfc1e40f003901c3ab1cb41d406a,0x144713e3133f12db124411c6113b10e5105b10120fbb0f720f420eeb0e460de20d7e0d280cdf0ca30c670c2b0bbc0b4d0b030a940a4a0a0009b6096c092208be085a07f60792072e06ca0673061c05c5056e050a04cc049b046a0438040603d403a20356032402d802a6025a022801f601aa01780146011400e200b0007e00320000)))) else (if page < 18 then (if page < 16 then (0x3ab1c0c1fa0f205e02c015a0a4051019007602f01600afab1c0c0e206f03200be5806c01e00c005a02a00647013804d01e008003a01a00a71015c07601c00c005e026010007c02c00eb802000e206e03401340617004001c40d006502680c0023820be05d82e01520990488102a013003801800a404c02000c805800b7e04001fc0f407103380f806fd58e0606a0330192f011c07c027010007903b01c80b405601e00e004402000e806802400a00300125807103280f006002d01547007802d01000740340059b01bc0ce03e01c00dc064016f906482e01520a60520220051700ad054829814809104475638b83940e206f017df010007d03d01c40ca03ce202b813803001780b403e01d008f5638b83940fe071037f5638183900fe0710378192500a801b80c005a02901300230417c0b80548274122040e204d80fe06701f00e005e0169601c40ca03b01780b6b80f206e03380f806e03201800bc054016e2047c15006801c00c005202000c8023e016e0ae05602000f2071036019407c03c01d80e006e03001780b401dd58e060e403c81c40d4069ae04001f40e807103580f8076030017803bab1c0c1c8071036819805b5c090037014007c03b01800bc05a02000e804401d7804001fc0f207102480dc033e20c105f02f01700a002075638183900fe06f032013e7813005e02c00f804001f00c805801c008e8210107903040fc07203875638183900d40660325e01f008003c81d80d0058f2078839019e0cd05e02ec15a0a90514001820be05e02e0122040cd05e02c015a0aa05482440595007603400f806e03201800a404c02400b7c02a010007903b01d00d00380148098048008c105f02f01700ad04c82440817c04001f40e807103580f0077e40e406a03480a404401200500180095006801e00e006002d01500a404c00cae05401a007c03b01c00c005e02d014809801de20cd05e02b41540910167c02dc15c0a804001e40e807203880ec06e02f014808803e017009003a3e0f805702a010007903901c407c03b01b80bc052022009004401dc4080030417c0b80488102000fe07a03b01b807c03c01d80a80352005001e00c004001d00d004401c005f805402000f207603280e00600290135701e807c03c01d80c005e02a013006801d2e05701c40d603e01d80c005e00ec105f02ec1700a905002440817c09602000fa07a03880f007602f016d601e807c03b01800b405402000e80680190007f03d01d80bc03e010007c0340169602b007803001680a803a005,0x1cae1bfa1bae1b571af31a681a1119ad194a18cd1869182a172a16d3167c161815b5155f151314bc144b13ff13a6134212ec1288123e11b4113610510ff80f6e0f150e710e0d0db70d5e0cd40c7b0c2f0bd80b5b0b040aa10a170980091d08b9083d07c0072906d305ee051504be044103c4034702bd024c01e9016b00e100640000) else (if page < 17 then (0x1b60d5e0d606a7101fa0f106082f81700b0e2010407fd00dda06a0330193301580930480236500a8038819c06e0300148093880c5022c6013005801b808003e01900a4b015806c01800b405400c9701b807c03701800bc0540299402a00d003801b80bc05a029b4c09800c7883b416e0af054df826c11e07f03381760b704f027012608003b00f807603801b808003e0160074b01f80ac04e024c12007c02080f0054024ed07582f81600af0537f03e01c00cc06002ec15809804982400d805c028013c07602a01200838419a0bc04f8274127b80bc04e824c1192c05601b0078030016808f8813602f815c0820268c02600b003801b808003e01d00cd0407803b01800b404001d005f202d015006e02200c805c0140049700f806e03001780a801c007e2013c0820300100044018008fe070037c1b40d606744012007103080c003e01100700338812e038819c07c03001780b6fc11e07f02ec13c07f03881b80c203e01d807c032016cf05f02c015e0aa0535f81fc07f03c81c40dc05e01f00dff81e40c205e02800dc03e019bf03f810007f03d015c07c03700fc780fe05b01f00ec04001f00b4001e40ec06102f014006e01f00cc001fc0f405701f00dc04001f00d5e02c015a0aa05202323c09e02f00f807602000f807401d1804c016006e02000f80640115008003c81a009203801800a404802000cfc02000f206803081780b005001c00800320088003c81d80e806102f01700b003801047013806102a80ec04001f00e8053e013008003c81d80e805801c008003201600a7002ec13808003f81d80c205e02e016007c03b0100074029c008003c81d80c205e02c015407002000ecf02600f206102f00f806e02000f8074034019bf826010007903b018406e02000f8066ec15008003f81e40e203b01b80bc0532e057013c07c03001780a804d2805400dc06002f01680a40112905601ac07c03c01800bc05a02a0130092000f2071037019407603001780b63809c02e00f003e01d00a0033880c105ff10067c407002b810007103000c005e01fa0030010004101f00ec07003084012006e01f00b8040012004f007403001700ae05602a414c0a40187903a81c80b7054829ef00f804001e40e606801c6ec34c83681ac0d4,0x19b1197f1928190518c6188a18261803179f174816e41680165b161f151f1494144b1366131d12e1128a124011cf116b10fc109810340feb0f7a0f160e640e1b0daa0d480cd70c730c030b930b4a0ad90a7509eb095408d7086607cf0711068705f0057204f50491042d03a2033202ce02ab0295022401c0015c00df0096003f0000) else (0x3880f7078839012609001b80c0052010eac70309703a81d00cd060824c12006d03200f806e03001780a8052010e204001e20cc06082a012609001800bc05a01096013407803001680a8049e20eb05d82c015a0a4bc02000fe07903a01a00700378f02780fe05701f00dc04001f00d6c02e014009904b0253a01bb40e206f03200bff818008003f81d80dc05e02080f80780380187903c41de0e4057828af00f804001fc0f2068030815fab1c0c2f00f807202000fe07903881a80c8058e0a0f2b804a01000710360194070030014809002200dbc02000fa07903b01a00712805401a00ce030014804400f800ae04001b808203e01e00e006002f013003bc419e0be057829812208ea804801a00a003801800a404802000c804401d0007e83e81d80b903e7e83841980ac04e824f88093040f102000ff07e83041620ad049c001e20e406803001760b0056824c0f8040e202b80ec03001780a404001f00b0046000ff07e83b01760b7056824e5c03e01b80c005e02a014803be01d20e406402f81700b7054024f8416e0a80500264126090ac03d00f807603001680a804001f00e8047880fe07e03e41d40e405f02f0158093cb03880e106002f81580a804e02601260400168047ab1c0c1c807903501a4053fa0e005e024c0c002d0088037880f0056027013009304801d00e00300148083f81f00f106082f81700b705882ac150093e204001fa0fb07a83c41c80d005f02e0150093e204001f00f507883901c20c005c02b015009303f81f00800308003c41d80e706802f81700b7054024f880fa06002f012604001680af880e40660314127c408003fc1fa0f107203841700ac054024c0fdc4080030417c0bc05c0283f81f80ea05f02f01760ae056024e000f107703b01a00a9e2030015c09c049810006002d00f8047f41c00dd06002f01580a104f024c12005e02c010006002fe203c015c09c04981c006002d00f8047880ff07e83801be0dd057024c12007103000c005a0200077102680f006002f01680a80400110077102000ff07d03a01c20c00548290138093038010005b5c093048010406202df106f834417c0930488227f41c00dd049818005a011006f783ac17c0bc05d824ff41f20bb05c02901270007d03b01800a504981f0081c408003fc1ec0e405e02a412607ee203f815c0ac04f027012609003f7683ac17c0bc05d824e000ee07603a01c20dd05f02f017009f04981c0081c407d03041780aa049f0235783681ac0d4,0x1c361bb81ad01a3819e11998193418c3187a182e1797174e16ea1650163815a0154914e5144e13f81361131712ce12ab124711bc113e10da107610060fb00f260ea80e020da90d460cae0c240b8c0ac00a4209de09a1090908b2084207f8077a06bc063e057f05030451040803b2034f030602bd025901e80177012e0089003f0000))) else (if page < 19 then (0x5f02580bb04001f40e806c01e00ec06002d006741078024c0e1abc12606a03301900ad7809702000fa07903380f807003701800bc055c407c024c0f006a032010406002f01500880097c04001f40e806b01e00ec05bd041f009303c7f024c0fc06a0330193e41920b704c824c1233a09601e807c03c01d80c005a024005df81fc08003f81f40ec06e01f00effc1f20f6078839817c0bb05c02a014e093f7078032017c0bc05b82c01520a6052024f880af054824c12208801771015e0a904c824c1239a0bb05002741277c04001f40f206b01e00ec05bf20ea05f02f016e0af056824f880fa05782b4127780ad0500274126091e202b814009f0498243b01760af05682a4059fc0e005f02bc14009f049dc02b412609104400dc05e0279402a00700300148098022005f907282f01700ad049f101e20ae054824c0f804101800a8040019008f101fa0f1070833415209303e7101fa0f107082b015209d04981f3f417809d049818005a011006f101e20a904982440f8041e203c415e0a90498247c41ca0b705782a7c41d80e406802f81760b005782a414c093e203901900c5049f102f011807c038019009303c80e00400190045e02300f805b82000f205801c00dc04001900470037419809c049f101f00f105e02a4132093048d702b013c09304800b001ff20e806482e01520a604c825b6d1ac4127c4070827c12608ee203f41f20f1054824e580fe07302b012609003f01a807803b01800bc01ffc0e006702f815c09f0498242b8158093048010406202fb002000fe06102c012404001f008fc83a01ca0bc05c02a4127d00dda14105b82000fe06401f00ec06e03001780abc015809302080c405fc40a0839015a0a90498107880de04f824c11c01ee203fc1ce0b8053024f8814107202a412609003e01040218d015c0930175f81e00ae04982000fe07301f74038183980d5c407f83ac15a093e0617e07903c010007f03d01a80ce03e01bf101fe0e405e02bc152093eac7030e204b81c807103680f806002f016f101ec0af054824f880ff07e83e4152093,0x17ab171316e1169515fd1565150114cf1486143d13bf134e12c4123a11e31199115d10f91096105910100fc60f7d0f270ec40e600e170d7f0d1b0caa0c470bf00ba60b6a0ae00aa30a0b0973093708d3087d081a07f507b8076e06c906660610059f054904a20459040203b8036e02fd02cb0267023501f8016b01140087004a0000) else (if page < 20 then (0xea05f02dc1600af05682a814a0930177e83a816e0b005782b012609103c81c00b202cff07e83e41d00b703c7101f20e5056824f8817e07f03f0126076037010405c02cba009301b80a404e00a0027102fc0fe07e83ec1f20e806e82bc12609103f81e007c02eec075037019a0c40498230099abc12606a03301925807103580f007603001680925c0fe057024c0e206a033019007c030015009ba01cc0be05d82e01600af054829812602ee605f02ec1600af054829814a0930177883b817c0bb05782b414c02ec681c407c03c41d409303c0104063c407e83e41e20e8072024c0f8078fc07c832416e09303e00a4012007bf00fc07c83c41dc0eb05f02ec15e09303e0104062029afc128054024c07003701800b404c0110057101fa0f1075824c0f80780177101fa0eb057824ff012607c03501980c9f20f107503a4127e20ea0748324127c407f83f41e20ea057024c055c407c03c41d40af04981e0082031e203f81f80ea057824c0f802cbf03f810007f03b01b80d603e01dd7024c0d406603200bb880f907883a015c09303c01040632c07e83e01760ac04982400f004101e00a8049e20ee07603a01920af04881c2bf07102800f1049810405bc407e83e01e20ea07403941920af056024c0f00700320104055fa0ea07402f016e0b0052024c051c404981f4083fe0fb05f02e016e0b005782a814c0930175f810007f03e819c07c03b01b80bebf024c05201900780280135f82500a804981a0070030013003c015c407f83e414c093bc02000fa07903380e006e029f907282f016e0ad049ca015007903280e00600290137101fe0bc056024c0d206701600a7880ff07382a4127fe0be05702b0126090016004401f74038809302f806c01f7403880de049823803d74013809300e5d004f024c03d7c0af056027012609102080b0043c407b039017c0b005682a412602ce203dc1e00b005682a4126091bf00ac04980b25803c01d80c005a024008802fe41e00b804982200e004800c5d82801300930260070031e00bb050024c0e004c00e47807c037010007c034011003ee02ec13a0930460073701760ae049824005c02d006f101e20e605782a4127ac4126056,0x18f8187b17e4179b175e16e0168715c81565152614c2142a13a0132312c0124d11dc116c10b8102b0fc70f8a0f410f050ec90e650df40d900d1f0cd60c650bcd0b6a0b110a4509d509a5091b08aa085107d10794073006e70683061205d50565051904cd049b046903f90388032402f2028e022b01d5017f011b00d2006f00250000) else (0x57e09b022810c084037819c07c03801b80c80140090027101f80ae054824c083c404981980837809402dc10007903280e006e030014cb01f809303e01c40da06601e00c005a02ad5c0fd05d824c11804c00e5f81fc08003f81d80da06b01f00eff81fa0bb04982400fc02d006de025008003c81d80d003801800a40112e05700f8076030017809802200bba009804980636016e0990498220031c407f83f415809303e01c005c02c9703fc1e00be057024c0e003e01800a804c011bc04a015008003c81d80d003801800a404dfc0d805b824c12007e0148027880ff07e83d81e20ae04981fb880fd07882bc15a093ba009304800431a04b815c09303580f8076030013003b8812e03580f806002f014807c023fa0e505e02e0152093e807030337c03801700a90500264126058bc04a015009304001e40ec07101c00c004dd58e061c40b804b81fa09304881f80f2071033019007c030017809af0128054024c10007903881600700300135d005b824c1220790308166f011c04e02000f807b03c81d80e204901e00e004001d00d004ae807101bc093048807ae7024f880ff07e83c41d009304881f00e1fe0fd07883b01d00bb04982440f8070ff078033c17c09304701c003dc407f83f4154093e820fd07602ec12607e03e01d40e1fa0cd05e0274126091e203c41c80b0056824c051c4056824c0f204101880a7880fd07883941600ad04982440f9fa0eb05f02ec15a093,0x10930fdf0f950f650ee70e5c0e030d920d2f0cb10c400c0e0bc50b540abc0a3109ce096a092008ee086e07fd07b4078f072c06a105c6053b04e2041603ca03b2034102c40261022401b10168011100ba00490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1321 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7237 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000045000008080000000004184000000000610
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7238 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7238 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7238 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7238 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7238 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7238 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7238 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7238 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7238 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7238 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7238 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7238 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7238 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7238 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7238 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7238 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7238 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7238 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7238 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7238 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 41, refAt (1280+i.val)<7238 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1321) : refAt i<7238 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7238, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1321) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7238, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1321
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4330001c000c002305210008c08ac0023059b0008c1514002305470008c02fc0023014b0008c050c002301410008c1094002304270008c15cc0023059d0008c11b4002300110015c03240057072f0015c079c005708730015c07b4005704150015c06340057009d0015c155c0057005f0015c010c0057084d0015c0544005700470015c103c005501ed8236807b60b7a01ed82d3807b60b4a01ed823f807b6147601ed8478807b6050a01ed820d807b609e601ed80be8196a000704270001c1bbc0007040b0001c25940007046d0001c000c03db0a3b023f400160b4600058526800160af6000582e5800160b9e000582e6800160aee0005821e800160ba2000582bc80016137200058374800160dee000584868001611020005836f800160db60005836a800160d9e00058364800160e3a00058362800160de2000582a6800160dde00058376800160c82000582a48001610f600058469800160b42000582cf800160b3a0005832c80016014e000584b480016027e000580a4800160616000580e580016039200058279800160a2a000582e2800160fa6000584ef8001603da0005805f8001613b60005837e8001608da00058002807be12de047e80f6c1bbc03db09b900f6c293403db065900f6c0c2c03db01c900f6c145403db01cb00f6c13cc03db06f100f6c153403db087b00f6c1bb403db054900f6c234c03db064100f6c25a403db013f00f6c052403db00a700f6c171403db07d300f6c277c03db040b00f6c14dc03db042500f6c071c03db050f00f6c053c03db080f00f6c160c03db012100f6c052c03db04dd00f6c15dc03db057b00f6c15cc03db041300f6c032c03db08f900f6c186403db044300f6c13e403db01ed00f7c103403df052300f7c0dfc03df01ef0154c1d2c055309910154c11b4055308090154c0c5c055304a90154c0a3c055105c584dc81716149a05c5832c81716061605c580e4817160a2a05c582c0817160de205c582a68171610f605c58376817160a9205c58469817160dde05c583208171612d205c5809f8171604ea05c583798171609ba05c581a181716099205c584d5817160b8a09bf848582572061706f10185c15340617087b0185c1bb4061705490185c234c061706ef0185c1904061706590185c25a40617013f0185c09d406170a4d0185c029c061706f30185c1374061703430185c26e40617030b04dfc23dc137f053704dfc1324137f05c504dfc26ac137f090b04dfc2574137f051504dfc087c123909ab826e826ae084e09ab8526826ae137209ab8376826ae13ee09ab81118146212d306f304b4c1bbc12d304dd04b4c0d0c12d305cb04b4c173c12d305cd04b4c293412d3057704b4c10f412d305d104b4c15e412d309b904b4c1ba412d306f704b4c243412d3088104b4c1b7c12d306db04b4c1b5412d306cf04b4c168c12d3011304b4c041c12d3050f04b4c132412d305c504b4c281412d3051504b4c26ac12d3095d04b4c23ac13b9030b837680c2e149a030b832c80c2e014e030b84dc80c2e0de2030b82a680c2e0dde030b832080c2e0a92030b843d80c2e11a6030b82c380c2e06160969828a825a6123a09698083825a6140a04c8848ec04fc123b0149048ec08fc1469030b837680c2e149a030b832c80c2e014e030b837980c2e0dde030b826e80c2e0686030b821e80c2e1372030b837880c2e0a9a030b832080c2e0a92030b843d80c2e11a6030b82e080c2e123a030b819b80c2e06160969828c825a612d209bf8287826fe022609bf847b826fe0a6e09bf8264826fe0b8a09bf848582572061704450185c1bb406170a4d0185c1964061700a70185c1bcc061706ef0185c1374061703430185c172c061705cf0185c1734061705770185c10f4061705d10185c15e4061709b90185c1ba4061706f70185c2434061708810185c1b7c061706db0185c1b54061706cf0185c1bc40617054d0185c1904061705490185c21ec061708d30185c114c061701f50185c143c0617030b04dfc23dc137f010704dfc2774139508f7809f823de029200b28185c1bcc0617041d0185c14dc061704c90185c272c0617030b047b42476088a091d837682476149a091d832c82476014e091d8379824760dde091d826e824760686091d8213824760b46091d82bd824760b96091d82e7824760b9a091d82bb82476087a091d82e8824760af2091d84dc824760dd2091d837b82476121a091d8440824760dbe091d836d824760daa091d8367824760d92091d838e824760d8a091d82a482476135e091d828c8247603ea091d82878247613ca091d84c982476020e091d84df824760a6e091d80a4802ca09bb05d1026ec293409bb0579026ec26e409bb06e9026ec1bdc09bb0573026ec10f409bb06f1026ec153409bb06ef026ec1bb409bb0641026ec152409bb087b026ec234c09bb05cb026ec173c09bb05cd026ec285409bb06c7026ec1b3409bb06d3026ec1b6409bb051b026ec200409bb04dd048ec02ac123b0a4f048ec1964123b063d048ec03fc123b013f048ec0524123b014d048ec08fc123b0a51048ec247414a700e70529c146414a705870529c160414a709af0529c28d40a290a518378829460a9a0a51843d829460dda0a5182a48294611a60a518377829460c820a5184dc8294609ba0a518527829460cb20a51807f82946027e0a51813a82946149a0a51821e829460c7a0a5182d1829460af60a5182e5829460b9e0a5182e6829460aee0a5182e8829460af20a518374829460dee0a5184868294611020a51836f829460db60a51836a829460d9e0a518364829460e3a0a518362829460de60a5180958294601860a5184d88294603920a5182c0829460b060a51828a82946135e0a51813081462136306f104d8c15341363087b04d8c1bb41363054904d8c234c136306ef04d8c19041363065904d8c03fc1363013f04d8c053c1363014904d8c2934136300ab04d8c203c136305a104d8c167c1363059d04d8c02cc136309b10528c1db414a305390528c294411b9) (ReplayFast.packedGroup 3 0x6c90001c1c74000706c50001c203c000706f30001c16840007059f0001c16740007012b0001c02fc000707ed0001c1464000709af0001c1454000701c30001c089c000700110001c000c005706fd0015c02b4005701210015c14ac0057004d0015c1cf4005704a90015c07dc00570655028040046084e001184b28004612c6001181418004608fe001180c6813ca000709b90001c1374000700050001c234c000706ef0001c0b4c0007087b0001c2934000706ed0001c1bc40007054d0001c1524000706410001c10f4000709830001c143c0007010d0001c04fc000702750001c1bcc0007012b0001c1fb4000705190001c26bc000705150001c240c0007044b0001c08fc000701c30001c089c0007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6410001c26e4000704dd0001c29340007043d0001c0014000709830001c143c0007010d0001c04fc000702750001c08fc0007014f0001c240c0007044b0001c0b4c000705a30001c15ec000705cb0001c173c000705cd0001c15dc000705d10001c15e4000706e90001c1bdc0007090d0001c2204000706df0001c1b6c000706d50001c1b3c0007) (ReplayFast.packedGroup 0 0x1c1bc40007054d0001c21ec000706ed0001c1524000708d30001c1bbc0007))))
def a0 : List (Nat × Nat) := [(1,0x3880fc049810405a02b), (2,0x1c407e02a0126041), (622,0x1c407e02b8126041), (1147,0x6002a010006802080f807803801800a404c024), (1166,0xc005402000f2076034010407c03c01c00c0052026), (1240,0x57e0e202b8150093034010405e00a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa270008c1764002309d70008c12dc002300ab0008c26e4002306f10008c1534002306410008c15240023087b0008c234c0023013f0008c05340023023f0008c0044005704230015c1794005706150015c080c005705870015c1604005701f90015c1bac00570a0b0015c24040057022b0263400460de2001182a68004610f600118376800460a9200118469800460dde0011832080046027e001180a780046149a001180018004613ae0011825b800460156001183798004607b6001182e4800460b56001182d480046141a001181a0800460996001181a280046040600118111800460f9e0011824b8004611da0011803c82372000b0a4d0002c10f4000b05d10002c168c000b00030002c1bcc000b05c90002c1bbc000b05bd0002c289c000b05d90002c1bb4000b06410002c1524000b087b0002c234c000b06f10002c16b4000b09190002c0ba4000b03b30002c202c000b0429017b4000e1372000383798000e0dde0003826e8000e084e000381a18000e000a000382de8000e05a600038001800460992001184aa8004612b60011817380046060a0011843080046136e06868001c26e4000704dd0001c29340007043d0001c0014000709830001c143c000706ef0001c0b4c000709030001c1bcc000703430001c109c000705a30001c15ec000705cb0001c173c000705cd0001c15dc000705d10001c15e4000706e90001c1bdc0007090d0001c2204000706df0001c1b6c000706d50001c1b3c000706c90001c1c74000706c50001c1bc40007054d0001c1bb4000706410001c15240007087b0001c234c000705a10001c167c0007059d0001c10940007010d0001c04fc0007014b0001c000c002300110015c25940057030f0015c258c0057040b0015c0a0c005709e70015c11fc005709670015c171c005704910015c0264005708530015c19cc005700490015c1e040df900118001800460de2001182a68004610f600118376800460a9200118469800460dde001183208004613720011826e80046149a0011821e80046000a001184c1800460a1e0011808680046027e0011813a800460436001180a580046028a001182128004605a600118481800460b7a00118379800460b4e00118236800460022002b828a800ae07aa002b828c800ae03ea002b83f6800ae089e002b8096800ae0056009d81068027602fa009d827980276075a009d84978027608fe009d804e8031e015a00c782e38031e092200c7800981dd2015b06ef0056c240c015b03d50056c16f4015b06f30056c0d0c015b05ab0056c16a4015b091f0056c0d04015b02eb0460400ae005600ad8377802b609ba00ad8002802b6120600ad84dc802b6002200ad828a802b607aa00ad8378802b60a9a00ad8376802b60a9200ad843d802b60a3200ad8225802b60c8200ad8526802b6087a00ad84c1802b60a1e00ad8086802b611a600ad80fa802b611da00ad821b802b60b9e00ad82bb802b60ba200ad82bc802b60dd200ad837b802b6121a00ad809f802b604ea00ad83f6802b6049600ad8383802b60de600ad8096802b6089e00ad8236802b6029e00ad80a1802b605a600ad82de802b6068600ad8213802b60b9600ad82e6802b6110200ad836f802b60db600ad836a802b60d9e00ad8364802b6142a00ad8363802b60d9a00ad8369802b60db200ad828d802b60b5600ad82d3802b60b5200ad821f802b60b0a00ad80e2802b613d200ad842b802b609e600ad838a802b6125e00ad8382802b608fe00ad804e802b60a6600ad8438802b60c8600ad84cf802b6092200ad817c802b60b8e03408015c1bbc005704dd0015c0014005709030015c26e4005700110015c1454005703d50015c1bc40057054d0015c1bb4005705490015c21ec005705190015c112c005706410015c29340057043d0015c260c0057050f0015c0434005708d30015c07d4005708ed0015c10dc005705cf0015c15dc005705d10015c15e4005706e90015c1bdc0057090d0015c04fc005702750015c1fb40057024b0015c1c1c005706f30015c04b40057046d0015c053c005702d30015c16f4005704210015c0d0c0057080f0015c2854005706c70015c1b34005706d30015c1b640057051b0015c1734005705a70015c172c005705a90015c1594005707150015c1c140057055f0015c1584005707310015c10740057002b0056c10fc015b05850056c0714015b02df0056c0484015b04f30056c0a14015b047f0056c0274015b01850056c011c015b06430056c1424015b04a90056c1244015b02bd02fd400ae0de2002b82a6800ae10f6002b8376800ae0a92002b8469800ae0dde002b8320800ae1372002b826e800ae149a002b821e800ae000a002b84c1800ae0a1e002b8086800ae027e002b82e5800ae142a002b8363800ae0d9a002b8369800ae0db2002b828d800ae0b9a002b82e7800ae0aee002b82e8800ae0af2002b8374800ae0dee002b8486800ae04ea002b8481800ae0022002b828a800ae07aa002b828c800ae0fda002b8125800ae0e0e002b8225800ae03ea002b8476800ae0aca002b838a800ae0e0a002b82af800ae101e002b82b0800ae0e62002b820e800ae0de6002b8096800ae08da002b8001800ae0436002b80a5800ae0286002b80a2800ae084a002b8169800ae0b7a002b8210800ae0b4e002b8106800ae0422002b83fa800ae02fe002b80be800ae018e002b827c800ae0a12002b8279800ae075a002b83f0800ae125e002b8205800ae08fe002b804e800ae0eea002b802f800ae0922002b8023800ae0b8e002b842e812a2002300030008c1bc40023054d0008c21ec002306ed0008c1524002308d30008c1bbc002306410008c26e4002304dd0008c29340023043d0008c0014002309830008c143c0023010d0008c04fc0023023f0008c052c002304250008c240c0023044b0008c16f4002306f30008c1734002305ab0008c16940023044d0008c070c002307570008c08ac002305450008c1124002308630008c171c002305b90008c16bc120d) (ReplayFast.packedGroup 3 0x2b823b800ae031604d48008c0014002300030008c29340023043d0008c1744002305a30008c1bcc002305c90008c1bbc002305bd0008c289c002305d90008c275c002309b90008c225c002300f90008c043400230943026b4001600060005852680016087a000582e8800160b4600058379800160b9200058377800160b7a00058513800160bb2000584eb8001613720005800280046096e00118008800ae1246002b84a18246a002305d10008c2934002305790008c15dc0023043d0008c172c002305cf0008c1734002300050008c264c002306cf0008c1b54002306db0008c1b7c002308810008c2434002306f70008c1bb4002300030008c168c002306f30008c1724002306ef0008c16f40023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b8488800ae0daa002b836d800ae0dbe002b8440800ae121a002b8378800ae0a9a002b843d800ae0dda002b82a4800ae11a6002b8320800ae0022002b809f800ae047e002b80a5800ae000a002b81ed800ae12e6002b810f800ae0386002b8115800ae0c0a002b82a2800ae0892002b8219800ae11f2002b81f7800ae0d32002b8268800ae071a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b8379800ae0b92002b8377800ae0b7a002b8513800ae0bb2002b82f2800ae0846002b84eb800ae1372002b84a1800ae09ae002b82bb800ae0b96002b82e7800ae0b9a) (ReplayFast.packedGroup 0 0xae149a002b821e800ae0ba2002b82d1800ae0006))))))
def a1 : List (Nat × Nat) := [(1,0xe203f0126041), (2,0x1c4054824c08202c), (8,0x1c4054824c082031), (21,0xe203e01560a9049824408202e), (86,0x3880fc07d03e41d00bc05782b0152093)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13f004dc26e40137002b004dc244c01370005004dc10940137094b004dc11dc0137009b004ec10c4013b009d0050c1354014301710050c05ec014301770050c134c014304cf0050c1344014303c10050c0a14014303630050c0e4401430a3b0050c1a0c0143066f0050c0d5c06d1009d800180276149a009d821e802760ba2009d82d1802760de6009d82e4802760dde009d82de80276144e009d82ec8027613ae009d803c8027609ae009d8378802760a9a009d843d802760dda009d82a48027611a6009d8320802760022009d809f802761372009d8015802761226009d84a4802760d02009d826880276050a009d80ba8133a013705d1004dc293401370579004dc15dc0137043d004dc172c013705cf004dc173401370003004dc168c013706f3004dc1724013706ef004dc16f401370a27004dc1764013709d7004dc2444013706d5004dc1b6c013706df004dc22040137090d004dc1bdc0137008b004dc1bac013709b9004dc01e4013704d7004dc2764013706f1004dc15340137087b004dc1bb401370549004dc234c01370641004dc00440137013f004dc00ac01370913004dc070401370005004dc0264013704d5004dc252401370681004dc19740137040b032d402660ba200998472802660b9e0099821c802660c52009980d680266032e0099838481912011700030045c29340117043d0045c1744011705a30045c1bcc011705c90045c1bbc011705bd0045c289c011705d90045c275c011700790045c135c011703af0045c1bc40117054d0045c21ec011706ed0045c1524011708d30045c1904011700110045c04fc011709b90045c00ac011709130045c0704011703db0045c114c011703470045c0fdc0117069f0045c2294011703f30045c0fc4011704310045c10dc011704350045c0e6c011704d50045c02840c5100798001801e60de6007982e4801e60dde007982de801e6144e00798378801e60a9a0079843d801e60dda007982a4801e611a600798320801e600220079809f801e6137200798015801e61226007982e8801e6149a007982bc801e60aee0079821e801e60b96007982e7801e60b9a007982d1801e60bb2007984eb801e612220079836a801e60db60079836f801e6110200798486801e60dee0079811f801e6029600798002801e607b60079803c8022e0846008b82f28022e011600998375802661202009984b980266043e009980e1802660456009982a28026608920099847c802660d6e009981f78026609a2009981c88121a011700790045c108c011704470045c000c011706f30045c1724011706ef0045c16f401170a270045c1bc40117054d0045c21ec011706ed0045c1524011708d30045c1904011700110045c04fc011709b90045c00ac011709130045c2934011705770045c10f4011705cb0045c173c011705cd0045c1744011705a30045c1764011709d70045c2444011706d50045c1b6c011706df0045c22040117090d0045c09d40117023f0045c052c011700050045c2394011702230045c24240117024b0045c1c240117092d0045c1b84011706dd0045c1b5c011707270045c1b240117008b004cc18640133041d004cc15140133088f004cc25cc013301c301154022e002a008b80098022e130a008b82688022e0722099c803cc001400f30425003cc004400f3002b003cc1bbc00f306ed003cc190400f30003003cc293400f3043d003cc174400f305a3003cc1bcc00f305c9003cc16f400f30a27003cc176400f309d7003cc111c00f3032b003cc1bc400f3054d003cc21ec00f30549003cc234c00f3013f003cc26e400f30913003cc15e400f30577003cc172c00f305cf003cc173400f30911003cc1b5400f306db003cc1b7c00f30881003cc243400f306f7003cc09d400f3014b003cc051c00f30141003cc0f6c00f30421003cc15ec00f305ab003cc168400f3059f003cc167400f305a9003cc283400f30341003cc1bac00f30333003cc0d1400f301f5003cc088c00f30909003cc126400f308ed003cc04ac00f3012d003cc069c00f30091003cc1dec00f30981003cc262400f306e1003cc1b7400f306d7003cc1c9c00f306c9003cc1c7400f306c5003cc1bf400f30991003cc003400f3001b003cc107400f30043003cc102c05c5002b82e8800ae149a002b82bc800ae0aee002b821e800ae0b96002b82e7800ae0b9a002b8001800ae0b46002b8379800ae0b92002b8377800ae0b7a002b8513800ae0bb2002b84eb800ae1222002b836a800ae0db6002b836f800ae1102002b8486800ae0dee002b8378800ae0a9a002b843d800ae0dda002b82a4800ae11a6002b8320800ae0022002b809f800ae04ea002b80a5800ae028a002b8002800ae084a002b81ed800ae1372002b8472800ae0b56002b82d4800ae1286002b826b800ae005600798506801e6068200798375801e6068a007980fa801e6044600798484801e6093200798476801e6025600798096801e60496007980d4801e60342007980d3801e60e1200798269801e609aa0079838b801e606f60079833a801e6090e00798045801e60a6a0079835e801e60eea007983fc801e6086a00798206801e609a2007981d8801e606c603668015c000c00570a4d0015c10f4005705d10015c168c005706f30015c1724005706ef0015c16f400570a270015c1764005709d70015c26e4005709430015c135c005705790015c15dc005705cb0015c173c005705cd0015c2444005706d50015c1b6c005706df0015c22040057090d0015c1bdc005706f10015c15340057087b0015c1bb4005705490015c234c005706410015c00440057013f0015c09d40057014b0015c0014005703db0015c2394005704230015c17940057002b003cc240400f3088f003cc17ac00f306eb003cc107400f303ef003cc187400f301f5003cc088c00f30909003cc23e400f30435003cc100400f308ed003cc04b400f3024b003cc134400f304d5003cc1c2400f30a09003cc066c00f30487003cc1c5c00f30535003cc026c0d71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2b8377800ae0c82002b8008800ae027e002b813a800ae047e002b8001800ae149a002b821e800ae0ba2002b82d1800ae0de6002b82e4800ae0b7a002b8513800ae0bb2002b84eb800ae07b6002b82bc800ae0aee002b84dc800ae11ca002b82e7800ae0b9a002b82d5800ae0b96002b82d4800ae1222002b836a800ae0db6002b836f800ae1102002b8486800ae0dee002b803c800ae09ae002b8494800ae13b2002b810f800ae0116002b8375800ae005600918211802460256009181a0802460bea0091830480246068a00918113802460456009182b2802460932009182cd80246034a0091838481c5a005700030015c29340057043d0015c1744005705a30015c1bcc005705c90015c1bbc005705bd0015c289c005705d90015c275c0057002b0048c1bc40123054d0048c21ec012306ed0048c1524012308d30048c1904012300110048c04fc012309b90048c244c01230091004dc01e4013704d7004dc27640137021f004dc0ebc01370929004dc08fc013703db004dc252c0137009b004ec11dc013b03ef004ec1124013b0763004ec08a4013b04cf004ec10cc013b0285051d402460836009180488027612ae0498804dc10d40137008b004dc000c01370a4d004dc10f4013705d1004dc168c013706f3004dc1724013706ef004dc16f401370a27004dc1764013709d7004dc01e4013704d7004dc0ebc013706f1004dc15340137087b004dc1bb401370549004dc234c01370641004dc00440137) (ReplayFast.packedGroup 0 0x2b8378800ae0a9a002b843d800ae0dda002b82a4800ae11a6))))
def a2 : List (Nat × Nat) := [(21,0x1c4054824c08202e), (76,0xd5e16004982000fe07903081700a0020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9182e4802461372009181ff8024613c20091833281872011706ef0045c00ac011700030045c234c0117087b0045c1bb4011705490045c1904011706f10045c1534011700050045c1964011706f30045c17040117088f0045c107401170a4d0045c029c011708f70045c10fc011709fb0045c04fc011701490045c02d4011701c70045c072c011702750045c17ac011700110045c1724011705790045c15dc0117043d0045c26e4011705cb0045c173c011705cd0045c2854011706c70045c1b34011706d30045c1b640117051b0045c2004011706e30045c1744011705a30045c1bdc0117090d0045c2204011706df0045c1b6c011706fb0045c1b54011706cf0045c2444011706c90045c275c011706ff0045c1764011707030045c1994011703ff0045c0f5c0117061d0045c197c011703870045c113c011703830045c28f4011705f50045c001c08dd002b8008800ae0dda002b8526800ae000a002b832c800ae014e002b8001800ae0af2002b82bb800ae087a002b84dc800ae0de2002b82a6800ae0dde002b8320800ae0a92002b843d800ae11a6002b8379800ae0b96002b82e7800ae0b9a002b850a800ae0d8e002b8366800ae0da6002b836c800ae0a36002b8400800ae0dc6002b82e8800ae09b6002b84b9800ae0df2002b84eb800ae121a002b837f800ae1102002b836f800ae0db6002b836a800ae0d9e002b8045800ae027e002b80a4800ae0296002b813a800ae0122002b80158026e07b2009b85068026e12b6009b82118026e1326009b829b8026e1386009b843a8026e11ee009b80658026e0e06009b821f8026e08860a108048c1bc40123054d0048c21ec012306ed0048c1524012308d30048c1bbc012306410048c022c0123013f0048c0524012305cb0048c173c012305cd0048c2934012305770048c10f4012309730048c2434012308810048c1b7c012306db0048c1b54012306cf0048c1744012305a30048c000c012300110048c136c012309d70048c176401230a150048c1b1c012306cd0048c1b4c012306d90048c146c012308010048c1b8c012306ff0048c1be4012300050048c1964012300a70048c15e4012305730048c1bcc0123044f0048c04ac0123095b0048c264c012305370048c21d4012308f70048c1d84012307030048c10fc012309bd037d4022e0b96008b82e78022e0b9a008b85268022e0aee008b821e8022e12e6008b84868022e1102008b836f8022e0db6008b836a8022e142a008b83638022e0d9a008b83698022e0db2008b828d8022e1002008b83718022e0006008b80088022e09b6008b84eb8022e0dfe008b837c8022e000a008b832c8022e0af2008b82e88022e0226008b84f181c0a005705170015c172c005705cf0015c173400570a4d0015c15dc0057043d0015c25cc0057090d0015c2204005706df0015c1b6c005706d50015c1b3c00570a150015c1b1c005706cd0015c1b4c005706d90015c146c005708010015c1b8c005700030015c0044005704db0015c275c005706ff0015c1be4005706ed0015c0014005706590015c029c005705790015c1bc40057054d0015c1bbc005706410015c15240057087b0015c234c005705d10015c1fb4005705f50015c1c0c00570a2f0015c2734005709930015c14dc11ed00118002800460cb20011800180046149a001182bc800460aee001182bd80046087a00118378800460a9a00118377800460dda00118320800460a920011843d8004611a600118379800460ba2001182e7800460b9a001182e5800460b46001182138004601fe0011809f8004604ea00118008800ae0846002b8095800ae0186002b8506800ae00f2002b8375800ae0dee002b8486800ae1102002b836f800ae0db6002b836a800ae0d9e002b8364800ae0e3a002b8362800ae1362002b80e4800ae00560516803cc080c00f302230130400ae0006002b8008800ae0846002b8506800ae0de2002b805e800ae0de6002b8095800ae0a9a002b843d800ae0dda002b82a4800ae11a6002b8377800ae0c82002b8002800ae0cb2002b807f800ae027e002b813a800ae0292002b8526800ae014e002b82e4800ae1372002b82e0800ae111e002b820e800ae10ea002b847b800ae087e002b82fa800ae0996002b8288800ae129a09e08008c1bc40023054d0008c21ec002306ed0008c1524002308d30008c1bbc002306410008c0014002306590008c03fc0023013f0008c0534002301490008c2934002300a70008c000c002305770008c15ec002305730008c1bcc002306150008c161c002305810008c2474002300b30008c1074002305390008c25dc002305c10447400160de600058001800160b9200058526800160af2000582b980016087a000584dc800160de2000582a6800160dde00058376800160c82000582a48001610f60005846980016101e000582e5800160b9e000582e680016142a00058363800160d9a00058369800160db20005828d800161002000582e8800160b46000582de80016144e00058385800160bb2000583728001613ae00058002800460022002b809f800ae029a002b80a7800ae047e002b8015801e6015600798423801e6017a0079830a801e601d20079840d801e60406007982c3801e60b02007983f1801e6081e0079803c8022e0a22008b83818022e09fe008b81a38022e1202008b837c8022e141e008b851b8022e0f62008b80238022e1226008b82198022e0d32047c803cc293400f306f1003cc153400f3087b003cc1bb400f30549003cc234c00f306ef003cc190400f30011003cc04fc00f3014d003cc00ac00f300ab003cc001400f300bd003cc185400f30581003cc161c00f30203003cc000c00f3043d003cc174400f305a3003cc1bcc00f305c9003cc16f400f30a27003cc176400f309d7003cc03a400f3023f003cc052c00f30425003cc0f6c00f30577003cc15ec00f30573003cc26e400f30943003cc24a400f303af003cc244c00f30927003cc1dec00f303f7003cc25dc00f3061d003cc11240455) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6590045c029c011706f10045c1534011706410045c15240117087b0045c234c0117080f0045c04fc011708f70045c05240117014f0045c10fc011701cb0045c1604011705830045c071c011700b50045c27ec011701210045c102c0117008b0048c1bac012308ed0048c10dc01230091004dc135c0137098f004dc001c01370047004dc11a4013704a5004dc0a3c122d00918377802460056009180018024611a60091843d802460dda009182a4802460c8200918378802460a9a00918002802460cb200918379802460b820091844780246083a0091852680246014e0091847b80246087e009184fd802460b06009182c080246027e0091813a802460116009183758024604c200918227802460bd6) (ReplayFast.packedGroup 2 0x246000a0091832c802460116009180838024602260091801580246002200918379802460006009182e4802460dde0091826b802460986009181a18024613ae095c8045c00ac011700030045c1bcc011706ef0045c17040117088f0045c1074011700110045c1bb401170a4d0045c00140117))))
def a3 : List (Nat × Nat) := [(2,0xe202a4126041), (8,0xe2024c08202f), (21,0x1c407c024c0f0041), (60,0x17e07f02000fe07a03380f806e02f), (69,0x1c404981e0082030), (72,0x1c4078024c0f0041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3004ec00ac013b0a2f004ec026c013b04e9004ec1bcc013b095b004ec0f64013b044f004ec0b9c013b09d7004ec1bbc013b0343004ec109c013b05c9004ec1bb4013b054b004ec1134013b08d3004ec1744013b05ab004ec169c013b059f004ec1694013b059d004ec168c013b0409004ec0f84013b03df004ec0f74013b0955004ec16e4013b0659004ec1074013b05b1004ec27fc013b01d3004ec1764013b0429004ec0c24013b02ef004ec10f4013b02d7004ec1a24013b045f004ec216c013b0339004ec1224013b05e1004ec178c013b02ff004ec103c013b009d0050c2314014304790050c025c014300070050c20bc014308d90050c14c4014302870050c02bc014304e10050c10c4014303590050c02e401430433002c402760de2009d82a8802760cb2009d80e980276142a009d8363802760d9a009d8001802760e42009d836d802760dbe009d83768027609de009d810e80276027a009d82a580276089a009d8469802760dde009d820d802760746009d81d080276013a00a1834080286058600a1820580286093600a180578028600c200a1813580286026600a1811a80286106e00a18130802860d3a00a18358802860b1e097a804ec000c013b045f004ec1964013b06ed004ec152c013b08d3004ec167c013b059d004ec11e4013b0007004ec20bc013b0287004ec0d6409c1009b83798026e05ce009b84ad8026e13ae009b83778026e0686009b82138026e0b92009b80018026e0b76009b81838026e069a009b84ff8026e07be02f68015c000c005706f10015c1bb4005704b90015c0114005704cb0015c04f4005500458377801160b760045837980116068600458228801160b4a004582298011607b2004585068011607f60045833b801160cce004582f6801160cae06308015c1bbc005700030015c12e4005705bb0015c1bcc005703430015c1724005704cb0015c00ac008b045b0022c1eb4008b03130022c101c008b034f0022c00140981002b8376800ae0996002b810e800ae0006002b825c800ae0116002b8261800ae005600458377801160b7600458379801160686004582e4801160a960045846980116008a009b82608026e080e009b833d8026e0c4a009b84548026e0c46009b83108026e090a009b832c8026e0836009b823a8026e0cfe009b82988026e03a6009b80038026e00be009b805c8026e045e0a408022c132c008b00030022c12e4008b008b0022c130c008b06f30022c1bbc008b03430022c1724008b04390022c05fc008b00950022c125c008b09530022c0aec008b02c10022c106c008b04850022c11d4008b05310022c062c0089009582088025609960095800180256097200958379802560dda009582d2802560b52009580d080256107e0095823a80256012a009b820b8026e0596009b84b08026e10ee02b2804ac132c012b01a1004ac024c012b06ed004ac0874012b0993004ac1b3c012b06d5004ac1b6c012b06df004ac1314012b04ad004ac234c012b06f1004ac1744012b08e5004ac173c012b0413004ac1214012b0091004ac1914012b0709004ac092c012b018f004ac097c012b0279004c4024600c2009182a88024603420091820c80246043a009182a580246089a00918305802460c2600918350802460372009180dd8024604820091812580246003a0091800d802460efe0091847981fa2011706ef0045c16ec011706f30045c0d0c01170315043e40116090a0045824b8011608720045837680116043a004582e5801160b9e004582e680116132600458367801160daa0045836d801160dbe00458440801160ba200458262801160dea0045800180116097200458379801160b9200458228801160a96004582268011611a600458378801160dde004582d28011602fe0045835a80116097e0045814a80116122e0045821b80116104a00458305801160c260045834780116086a0045812080116089e00458124801160892004582cc8011607de00458318801160bb608e68015c1bbc005700030015c12e4005705bb0015c275c005706f30015c0d0c005705c90015c1134005708d30015c1bc4005706ed0015c1744005705cd0015c16ac005705a70015c168c005704290015c0d34005705f70015c21f40057034f0015c0fec005704c10015c130c0057041b0015c132c0057013d0015c0874005700050015c116c005700450015c0454005706590015c240c005702d30015c1d5c005706270015c1784005706a50015c103c005700110015c125c005702c10015c0a54005704750015c12fc0057018b035a40046000a0011822d800460dda0011837880046027a0011820d8004600060011825c8004611a60011820c8004603420011841f8004608ea0011816580046050a0011824280046097600118419800460312001180dd82482000b06ed0002c1bc4000b013d0002c106c000b00030002c12e4000b02cd0002c0b3c000b02c50002c1214000b04750002c125c000b00610002c06841041000384698000e0de6000383788000e0dde000383768000e10f6000382a48000e0c82000382a68000e1372000385268000e0006000582e480016000a0011832c80046014e00118008800ae0056008b82268022e043e008b80e48022e123a008b82148022e0226008b80838022e0222008b85028022e096e008b851c8022e08b6008b81a18022e13ae008b84fe8022e044e008b811f8022e0ece008b820d8022e1332008b833a8022e0982008b84a98022e012a04968015c0044005700050015c1964005706f30015c000c005705c90015c29340057043d0015c26e40057087b0015c234c005706ef0015c1744005705a30015c00ac011705c10045c17ac0117008b0048c041c012301110048c0244013709d9004dc0ffc013705d9004dc274c013703d7004dc27e401370665004dc27ec013709c5004dc10cc013704cb004dc116c0137061d004dc0fb40137065f004dc10d4013709f3004dc10c401370385004dc0df401370279004dc1304013704bf004dc067c0369) (ReplayFast.packedGroup 4 0x97810e8025e0de20097809e8025e145e009782748025e089e009781738025e13ae009783778025e0686009782138025e0b92009782288025e0a96009784698025e0b56009782d38025e0b46009782db8025e083a009782d68025e0b62009784ff8025e0cb2009782ec8025e0852009781848025e05e2009780e98025e05ae009783448025e08be009781f68025e0672009782f08025e0bc60097817f8025e081e0097804b80286014200f9807c803fe02f200ff80bf803fe09c600ff81c68139a01f3041b007cc10d401f30003007cc117c01f30659007cc285401f306c7007cc1b3401f30721007cc1b6c01f306df007cc1bb401f3054b007cc234c01f306ef007cc236401f30099007cc11e401f304e7007cc1a0401f302b1007cc0e3401f3039f007cc191c01f308ad0063c10b406bd00a182268028604f200a181208028604c200a1835881f52012f0435004bc000c012f002b004bc026c012f045f004bc28bc012f04e9004bc1964012f01d3004bc2854012f06c7004bc1b34012f0721004bc1b6c012f06df004bc1bb4012f06f3004bc256c012f03d9004bc13bc012f021d004bc1bc4012f013d004bc113c012f06ef004bc0d0c012f054b004bc234c012f00970050c139c014309530050c05fc0143049b0050c024c014301a10050c026401430279012f4025e00060097822f8025e0cb2009783778025e071e009781c68025e118a009782448025e09c60097823c8025e02f20097804b82362013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9783668025e0006009780158025e0136009783908025e0db60097836f8025e1102009782e88025e09d60097837a8025e0dda009783798025e12b6009781ec8025e09de) (ReplayFast.packedGroup 0 0x97804e8025e0b96009782e78025e0b9a0097850a8025e0d8e))))
def a4 : List (Nat × Nat) := [(1,0x710126041), (2,0x1c4056028412609103f81e40c202c), (8,0x1c405602a414209304481fc0f206102800b003e00e), (21,0x7101fa0af056024c0f202c), (34,0x3880ff07e830415e093), (69,0x1c407e83c41820af), (72,0x9c04001fc0f207203081600a003e01d80dc04402000f8074024011), (74,0xe203f81780ac04981e40c205001f00b003e011), (75,0xe203f41700af052824c0f202c), (77,0x7101fa0c105782b412602c), (99,0x1d00d8068032418c0c4)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9782e58025e0b9a0097850a8025e0d8e009783668025e0e420097836d8025e0dbe009784408025e0056009782a78025e084a009783778025e0686009782e48025e0a96009782268025e11a6009784078025e0b56009782d38025e0b46009782108025e0b7a009784818025e05a6009785138025e0eae009782f08025e0f8a009783868025e0b320097829f8025e03c6009783588025e0efa0097839b8025e04660097839d8025e0852009780878025e0ac6009783528025e0c4e0097822f8025e0e2e009782078025e04fe009781478025e08f20097824d8025e0096009780d3801ea006b06ed001ac000c006b04ef001ac0874006b06f1001ac04f4006b05cb001ac173c006b05cd001ac2854006b06c7001ac1b34006b0721001ac1b6c006b06df001ac2204006b05d1001ac13ac006b06f5001ac12c4006b002b001ac153c006b09d7001ac1bcc006b06ef001ac0d0c006b054b001ac1134006b08d3001ac2394006b05ab001ac169c006b05a3001ac025c006b05d9001ac10f4006b02d7001ac1f04006b009d001ac1084006b05bd001ac1a24006b00a1001ac0994006b026d001ac09cc006b027b001ac09f4006b06b1001ac1ecc006b07d5001ac0304006b069d001ac1d0c006b052f001ac15c4006b0709001ac24b4006b06e1001ac1b74006b0723001ac1b3c006b06c9001ac1c74006b06c5001ac00d401f30429007cc043c01f30627007cc117c01f3027f007cc0a0c01f30479007cc1ef409c100358377800d60b7a00358210800d6088e00358378800d60a9e00358212800d613ae00358379800d60b9200358001800d611a600358376800d60b42003582cf800d60b3a00358107800d6019600358108800d610de0035820e800d60a860035829e800d602aa003584dd800d605be0035837e800d609c200358187800d6050a0035822f800d608f20035801a81a4a014309d70050c1744014305a30050c11340143002b0050c1bb4014300030050c13bc0143021d0050c025c014305d90050c10f40143009d0050c240c014305e10050c13ac014306f50050c172c014305cf0050c173401430a150050c1b1c014306cd0050c1c84014306db0050c1b7c014308810050c1f04014306ef0050c0b5c014306f10050c04f40143054f0050c1094014306f30050c0d0c014305c90050c152c014308d30050c0984014306bf0050c1f54014304e50050c14fc014306b10050c0734014306970050c090c014302370050c117c0143010f0050c181c014300c90050c05fc014300130050c25140911009d82e8802760006009d8275802760dea009d82e5802760b9e009d82e680276142a009d8363802760d9a009d8390802760db6009d836f802761102009d83e08027611a6009d8376802760a96009d8277802760de2009d809e80276043a009d804e80286096200a182a780286084a00a1822680286101e00a1837780286082600a1832c8028603a600a1829b80286021600a1805780286016600a1805280286014200f98130803e60faa00f982cc803e6149600f983be803e60e6e00f98121803e6046e00f9839d803e6017e00f98292803e60c0e00f98064803e610e600f982b1803e602b200f983a2803e602a605548050c042c014305370050c153c0143044d0050c09b40143027d0050c27b4014306b103f54025e0dda009783788025e0006009782778025e027a009782e58025e0b9e009782e68025e142a009783638025e0d9a009783908025e0db60097836f8025e11020097828e8025e0ba2009782758025e0dea009782a78025e11a6009782e98025e0876009783eb8025e0eae009781308025e1206009781358025e04da0097832c8025e0a6e009780858025e10ea009784f6827ba005706ed0015c152c005700030015c234c005706f30015c1bc4005706ef0015c2854005706c70015c1b34005705d10015c173c005705cd0015c172c0057002b004bc256c012f0a2f004bc113c012f03d9004bc026c012f04e9004bc13bc012f0721004bc13ac012f013d004bc0874012f06db004bc1bd4012f06df004bc2204012f051d004bc025c014305b30050c16f40143032f0050c16fc014306590050c11e4014301d30050c03e4014304290050c0c24014300a1007fc117c01ff07d7007fc001c01ff0261007fc09ac01ff027d0520403e60dda00f98378803e6000600f98379803e612b600f981ec803e6013600f98277803e6027a00f98517803e609d200f98227803e605ce00f98377803e6068600f98213803e60b9200f98469803e605ee00f98421803e6060200f98221803e6077600f98272803e6088a00f98271803e60d7e00f980b4803e604f602128050c234c014306ed0050c152c0143095b0050c113c014300030050c13bc014306f10050c04f40143021d0050c1744014304eb0050c1bd4014305cb0050c173c014305cd0050c2854014306c70050c1b34014307210050c1b6c014306df0050c22040143009d0050c1964014301d30050c10a4014303090050c117c014300070050c2904014300af0050c09f40143053b0050c1f5404c1009d82268027604d6009d811a8027604c2009d835881f52012f05cb004bc173c012f05cd004bc2854012f06c7004bc1b34012f0003004bc00ac012f009b004bc1c84012f06db004bc1b7c012f0881004bc1744012f04eb004bc1bd4012f06ed004bc1bcc012f095b004bc0f64012f04ef004bc0874012f06f1004bc04f4012f0a2f004bc13a4012f044f004bc0b9c012f09d7004bc1bbc012f0343004bc109c012f05c9004bc152c012f044d004bc234c012f05ab004bc169c012f05a5004bc168c012f0097004ec16e4013b0449004ec17b4013b03e3004ec1764013b0955004ec0bdc013b02d7004ec1964013b0429004ec0c24013b0339004ec074c013b045f004ec1784013b022b004ec0bfc013b027d004ec08d4013b0609004ec0984013b06bf004ec1f54013b04e5004ec14ec013b0295004ec02bc013b049b004ec102c013b0007004ec0684013b0479004ec1a0409cd) (ReplayFast.packedGroup 3 0x881001ac1474006b05d1001ac13ac006b06f5001ac1bc4006b002b001ac153c006b0425001ac275c006b06ed001ac152c006b044d001ac234c006b080f001ac1bcc006b08e5001ac13bc006b013d001ac0874006b0035004bc04ac012f0249004bc092c012f0701004bc1c24012f0097004ec1964013b01d3004ec14dc013b010b004ec1df4013b070d004ec27bc013b05d3004ec1f5c013b00a7004ec21d4013b07a9004ec08d4013b073f004ec08ac013b056b004ec166c0e2d009782e88025e11ca009782e78025e0006009782778025e0de20097801a8025e0496009783848025e13ae009782758025e0dea009781248025e0e02009783798025e025a009780958025e0dda0097810e8025e027a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x97810f8025e014e0097843a8025e0f3e0097806c8025e046a009780658025e11f2009783d88025e0886009782718025e0866009781f78025e071a009781c88025e09ce009782448025e0316009780098025e08f20097834c8117a006b05cb001ac173c006b05cd001ac2854006b06c7001ac1b34006b0003001ac1c84006b06db001ac1b7c006b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9780858025e0a6e009780e98025e0006009783798025e0b92009784578025e0de2009782a78025e084a009782288025e0dda009782a58025e089a009784698025e0dde) (ReplayFast.packedGroup 0 0x25e0cb2))))))
def a5 : List (Nat × Nat) := [(21,0x3880fd057824c0f202c), (26,0xe203f81fa0c0057824c0f2071), (75,0x7101fa0fa07a030015009303c81c40ce02d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x133813e804ce045a0133839b804ce0d7e01338130804ce007a01338293804ce0e9a02068089c16ac022706f30089c1724022705a50089c19b4022705b90089c1144022700030089c100c116500ff8207803fe086200ff8001803fe08be00ff8378803fe0a9e00ff8212803fe0de600ff8377803fe068600ff804b803fe01fe011381b98044e06ea011382718044e09c20113800a81de201ff0003007fc1bcc01ff06ef007fc0d0c01ff045f007fc025c01ff04e7007fc1bb401ff04ef007fc087401ff06f1007fc04f401ff0a15007fc1b1c01ff06cd007fc1c8401ff06db007fc1b7c01ff0425007fc152c01ff044d007fc234c01ff05d1007fc239401ff05cf007fc168401ff059f007fc139401ff0661007fc067c01ff0953007fc1a3c01ff018b007fc191401ff061b007fc1c2401ff0013007fc092c01ff006303c2402860dda00a180018028609de00a1810e80286013a00a182d0802860b3a00a182cf80286006a00a1830080286005600a18212802860de600a1837780286068600a182e480286089a00a182e6802860b5600a182d3802860b4a00a1818b8028601fe00a182e98028605ae00a181e1802860cda00a1819c802860d4a00a182dc80286052600a1814780286089200a1827280286093600a180d480286021a00a1821880286070a00a180508139a021b01130086c0ef4079d00ff8376803fe000600ff8277803fe043a00ff8015803fe013a00ff832c803fe0a6e00ff82d0803fe0b3a00ff82cf803fe006a00ff8300803fe13ae00ff8379803fe0dde00ff81a1803fe0b9200ff82a5803fe089a00ff8469803fe0ba200ff82e6803fe0b5600ff82d3803fe0b4600ff82ec803fe0eae00ff81da803fe0d1a00ff819c803fe083e00ff8099803fe09ce00ff8086803fe01fe013f821680442026704030099c0e140cbd00f9804e803e60cb200f982d0803e60b3a00f98001803e60b3e00f9801a803e60c0200f98015803e613ae00f98379803e60dde00f981a1803e60b9200f98226803e60ba200f982e6803e60b5600f982d3803e60b4600f98214803e6021200f9822f803e601f201338273804ce0806013381c2804ce02260133819c804ce05ae013382ec804ce076a013383458197a022707570089c1784022705df01e54016e0cb2005b80ea8016e0dda005b82a58016e089a005b80018016e11a6005b83778016e08f2005b82988016e031a005b81138016e045e005b811a8016e00b60113808d802c2022304e10088c102c022300090088c1a1408f100f98001803e6005600f9804e803e60cb200f98084803e608be00f98376803e609de00f9810e803e60a6e00f982d0803e60b3a00f982cf803e6006a00f98300803e613ae00f98379803e60dde00f981a1803e60b9200f982a5803e6089a00f98469803e60ba200f982e6803e60b5600f982d3803e60b4a00f982e5803e60b4600f9821c803e601f2011182ec804460eae011181da804460d1a011183458044606720111820f80446021a011182168044603120111807f8044607160111820580446001201118156811e2021b05a10086c1674021b059f0086c1804021b05cd0086c1384021b03830086c2704021b01070086c0f140bdd010782e68041e0b96010780638041e06ba010782198041e05020388807fc113401ff01d5007fc062401ff00b1007fc08d4044d00f98001803e6005600f9804e803e60cb200f98084803e608be00f98214803e60dda00f9810e803e60b4200f982ce803e60b3e00f9801a803e60c0200f98212803e60de600f98377803e6068600f982e4803e60b5600f982d2803e60ba600f9816b803e6078600f98344803e60cda00f98352803e60b7200f98149803e6051e00f98224803e609ca00f9824d803e6033e00f98050803e6086200f981e5803e6077a03ce8050c10e4014306ed0050c152c0143044d0050c000c014308d30050c1bbc014305cd0050c169c014305a50050c172c014308390050c11e4014306990050c10cc0143038b0050c1a3c014302890050c106c055d009d82d0802760b3a009d8001802760b3e009d801a802760c02009d850a802760d8e009d8366802760e42009d836d802760dbe009d80158027613ae009d8379802760dde009d81a180276084e009d82e48027608a2009d8469802760de2009d82e8802760b56009d82d3802760b46009d8210802760b7a009d84818027605a6009d84c180276127e009d8433802760622009d84a0802760d12009d82f080276122a009d849e802760cd6009d831c802760602009d8352802760c4e009d822f8027609de009d8218802760806009d819f80276081e009d82058027609ce009d81f780276086a009d804b802760132009d80db802760082009d800c800ea012f04e7004bc106c012f0093004bc254c093500358379800d60b9200358377800d6006a0097804b802760b7a009d85138241a012f002b004bc000c012f06f3004bc1724012f0035004bc0f64012f08af004bc1744012f04eb004bc1bd4012f06f1004bc153c012f0425004bc275c012f06ed004bc152c012f044d004bc234c012f06ef004bc1964012f0537004bc042c012f009d004bc1c04012f00970050c1df4014307e70050c0474014300d904d44025e0b96009782e78025e0b9a0097850a8025e0d8e009783668025e0006009783908025e0db60097836f8025e1102009784f78025e0e1a009782f68025a013b0659004ec042c013b0537004ec074c013b0447004ec2854013b06c7004ec1b34013b0003004ec1c84013b06db004ec1b7c013b06f1004ec153c013b06ed004ec152c013b044d004ec234c013b06ef004ec1744013b08e5004ec173c013b05cd004ec172c013b01db004ec27b4013b0217004ec0364013b0135004ec08dc013b06b3004ec0844013b00af004ec02cc013b04e5004ec162c013b040b004ec0474013b0117004ec1954013b069d004ec1ec4013b022b004ec126c013b059b004ec0194013b0709004ec1914013b0717004ec139c013b0183004ec1a0408f1) (ReplayFast.packedGroup 3 0x6a50099c108c0267033f0099c0f24026703c70099c0fc4026704350099c0264026702790099c06f4026701bf0099c0904026700cb0099c292c02670a4503d9403fe086200ff8001803fe0de600ff8377803fe068600ff822f803fe012e00ff8376803fe09de00ff810e803fe0de200ff809e803fe0cb200ff829b803fe0b4200ff82ce803fe0b3e00ff8300803fe0b9600ff82e7803fe0b9a00ff850a803fe0d8e00ff8366803fe0e4200ff836d803fe0dbe00ff8440803fe0ba200ff8275803fe0dea00ff8258803fe0a9e00ff8213803fe0a9600ff8226803fe11a600ff8407803fe082600ff8207803fe01fe01338095804ce01820133805f804ce13de0133845e804ce0f1e01338115804ce014a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b007fc027401ff0659007fc14dc01ff05a1007fc167401ff059f007fc00d401ff0601007fc172c01ff05cf007fc173401ff0a15007fc1b1c01ff06cd007fc1c8401ff06db007fc1b7c01ff0881007fc174401ff04eb007fc1bd401ff054f007fc109401ff0427007fc172401ff0451007fc152c01ff08d3007fc10c401ff00ff0099c0bfc0267) (ReplayFast.packedGroup 1 0x1ff0003007fc1bcc01ff06ef007fc0d0c01ff045f007fc025c01ff04e7007fc1bb401ff04ef007fc087401ff06f1007fc04f401ff))))
def a6 : List (Nat × Nat) := [(26,0x7101fa0c0057824c0f2071), (45,0x7101800a804c024c0f2076024809003a008), (75,0xfe070030017c0af0498100042011), (78,0x7101fa0c005782a4126079), (80,0x3880fe07e83a01800b8057824c122079), (124,0x1c407f03f41800b8057824c0f2031), (127,0xe203f81fa0ee07203801a20c0057829812609003c81d00cc030), (131,0x1f00e807003401920c6062024c122048), (134,0x3f81fa0f807b83c41dc0e806b0340160070), (136,0x7c03201800b80498100052009), (137,0x1c407e83e01e20e407083001700ac054024c0fe030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6782c48019e0026006780b18019e03460066801fc0274007f0659001fc000c007f06ef001fc0284007f05bf001fc11e4007f0035001fc1684007f059d001fc167c007f0601001fc1744007f05a3001fc23ac007f005b001fc00ac007f06ed001fc13bc007f021d001fc0cbc007f09d7001fc1764007f0331001fc10f4007f03a9001fc0024007f00ff001fc117c007f0007001fc03e4007f0355001fc1394007f05b5001fc14dc007f05cb001fc173c007f05cd001fc2854007f06c7001fc1b34007f0721001fc1b6c007f06df001fc2204007f04eb001fc1bd4007f06f1001fc153c007f0425001fc1bcc007f0343001fc109c007f05c9001fc1144007f054b001fc1134007f0301001fc1a94007f0423001fc0cfc007f040f001fc00fc024708d70091c0f3c024703ef0091c100c024704310091c0dfc024704350091c025c024708d90091c138c0247085f0091c077c1179003f822f800fe084a003f8221800fe076e003f8065800fe09c6003f8068800fe002a003f80b5800fa01ff0317007fc0e0c01ff09c1007fc0ef4079500f982d0803e60b3a00f982cf803e60c0200f98214803e6021200f9822f803e6070600f984e0803e6077a03ca8004c1964001305370004c1bb40013054b0004c1134001300030004c234c001306f30004c17340013059f0004c1384001307590004c07540013018d0004c002401f30227007cc08d401f300af007cc10a401f30109007cc1a9401f30293022f4016e0006005b83778016e0142005b82df8016e08f2005b83768016e065e005b82778016e043a005b80158016e013a005b832c8016e0a6e005b82d08016e0b3a005b82cf8016e006a005b83008016e13ae005b83798016e0b92005b82a58016e089a005b84698016e087e005b84e88016e09c2005b80c68016e0012005b81138016e00b600f9811a803e6091200f98057803e6085200f98084803e60d4a00f9822f803e6052600f98147803e60cea00f98272803e6093600f98273803e6033e00f980b6820fa0143009d0050c16840143059d0050c000c0143059f0050c00d4014306010050c275c014306f30050c1bbc014303430050c17240143044d0050c028401f309d1007cc1a2c118d00a1807c802860dda00a180018028609de00a1810e802860de200a1809e80286005600a1804e802860cb200a1829b802860b4200a182ce802860b3e00a1801a802860c0200a1850a802860d8e00a18366802860e4200a1836d802860dbe00a184eb802860de600a1837780286068600a182e4802860a9600a182268028611a600a18407802860ba200a18472802860b9e00a182e6802860b5600a182d3802860b9600a182d180286014200ff822f803fe01fe012382ec8048e0eae0123821d8048e076a012383468048e06720123820f8048e0282012382cd8048e0246013f8095804fe0182013f84f7804fe0392013f8059804fe0f52013f8135804fe046a013f835f804fe04be013f8130804fe0f62013f8272804fe086e013f82b4804fe088a013f8219804fe0e2e013f8384804fe032e013f80d2804fe09ce013f824d804fe0806013f81bc804fe110a03a48091c05040247059b0091c1bb4024700030091c13bc0247021d0091c1bc40247013d0091c00ac0247009d0091c1964024705370091c172c024705cf0091c173402470a150091c1b1c024706cd0091c1c84024706db0091c1b7c024708810091c1744024704eb0091c1bd40247054f0091c275c0247054b0091c234c0247080f0091c23940247013f0091c09b4024700d90091c048c0287013500a1c02cc0287012100a1c0724028707eb00a1c09240287025f00a1c1a740287056f00a1c15a402870709038b405060dda014180018050609de0141810e805060de20141809e8050600560141804e805060cb20141829b805060b96014182e7805060b9a0141850a805060d8e01418366805060e420141836d805060dbe01418440805060ba201418275805060dea014182a78050613ae014182a580506089a0141846980506101e01418472805060226014180e4805060fd601418060805060492014180998050604520141809f8050604da0141809a805060e6a0141812f805060d3a014182b0805060ade01418357805060e120716809fc1094027f08f9009fc0334027f04e3009fc1034027f0013009fc27c4027f03910244404ce0182013382a7804ce084a0133813e804ce046e013385228032a0227044d0089c02cc022702350115403fe000600ff8050803fe08be00ff807c803fe09de00ff804e803fe0b4200ff82ce803fe0b3e00ff801a803fe0c0200ff8015803fe084a00ff8379803fe0dde00ff81a1803fe0b9200ff8226803fe0b5600ff82d2803fe0ba600ff821e803fe05ae00ff81e1803fe0cda00ff82dc803fe089200ff8089803fe01fe01338099804fe115e013f81ee822d2026700030099c11340267002b0099c1094026705a10099c16740267059f0099c00d4026706010099c0274026705d30099c044c026704e70099c16ac026706f30099c1724026705a50099c19b4026705b90099c1124026706ef0099c0d0c026705a70099c0b5c026703390099c178c026706590099c14dc026706f10099c153c02670133009fc08dc027f00cb009fc0334027f0443009fc1034027f08b1009fc004c027f03eb009fc261c091100698206801a6000600698379801a6086a00698034804fe130e04888099c1bb40267021d0099c1bc40267013d0099c1964026705370099c172c026705cf0099c173402670a150099c1b1c026706cd0099c000c026707210099c1b6c026706df0099c2204026705d10099c13ac026706f50099c153c026704250099c152c0267044d0099c234c026708e50099c23d4026707630099c08a4026708bd0099c1384026704330099c0604026706450099c0924026703590099c2604026707090099c102c026706e10099c065c026706dd0099c1824026707230099c09ac0267026d0099c1b3c026707d30099c26440267077b0099c1b2413e9) (ReplayFast.packedGroup 4 0x98395800260d86000982d9800260e520009819880026065e0009810e800260b42000982ce800260b3e0009801a800260c02000982e5800260b9e000982e680026142a00098363800260d9a00098390800260db60009836f800261102000982e88002609d60009837a800260962000982128002613ae000982138002608a2000982d1800260bb20009847580026087a0009802d80026075200098215800260012003f81aa800fe09ca003f807c800fe01fe003f822f800fe000e003f801f8019e00ce0097817f8025e067e0097804b80296080600a582fe8029611aa08be804bc001c012f06ed004bc000c012f04ef004bc0874012f06f1004bc04f4012f05cb004bc173c012f05cd004bc2854012f06c7004bc1b34012f0721004bc1b6c012f06df004bc2204012f05d1004bc13ac012f06f5004bc1bcc012f06ef004bc0d0c012f054b004bc1134012f08d3004bc139c012f00970052c062c014b019f0052c05c4014b082d0052c184c014b0249045e4019e0dda0067810e8019e0de20067809e8019e0cb20067829b8019e0a9e006782128019e0de6006783778019e0686006782a58019e11a6006782d58019e0b42006782cf8019e0826006782d48019e081e0067817c8019e0cc2006781a08019e0832006782278019e0d7e006781358019e04da0067813b8019e04fa006785258019e016a006784c88019e0f66006783dc8019e014a006780608019e0f26006783bd8019e0196006780668019e0e8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9823c8002600560009804e800260cb20009829b80026101e000982d5800260de2000982a7800260de6000981a1800260b92000983768002609de0009809e800260e5a) (ReplayFast.packedGroup 0 0x98001800260dde00098050800260b7e))))
def a7 : List (Nat × Nat) := [(4,0xe203f81fa0e406002bc126079), (45,0x1c407f03f41dc0e906002bc126079), (52,0x3880c0049817402a00d), (80,0xe203f81fa0c005c02bc126079), (137,0x2a010007903b01d00d003801800a404c024), (153,0x5e41fc08003f81d80d603e01d80c005a024)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa33001ac106c006b017f001c400060dde00018004800060b7600018379800060686000182d3800060b560001802280006089a000182e6800060ba6000183ab8000606720001820f800060b4a000182f6800060c62000182ed80006083a000182e480006144e0001832c80006087600018378800060056000182a780006084a00018228800060dda000182a580006000600018469800060ba2000182e7800060b960001845480006069a000183ca800060c3a000181f6800060836000182148000605f600018227800060002003580e9800d601660035805d800d601b20035811a800d613da00358401800d6006a006784b88019e0dd6006785218019e043e0067837b8019e0c32006780648019e0226006784868019e0252006780f38019e0a8e006784408019e0c3e0067827d8019e0926006781468291a006b05d1001ac1bb4006b054b001ac1134006b0659001ac074c006b08d3001ac02cc006b0235001ac200c006b06f5001ac09ac006b080f001ac1bc4006b0a15001ac1b1c006b06cd001ac1b4c006b06d9001ac146c006b05cf001ac1734006b05cb001ac04f4006b021d001ac1fb4006b08f5001ac097c006b07a9001ac1fac006b09ef001ac166c006b0437001ac15a4006b06df001ac1c14006b06db001ac1c54006b06d5001ac1c1c006b06cf001ac0694006b06c9001ac245c133500018228800060dde00018379800060b4a00018004800060bda00018318800060bb60001830e80006089e000182dd800060686000182d3800060b560001802280006089a000182e6800060ba6000183ab80006067200018001800060b92000181a68000605f60001817e800060852000181f6800060f2a0001845480006083e0001820e80006144e0001821d800060116000180158000613ae00018469800060de200018376800060b9e000182d0800060a220001823480006027a0001810e80006006a000183b48000600020067812f8019e086e0067801f8019e0342006782828019e071a006781cf8019e0c6e036c801fc245c0949000182868000609660001832c800060de2000182a780006084a00018376800060a96000182098000604d600018136800060166000183e980006129e000184c880006039200018003800060002003f83a9800fe08fa003f8060800fe0596003f8066800fe0026048e801ac1bb4006b0009001ac022c006b0045001ac1444006b021d001ac1bc4006b013d001ac1bcc006b06ef001ac0d0c006b05bb001ac000c006b0795001ac11a4006b050d001ac12cc006b05a5001ac17b4006b0631001ac176c006b0451001ac1724006b03ed001ac10d4006b061d001ac113c006b034d001ac10a4006b08a9001ac106c006b05a7001ac16ac006b044d001ac1734006b05d3001ac1d5c006b0339001ac107c006b041d001ac289c006b0659001ac1a2c006b068d001ac10ec006b002b001ac153c006b0425001ac152c006b08d3001ac167c006b0413001ac13fc006b05ef001ac1afc006b026b001ac09b4006b0279001ac02cc006b0761001ac1f4c006b094f001ac2644006b01c9001ac13c4006b040b001ac0004006b0753001ac0d74006b035b001ac0304006b0431001ac0e7c006b0433001ac0334006b01ad0449400260de60009837780026068600098228800260006000982d0800260b3e000982ce80026006a00098300800260012003f81ec800fe141a003f81fb800fe0cee003f82f6800fe076a061c8004c16840013059d0004c000c0013059f0004c00d4001306010004c1bcc001306ef0004c0d0c001304270004c1724001304510004c234c001306f10004c1bb4001304ef0004c0874001300a10004c16d40013032f0004c16fc001304790004c0024007f043b001fc0ed4007f003f0033c117c00cf03170033c016c00cf04e50033c019c012f0269004bc09e4012f0097004ec0c0c013b033f004ec235c013b03ef004ec100c013b0435004ec139c013b018b004ec067c013b01b3004ec106c013b008f004ec18ec0935009783768025e0de20097809e8025e0de6009782e48025e0006009782078025e051e0097824d8025e0352009780238025e00f60097803e8025e00c2009780478025e09120097833a8139a00b70293046d400fe0b42003f82ce800fe0006003f82cf800fe006a003f8300800fe0012003f81da800fe0876003f8377800fe0142003f82df800fe08f2003f82da800fe0b66003f8376800fe09de003f810e800fe0de2003f809e800fe0056003f804e800fe0cb2003f829b800fe0b96003f82e7800fe0b9a003f850a800fe0d8e003f8366800fe0e42003f836d800fe0dbe003f8440800fe0ba2003f8275800fe0dea003f82a7800fe084a003f82a5800fe11a6003f8084800fe000e003f801f8016e00ce005b82728016e078a005b802d8025e074e009784398025e012e00a583f580296018200a5852280296139200a58065802960b1a00a5806c8029602c200a580578029603aa00a582708029606ea00a581a88029607a600a5827180296080600a5800a8029602b600a580bb8139a012f0659004bc1bcc012f06ef004bc0d0c012f06ed004bc152c012f044d004bc000c012f08d3004bc203c012f05a7004bc16a4012f00a7004bc0724012f00b3004bc1ea4012f0235004bc011c012f07b1004bc126c012f018b004bc0a54012f060f02734019e0dda006783788019e0006006782778019e027a0067850a8019e0d8e006783668019e0e420067836d8019e0dbe006782288019e11a60067835f8019e089e006781248019e11ae006784f78019e0806006781008019e09ce006780cf80972007f043b001fc1964007f0537001fc172c007f05cf001fc1734007f0a15001fc1b1c007f06cd001fc000c007f0721001fc1b6c007f06df001fc2204007f05d1001fc13ac007f06f5001fc1bc4007f054f001fc1bb4007f054b001fc09ac007f026d001fc02d4007f00af001fc029c007f043f001fc0754007f07eb001fc0e9c007f04e1001fc0304007f0351001fc23e409c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1001ac101c006b06ef001ac16ec006b06f3001ac0d0c006b05a7001ac16ac006b0045001ac1134006b05cd001ac174c006b0757001ac0ce4006b041f001ac1694006b05ed001ac18c4006b041d001ac1724006b0a27001ac1964006b043b001ac1bc4006b002b001ac153c006b06ed001ac152c006b08d3001ac203c006b05cb001ac173c006b0a15001ac1b1c006b06cd001ac1b4c006b06d9001ac146c006b0801001ac1744006b01d3001ac042c006b00b3001ac09ac006b0215001ac0364006b0235001ac27b4006b0803001ac1bd4006b0035004bc04f4012f021d004bc23d4012f07a9004bc1ec4012f059b004bc159c012f0705004bc1c54012f0067004bc1fac012f0719004bc1c1c012f024b004bc065c04bd006783768019e0de20067809e8019e11a6006782e88019e11ca006782e78019e03ea006783f68019e0c560067812e8019e0496006780d581c6a006b06f1001ac00ac006b054f001ac1bbc006b06f3001ac1694006b0009001ac17b4006b0631001ac1074006b05bb001ac1724006b0a27001ac1964006b010b001ac0d0c006b05a7001ac16ac006b0045001ac1134006b05cd001ac174c006b0757001ac0ce4006b041f001ac1bb4006b054b001ac074c006b00b3001ac0364006b09ed001ac08d4006b00b7001ac0004006b0407001ac10ec006b08d3001ac25c4006b050b001ac087c006b07b1001ac10cc006b018b001ac1204006b0699001ac23c4006b046f001ac290c006b) (ReplayFast.packedGroup 0 0x1ac0024006b))))
def a8 : List (Nat × Nat) := [(0,0x7102000fd07282bc126079), (4,0x3880fd06002bc126079), (26,0x7101fa0e5057824c0f2071), (31,0x7101e00de04982380e001e), (45,0x1e20cf05f02bc14c091), (51,0xdb21c40bf05c01fc0e004981fc0ec071034019c0b2030)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80f0020c1cdc008305250020c08dc008309ed0020c090c008304250020c234c008300350020c1b24008306cf0020c1b54008306db0020c1b7c008309ef0020c078c008306070020c03240083073b0020c10c4008308e30020c21cc008301530020c0d7408c10035829b800d60de2003582a7800d60dda003584fa800d613220a2c800cc000400330009000cc022c003306ef000cc16ec0033002b000cc1094003306f3000cc0d0c003305c9000cc000c003305a5000cc0064006b0505001ac101c006b067b001ac17dc006b0625001ac1884006b08a9001ac1e54006b0429001ac1964006b066d001ac106c006b08b9001ac11240c61001982e5800660b9e001982e68006613ae001982e8800660b4600198000800660bb20019821e800660012001980458006612fa0019851280066110200198022800660a2200198377800660b7600198379800660686001982d3800660b560019816b800660672001982f080066089600198344800660de200198015800660a9e00198212800660b9200198376800660a960019846980066142a00198363800660d9a00198369800660db20019828d800661002001982d28006600320035801a8010608420041829b801060cda0041831880106008200a58052802de062600b78234802de002a00b7830c802de025600b78060802de013a00b7843c802de04d600b7813e8292a014b05cb0052c173c014b05cd0052c275c014b05d10052c168c014b05d90052c10f4014b008b0052c25f4014b0a250052c2204014b06ef0052c16ec014b06f30052c0d0c014b05a70052c16ac014b02d70052c0ce4014b05e10052c1bc4014b054f0052c1094014b04270052c1724014b00030052c1684014b034d0052c1a94014b03010052c0fa4014b03eb0052c108c014b08f90052c0334014b04f70052c1034014b00150052c27c4014b04690052c24ec014b03530052c0a4c014b075b01b3401060b96004182e7801060b9a004184be80106144a00418440801060a2200418376801060a9600418469801060de20041837780106142a00418363801060d9a00418369801060db20041828d801061002004181368010601b20041811b80106013a004185258010604920878800ac1034002b00150020c004c148d003582e5800d60b9e003582e6800d613ae003582e8800d60b4600358000800d60bb20035821e800d6001200358045800d612fa00358512800d6110200358376800d60de200358022800d60a220035809e800d60dde003582dd800d60de6003581a1800d60b4e003582d5800d605ae0035819c800d60bc200358344800d60056003582e4800d600060035832c800d6061a003581a7800d60d4a0035816e800d6053e00358234800d6006a0041802080296081a00a5800a8029600260a46801ac2854006b06c7001ac1b34006b06d3001ac1b64006b051b001ac0684006b019f001ac1294006b02950389400660dbe0019836d800660daa00198367800660d9200198376800660de20019809e800660dde001982dd800660de6001981a1800660b4e001982d5800660672001982258006600060019850a800660d8e00198366800660da60019836c800660a360019821480066069e0019835280066081e0019801a800660cb20019816e80066053e0019823480066003200a5802080296034200a580cf80296094a00a5814a81c4a0083029f0020c11a40083040b0020c103c0083041b0020c234c008300a10020c1294008302950020c0b04008304ff0020c11f4008301710020c062c008300410052c06dc0c1500a1820580286083600a18378802860dda00a1820c80286014200a581658029608fa00a580c580296008e07b68050c1064014304690050c102c0143041b0050c10e40143048f0050c0b44014308330050c0a14014300850050c13c40143017b0020400d6083600358376800d60de20035809e800d6084a003582a5800d6089a00358469800d60de600358377800d60b4a00358210800d6021200358336800d608d200358318800d6143600358166800d6058a00358224800d6091e00358252800d60452003580d0800d6046608328000c0024000300450000c022c000306ef0000c16ec0003002b0000c1bcc000303430000c17240003044d0000c000c000306f10000c1bb4000305cd0000c16ac000305a70000c1694000305d30000c10ec000305ed0000c289c000307570000c18c4000306590000c0ce40003041d0000c107c00030001001ac101c006b00350050c1444014305050050c04f4014300a10052c10a4014b01090052c0d3c014b04690052c106c014b02cd0052c0b14014b02cf0052c123c014b04a50052c11f4014b01a10052c0184104100a18376802860a2200a1810e8028612fa00a1832c802860a9600a182268028611a600a1837880286142a00a18363802860d9a00a18369802860db200a1828d802860b9e00a182e6802860b9600a18050802960aee00a580e480296121a00a5805980296022600a584408029604d600a5811a802960b3600a5804e8029611d200a5838280296049600a5838381c52014306ed0050c1bc4014305110050c04f40143097d0050c12cc014306590050c153c014304250050c234c0143080f0050c172c014305cf0050c173401430a150050c1b1c014306cd0050c1b4c014306d90050c146c014308010050c16840143059f0050c1674014305a30050c21e401430a250050c0304014302490050c2204014306df0050c1b6c014306d50050c1b3c014306c90050c1c74014306c50050c025c014307d30050c02740143026d0050c09c4014302730050c03340143096d0050c0484014305230050c14a40df9009d836f802760db6009d836a802760d9e009d8364802760dda009d8378802760a22009d809e8027611a6009d850a802760d8e009d8366802760da6009d836c802760a36009d835f8027604be009d838980276086e009d80d080276094a009d814a8267a012f00c1004bc153c012f0425004bc09ac012f00d9004bc29140195) (ReplayFast.packedGroup 4 0x8700190021c275c008705d10021c168c008700010021c1764008706ef0021c0024008705bb0021c1bcc008703430021c169c008705ab0021c0b5c008703390021c1784008706890021c10f4008706f10021c00ac0087054f0021c1094008704270021c1724008700030021c172c008705cf0021c173400870a150021c1b1c008706cd0021c1b4c008706d90021c146c008708010021c0294008706590021c0c34008706250021c0d3c008706a50021c0c04008702e10021c0b74008707190021c141c0087041b0021c103c008704230021c10740087040b0021c0a7c008706f50021c119c008707c10021c043c008708bb0021c032c008700d1002140296003200a584eb802960ba200a582d180296000200a582ec802960dde00a58004802960b7600a5837980296068600a582d3802960b5600a5816b80296067200a582f1802960bc200a58225802960d1200a5821e80296008a00a5801580296084a00a582e4802960dda00a582a580296089a00a580018029611a600a58378802960b4a00a58210802960a6e00a580e980296021600a58336802960c6200a5822480296022600a5811580296023600a5808b80296046600a5813e80296047600a58020802960f5a00a5818980296080e00a581f580296069e00a58352802960ca600a5820d80296058a00a5820780296052600a584328128a008304210020c14dc0083010b0020c08d4008300af0020c102c008306f10020c153c0083))
def a9 : List (Nat × Nat) := [(0,0x3880fd07282bc126079), (10,0x1ab81fa0bb04980b402200d), (12,0x3880fd057824c0f2070), (26,0xba01c4096024c12003001680a404e004), (32,0x7102f20e8072031812609003a01c40d006601c00b4052027), (33,0x3880fd057824c0f2060), (75,0x4a41fc08003f81d80d603e01d80c005a024), (78,0x1ab838817e07f03c015e09303d01d80e0061), (80,0xe203c01820a9050824c12008903c81c00c205e01f007c01c00c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4980b380126047200498317801260c6a004980b2801260d62004980e1801260b1209ee8020c103c008300010020c1bcc008305c90020c1bb40083054b0020c1134008300030020c234c008306f10020c1bbc00830a150020c1b1c008306cd0020c1744008300410024c1964009305bd0024c289c00930049007cc1c8401f304eb007cc133401f304ef007cc1b6c01f306f5007cc04e401f301fb007cc1b7c01f300cf007cc126c01f30345007cc18fc01f30437007cc210401f3026f007cc09f401f3078b007cc038c01f306b1007cc02ac13dd00cf80fd8033e0de200cf83768033e027200cf84698033e0de600cf83778033e017600cf80728033e025600cf80948033e04c200cf813481ab2017705cb005dc173c017705cd005dc2204017706ed005dc152c0177044d005dc234c017706f1005dc1744017708e5005dc09bc01770239005dc09840177025d005dc27240177024b005dc069c017707c5005dc1c240177022b005dc166c0e2d004983778012600820049832c801260b7a00498379801260b920049851380126081e0049822380126000200498376801260a9600498226801260006004982e8801260b56004982d3801261022004983d680126064a004983e8801260fe2004983c480126080e0049814f8012605320049802180126000a004980578012606720049820f80126100a004981ed8012611060049821180126016e00498024802ee09be00bb8240802ee095600bb802381fda016f08d3005bc1354016f080d0251401260dda0049837880126027a00498024802de093200b78243802de08ee00b780d0802de00c208208024c1bb4009306f10024c04f40093054f0024c111c0093054b0024c1134009308d30024c203c009306f30024c104c009301fb0024c0394009300ef0024c09bc009301250024c08e40093090f0024c09840093025d0024c04840093012d0024c092c0093019b0024c0684009304830024c11cc009304950024c1ddc009307e50024c0124016f000f03f4402be0cb200af8377802be0dda00af82e8802be0b9a00af82d5802be0b4e00af82d1802be066e00af83ab802be0bae06268002c132c000b000502604010e064a004384088010e084a004384ca8265a0083040f0020c0004008306f30020c17240083044d0020c000c008306f10020c1bbc008306ed0020c10840083002b0020c2044008305bb0020c1eb4008300190020c101c008307a50020c0c7c0083034f0020c0a64008302cd0020c0104008704df0021c1264008704d50021c121c008704770021c04f4008701a10021c0184104100418210801060dda004182a58010611a600418379801060de20041840e801060146004182408010609560041802381fda005704210015c000c005708d30015c1bcc005706f10015c1bb4005704cd0015c207409dd00198379800660b9200198001800660dde001982e6800660b56001982d3800661022001982dd800660f5a00198004800660eae0019831e80ce2001306f30004c1724001306ef0004c1694001305d30004c175c0013066d0004c198c001306310004c0f74110500018379800060b9200018376800060a960001822680006000600018469800060de200018377800060ba2000182e7800060b56000182d3800060b42000182d2800060b4600018213800060686000184eb80006005600018212800060a9e00018004800060b7600018022800060002001982ec80066087a0019816b800660d120019819c800660896001982f0800660bc60019800c80106008600418210801060a6e004180e980106021600418336801060c6200418224801060226004181158010602360041808b8010604660041813e80106046e0041811d80106008200af83d6802be062600af81f4802be07d600af81a7802be0d4a00af8180802be0ca600af820d802be058a00af8207802be052600af8150802be053a00af8211802be0eb600af8432802be11f200af81b38127a008700430057c0064015f09d70057c1744015f05a30057c0004015f05d90057c1bbc015f00090057c16ec015f06f30057c0d0c015f05a70057c16ac015f02d70057c0ce4015f05e10057c112c015f06890057c0114015f06f10057c00ac015f054f0057c109c015f05c90057c1bb4015f054b0057c1134015f00030057c234c015f06590057c0c34015f034f0057c1a94015f03010057c0b74015f041b0057c103c015f04230057c0a7c015f00af005bc043c016f00cf005bc11bc016f013d005bc02dc017706b1005dc08cc0177027d005dc17c401770465005dc0a5401770459005dc06840177007f005dc04b40c1100b782e5802de0b9e00b782e6802de145a00b78364802de0d9e00b7836a802de0db600b7836f802de110200b78376802de0de200b78237802de027a00b782e8802de08d600b7837a802de081600b782d1802de0bb200b7821e802de0a9600b78226802de11a600b78377802de11ca00b784f7802de0faa00b78124802de139200b783a1802de0f2600b78132802de04fa00b782b8802de0e1200b78322802de126e00b783d8802de08aa00b780e8802de050a04608057c1bcc015f05c90057c000c015f06ef0057c0d0c015f00090057c16ec015f06590057c0c34015f034f0057c275c015f05d10057c168c015f00010057c1764015f02d70057c169c015f05ab0057c0ce4015f05e10057c1a94015f06890057c0b74015f029f0057c102c015f02e10057c1074015f04270057c0c04015f04230057c106c015f00430057c0064015f044b0057c10f4015f00450057c1bc4015f002b0057c153c015f04250057c1bb4015f054b0057c1134015f08d30057c1df4015f00af005bc27b4016f00cd005bc27bc016f06df005bc0054016f06db005bc28b4016f06d5005bc1b3c0d9100af8207802be11a600af8379802be0de200af8376802be01ae00af8136802be01a200af8052802be08de00af809e802be0be200af8232802be052a00af822c802be034200af803f802be025a06088052c05fc0075) (ReplayFast.packedGroup 3 0xff8377803fe0ba200ff82d1803fe0b7a00ff8513803fe134a00ff8351803fe0bb200ff8388803fe0bd200ff80e1803fe015600ff83a0803fe08560370807cc08e401f300f3007cc03c401f30003007cc126c01f306ed007cc152c01f308d3007cc1bc401f306ef007cc169c01f305a5007cc01f401f30833007cc046c01f30047007cc122401f30a21007cc11e401f302c902fc40126142a00498363801260d9a00498001801260e420049836d801260dbe00498378801260dda0049826680126027200498377801260de6004981a380126081e004982a580126089a00498469801260c7e0049814c801260c96004981ca80126086e004982728012609ce004980fe8012602de00498072801260432))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x881007cc174401f304eb007cc1bd401f306e7007cc1bc401f306ed007cc000401f304cd007cc04e401f30a0d007cc108c01f3054b007cc234c01f300e5007cc03cc01f30239007cc03e4021304370084c03fc021306590084c028c144100ff8226803fe0dda00ff82a5803fe11a600ff811c803fe0d6200ff8379803fe0ed200ff8506803fe0b92) (ReplayFast.packedGroup 1 0x1f305cb007cc173c01f305cd007cc285401f306c7007cc1b3401f30003007cc1c8401f306db007cc1b7c01f3))))
def a10 : List (Nat × Nat) := [(0,0x1c407e82bc126079), (2,0x1c407f03801580a104982440f202c), (4,0x1c408083f41ce0c105702b0150093), (12,0x3880fe07e83e01820ae05602a0126091), (21,0xe203f81800ae04981e40e2029), (32,0x7101fc0fd049824411e07903b01c4060020), (33,0xe203c01c80c105682a4126091), (36,0x1c407f830015c09f049824411e07903b01c406002a), (82,0x11004801c40c2030010004401c008), (87,0x1c407f03e01ee0be058024c110028), (91,0xe2038015c09e04981c40c0030), (93,0xeac6af0e204bc1fc0e404981fc0f207603881b807c01f), (103,0x3ab1abc3880fe07202b812607f03c81d80e2030017808003e00e), (124,0xe203fc1fa0d0067830013c09304881e40ec07103700c004000e), (127,0x3971c0c38812f07f83f41bc0d006782a412607903b01c40dc02f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8810091c1744024704eb0091c1bd4024704470091c234c024704b90091c153c024708150091c2414024709ef0091c27240247026d0091c09ec024706330091c08440247041d0091c10fc100d011f82268047e0002011f82238047e0056011f832c8047e0212011f83778047e0b7a011f80018047e099a011f82778047e03f6011f83768047e043a011f850a8047e0d8e011f83668047e0e42011f836d8047e0dbe011f83788047e0272011f83798047e0b92011f82a58047e11a6011f82d58047e0b52011f819a8047e0bbe011f81a08047e089e011f81308047e04da011f813e8047e0d62011f84f78047e023a011f825c8047e100e011f82a78047e083a09ec808ec0c6c132901098377804260b7a01098379804260de2010982e6804260b56010982d38042606760109819c804260eae010982eb804260cc60109818d82652004b05cb0012c173c004b05cd0012c2854004b06c70012c1b34004b00030012c1c84004b06db0012c1b7c004b08810012c1744004b04eb0012c1bd4004b06e70012c1bc4004b06ed0012c0004004b04cd0012c04e4004b04b10012c0104004b06f30012c1724004b054b0012c1134004b08d30012c1bbc004b05a30012c114c004b0a0d0012c108c004b01090012c045c004b01190012c042c004b04330012c1a64004b04790012c062c004b01830012c139c004b09810012c0fe4004b092b0012c1b84004b049b0012c1b74004b07230012c1b3c004b06c90012c1c74004b06c50012c0094023b05bd008ec289c023b09a5008ec222c023b0711008ec112c0d6100258023800960b42002582cf800960b3a0025832c80096014600258464800960fde0025801380096004a06fc808cc1bb402330001008cc000c023304cd008cc1bc402330139008cc283402330423008cc045c02330453008cc172c023305cf008cc173402330a15008cc1b1c023306cd008cc1c84023306db008cc1b7c02330881008cc1744023304eb008cc1bd4023306e7008cc152c02330243008cc08d402330237008cc017402330659008cc028c023309a9050f4045e0156011780fc8039a02170a0d0085c108c021705cb0085c173c021705cd0085c2854021706c70085c1b34021700030085c1c84021706db0085c1b7c021708810085c1744021704eb0085c1bd4021706e70085c1bc4021706ed0085c0004021704cd0085c04e4021706f30085c17240217054b0085c1134021708d30085c1bbc021700f90085c042c022f0659008bc16f4022f0a27008bc2694022f0711008bc1664022f01cd01124042e0a96010b82268042e03a6010b84368042e044a010b82cc81ff202130a0d0084c108c021305d10084c000c021304eb0084c1bd4021306e70084c0004021304cd0084c0104021306ed0084c152c021308d30084c03cc021300f50084c08e4021300490084c03e40213005d0084c1964021300a3050e403e6089a00f9810f803e6038607b08024c04dc009300ef0024c2854009306c70024c1b34009300030024c1c84009306db0024c1b7c009306f10024c1bb4009300010024c1334009301390024c1bcc009305c90024c1bbc009305d10024c2394009305cf0024c1734009305cb0024c10cc009306990024c11e40093018b0024c061c009301830024c139c009307170024c19d40093092b0024c1c24009304890024c126c009300650024c1544009305310024c19240d390041822380106000200418376801060a96004180018010611a600418379801060de20041837780106142a00418363801060d9a004182e8801060b9e004182e6801060b9600418207801060082004982c98012602320049808e8012604420049810e80126043e0049837a80126130200498373801260dc20049836e80126009200f98390803e6099a00f98277803e60e4600f9836d803e6141a00f98367803e60dbe00f98211803e60d9200f98440803e601d200f9810c803e601e600f9807a803e6047200f9802e803e60cb200f9850e803e603a600f98525803e60f3a00f9850d803e60ffa00f9825c803e609ce00f98108803e607f200f982218232a00bb05cb002ec173c00bb05cd002ec285400bb06c7002ec1b3400bb0003002ec1c8400bb06db002ec1b7c00bb0881002ec1bbc00bb06f3002ec0d1c00bb05c9002ec1bc400bb05d1002ec168c00bb05bd002ec289c00bb09a5002ec176400bb0711002ec280400bb07cd025c401260dda0049802080126043e0049810e801260dde0049808f80126023a0049808c801260b260049820780126000200498379801260b92004982a580126000600498469801260ba2004982e7801260b9a004982e5801261022004982dd801260f5a004982038012607f6004982858012609be00498375801260dee004985128012611020049836f801260db60049836a801260d9e00498364801261436004980248017601c6005d80768017601e6005d811c80176143a005d83f8801760fa2005d82408017600ba00f982988124a009304df0024c103c009306ed0024c152c0093044d0024c234c009306f30024c1bc4009305cb0024c173c009305cd0024c2854009306c70024c1b34009306d30024c1b640093051b0024c2004009301fd0024c23bc009305030024c1664009301cd0024c0a44009302250024c12ac009302330024c08e4009300830024c04a401d100418379801060b9200418001801060dde0041802080126068e00498024803e60b7600f981fd81eb2009300410024c2834009304230024c1bbc009306f30024c0d1c0093040f0024c111c009300010024c1bb40093054b0024c1134009300030024c234c009306f10024c2854009306c70024c1b34009305d10024c173c009305cd0024c16840093059f0024c172c009307210024c13ac009304cd0024c1b6c009306f50024c04e4009306df0024c22040093051d0024c012401f30297007cc0a6c01f300f90084c1ff4021307dd0084c1ac4021302370084c08e4021307cd0084c2324021304b90084c19640213031b0084c2654132d) (ReplayFast.packedGroup 4 0x47e0002011f80158047e0cb2011f80018047e099a011f82778047e03f6011f83768047e043a011f82e58047e0b9e011f82e68047e142a011f83638047e0d9a011f83908047e0db6011f836f8047e1102011f83788047e0272011f82e88047e09d6011f837a8047e0de6011f82e48047e0a96011f82268047e11a6011f82d18047e0256011f805e8047e04c2011f825c8047e04fa011f818d8047e0b5a011f835881ffa005306ef0014c00040053002b0014c1964005305bd0014c1bcc005305c90014c289c005300030014c1334005304ef0014c07ec005306f10014c1bb4005301390014c111c0053044d0014c1744005305a30014c045c005300e50014c18540053041f0014c0424005301230014c10940053031b0014c16b4005309510014c0bdc005307ab0014c20d4005302a50014c00a4023f03b302ec400a60dde00298000800a600560029832c800a60b7a00298001800a6099a00298379800a60b92002982e7800a60b56002982d3800a60b42002982eb800a6023e0029819c800a6068a0029824d800a60052013f8272804fe1376013f83b7804fe0c6e013f82ee80dba024700030091c1334024704ef0091c07ec024706f10091c1bb4024701390091c18540247041f0091c045c024706ef0091c00ac024706590091c16f40247021d0091c172c024705cf0091c173402470a150091c1b1c024706cd0091c1c84024706db0091c1b7c0247))
def a11 : List (Nat × Nat) := [(18,0x3880ff07e830012609103c81c4060020), (20,0xe204b81fc0fd060024c12208e03c81c406002a), (32,0x1c407e824c12208f03c81c4060020), (36,0x71025e0fd060024c12208e03c8164054020), (46,0x1cb838812c07f83f41800a904981c40cc02f), (124,0x5e0100079038819c0b0037), (132,0x3880fe07c03c015c0ab0548298126091), (133,0x7102f012e07f83f418009303c81c40b0030), (139,0x12e05701c40ce03e01b80c005e02a), (140,0x7102f212e07f83f418009304881e40e2030), (142,0x7101ee0f005682a4126091), (143,0x1c407f03f418009304881e40e202b), (145,0xe204b81fc0e406002b815809303c81c406002a)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41b0024c1694009300410024c17e4009304790024c1bbc009305bd0024c1bcc009305c90024c289c0093054b0024c203c009305a30024c0d1c00930a0d0024c2694009304230024c1764009304410024c2804009304b90024c153c009300490028c046400a301170028c042c00a3005d0028c27bc00a300550028c166400a3053f039a40126141a00498211801260ba2004980018012609d60049837a801260dce00498378801260dda0049800080126099a0049809c801260b4e00498007801260836004982d2801260082004982fc8012608f20049846980126101e0049807a8012604720049802e8012603f20049807c8012600a207ca8020c003c0083041b0020c0004008306ed0020c152c0083044d0020c000c008308d30020c1bc4008306ef0020c2854008306c70020c1b34008305d10020c173c008305cd0020c172c008306590020c074c008300190020c1c84008304eb0020c13340083002b0020c1b6c008306f50020c04e4008300a30020c2834008306df0020c108c008308810020c0104009309a90024c1db4009307fd0024c21b4009302390024c2874009304330024c015c00930699023c40106000600418226801060002004180078010608360041800c801060de6004182e4801060dda004182a5801060cb2004180e98010600560041850680106004a004184ac8010609120041821180106099a00418051801060de20041809c801060dde0041807980106046a0041840d8010602160041827280106086600418325801060d320041824d80106011204788012c172c004b05cf0012c1734004b0a150012c1b1c004b06cd0012c000c004b07210012c1b6c004b06df0012c2204004b04230012c1bc4004b06ed0012c1334004b01390012c1744004b04eb0012c1bd4004b06590012c1684004b05a30012c12e4004b02ed0012c153c004b05370012c21ac004b05d50012c0364004b00f30012c2414019500198379800660b9200198001800660dde00198408800660b76001983d680066069e001981fd80066063e00188007c0004001f06f30007c1724001f044d0007c000c001f08d30007c1bc4001f06ef0007c1bb4001f00250007c2044001f05bb0007c1eb4001f04070007c0fec001f000f0020c1964008300190020c1e940083031f0020c0d3c008302cd0020c0b14008300b70020c009c0083013f0020c207401d90027832c8009e03a6002782268009e11a6002783768009e045e002780138010609be0041823b80106043a004180c581ec2004f022f0013c02e4004f06590013c1bb4004f054b0013c234c004f06f30013c1bc4004f081d0013c028c004f04810013c062c1439000f80128003e0006000f83798003e0b92000f83778003e0b76000f84088003e0f5a000f81fd8003e080e000f80208003e088e000f80008003e0de2000f83768003e0826000f85138003e0fe2000f83e88003e0f12000f80218003e058a000f80028003e016e000f82a78003e0092000f80408003e0a26000f825a8003e09be000f82408003e0926000f82558003e027e000f809c8003e017a000f84238003e00c2000f82988003e008e000f80398003e010e000f80698003e025e000f83f38003e0eea000f83c08003e12e2000f834e8003e1042000f80418003e1052000f80078009e049a002780ce8009e004e074e8040c0104010300250040c1bcc010306ef0040c16ec010300030040c2044010307f10040c1f44010304470040c172401030a270040c010c010307890040c0b14010307ad0040c0fec010304070040c0014010300010040c02dc010300490040c1134010306f10040c1bb40103013d0040c0874010301410040c021c010302650040c0424010304990040c121c010304770040c011c010301a10040c0184010101098376804260de20109809e80426088e0109846980426017a010980fd804260c2a0109813080426083e01098227804260212088280a0c1bb40283021d00a0c1bc40283013d00a0c01040283002500a0c1bcc028306ef00a0c16ec0283000300a0c2044028307f100a0c1f440283044700a0c172402830a2700a0c010c0283078900a0c0b14028307ad00a0c0fec0283040700a0c00140283000100a0c02dc0283004900a0c153c0283032500a0c10840283054b00a0c1134028308d300a0c1734028305ab00a0c169c028300ed00a0c02f4028301fb00a0c18540283041f00a0c04240283033900a0c220c0283075700a0c177c028300af00a0c113c028303db00a0c0f84028303df00a0c0b840283040b00a0c0a0c028302a300a0c09840283041d00a0c24ec0283026d00a0c09f4028308f900a0c24e4028309f1023d403b60a9600ed824c803b6090e00ed823b803b6031608548024c000c009306f30024c1724009306ef0024c16ec009308110024c1eb4009303fb0024c0004009306ed0024c152c009300ed0024c04fc0093004900a0c12640283048700a0c11dc0283018b042a401260de2004982a7801260dda0049809c80126017a004980fd80122027f054b009fc1204027f0493009fc12ac027f018b042a401260472004981378012601de00498001801260de6004982e4801260dde004982dd801261022004983d68012607f6004980008012608a200498376801260a9600498469801260de2004982d0801260826004982d180126043a004981308012604ba004982f880126089e0049809680126086e004980d0801260942004984418012609060049817680126143200498448801260bd20049824e8012606ee036c8012c0104004b00010012c1bcc004b05c90012c1bb4004b054b0012c1134004b00030012c234c004b06f10012c1bbc004b0a150012c1b1c004b06cd0012c1744004b05cf0012c1734004b05cb0012c1c84004b04eb0012c1334004b06db0012c1bd4004b01390012c1b7c004b08810012c0094009304ef0024c00ac0093021d0024c07ec009306590024c16f400930a270024c047c009300290024c09bc009302390024c0124027f09c9009fc1ac411cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5c90014c289c0053000f0014c106c005300010014c000c005308d30014c1bc4005306ed0014c2854005306c70014c1b34005305d10014c169c005305a90014c1c84005304eb0014c1334005306db0014c1bd4005301390014c1b7c005300490014c13bc0053021d0014c07ec005300290028c09bc00a300bb0028c097400a3049b0028c10dc00a3034502fd400a6000200298001800a6099a00298024800a609de002980fd800a6023e00298378800a60dda0029809c800a600520051820780392009305d10024c000c009304eb0024c1bd4009306e70024c2854009306c70024c1b34009307210024c1b6c009306df0024c1bc4009306ed0024c0004009304cd0024c04e4009305a70024c003c0093) (ReplayFast.packedGroup 2 0x12600920051804980146013e04728024c11640093008f022a401060b4e004182d280106144600418219823c20053046f0014c024c0955000f80018003e0de6000f83778003e001e0029820d800a60082002982de800a600520049840881e22005306ef0014c0104005305bd0014c1bcc0053))))
def a12 : List (Nat × Nat) := [(7,0x7101fa09304881e40e2030), (12,0x1c407e83e01820ae0540280126091), (18,0x7101800ae05602ac15009303881a0070030), (19,0x7102320fe05702a013009303c81c40c2030), (20,0x3f813c09304801f80c2021), (32,0x3e01c00b80548280132093), (36,0x13c09804982400c2021), (118,0x46015c09e04e026012607903080dc05c020), (159,0x4601fc09e04e026012607e03c818406e020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd18068803ae01d6011983e68046611de00e48085c103c021700210085c245c0955010983778042601a6010982e8804260a2601098375804260dee0109828f804260b76010984088042611a601098379804260de201098376804260b4a01098306804260212010b80df8042e0482010b82a08042e0a8a010b82248042e0b32010b807c8042e0c62010b84b88042e0b5a010b84f68132a01a704330069c062c01a700d30085c28ec09010109821c804260dda010982a580426089a01098469804260dde010982e5804260b9e010982e680426142a01098363804260d9a01098369804260db20109828d804261002010982d5804260b4e010982f9804260d1e010980e680426038601098225804260e16010983878042605aa03388069c062c01a701890069c120401a70285027a401460002005180078014600520051800580146009e00518377801460b7600518379801460b9200518513801460836005184088014608a200518376801460a9600518469801460ba2005182d3801460b4a005182d18014607b2005185068014607f6005184d2801460cf200518445801460bb20051821b80146089600518443801460c3a005181f88014608920051821a80146105600518219801460316005180c48014600a200d3822a8034e08c200d3814280ab200a303fb0028c114400a306f30028c172400a303d90028c204400a306ef0028c16ec00a3000b0028c289c00a305d10028c168c00a309a50028c176400a308870028c0fc400a304350028c187400a304490028c16dc00a304410028c1bb400a3088b0028c0cdc00a3044b0028c000c00a3034d0028c234400a30a0d0028c19e400a304370028c000400a3000f0028c00a400a3004f0028c10e400a304210028c106c00a3054b0028c113400a308d30028c05fc00a301b10028c06dc00a302410028c1ac400a3022b0028c10fc00a301c30028c0b7c00a309ef0028c102c00a300a50028c00e400a3001504d14013e0dde004f82dd8013e0de6004f82e48013e144e004f820d8013e1022004f82288013e0006004f82e88013e0b46004f80278014607b2005185068014607f6005184d2801460cf2005181a6801460bb20051846880146110e005181f880146073a0051805b8014609aa00518233801460982005181cb80146113a00518011813f2009f06ef0027c16ec009f08110027c1bcc009f05c90027c000c009f050b0027c101c009f067b0027c1aa4009f062304444002e0052000b820d8002e0dde000b82dd8002e1022000b80078002e088e000b80008002e0de6000b82e48002e089a000b80018002e11a6000b83788002e0dda000b82098002e0cb2000b804f8002e0a26000b82378002e096a000b826f8002e0272000b80058013e0a16004f82038013e0cf6004f83118013e0c42004f82498013e0956004f82408013e00c2004f80238013e0042004f83cb8020a001706f10005c1bb4001704df0005c04e4001704b50005c11bc001705130005c19640017041b0005c1134001708d30005c1bbc001704130005c01440017017f0005c1204001702c10005c0b2c001704ab0005c124c001700210005c1544001700610005c1e44001707970005c2624001700830005c01fc0017004f0005c1e64001701990005c151c0017059b0005c1d3c0017000b03b84027e0dde009f82dd8027e1022009f83798027e0b92009f80018027e07f6009f81a68027e11a2032c8028c172c00a305cd0028c10e400a3044d0028c105400a3018b0028c0e2400a306590028c074c00a306ed0028c152c00a308d30028c1bbc00a300270028c28cc00a306950028c08d40ec900298377800a60b7600298408800a6001e00298000800a60de6002982e4800a6000600298376800a612ae002981a5800a6080e002981fd800a6016e00298028800a60cb20029802b800a602fe0029804f800a60956002980148034e01a60109820a80426000e010980c580426004e08308069c169c01a705a50069c120401a702af0069c23c401a7028903234027e0cb2009f84ab8027e11a6009f83798027e0de2009f83768027e0b4e009f82d28027e103a009f824c8027e0102009f823b8027e055e009f84788027e05120646802bc196400af08d3002bc1bcc00af06f1002bc1bb400af046f002bc207408b90051800080146001e005184ab80146000600518377801460b7600518379801460b92005184088014606960051820380146016e005181fd80146069e005182268014611a600518378801460dda0051851380146063200518020801460092005180288015e08de0057822e8015e08b20057822a8015e027a0057810e8015e03f6005780d08015e103e08408028c003c00a300010028c255c00a300490028c113400a308d30028c1bc400a306ed0028c174400a305cf0028c173400a305cb0028c05fc00a30051002bc062c00af0057004fc12ac013f0499004fc129c013f099b004fc125c013f013d004fc0874013f01fb004fc1bd4013f06c9004fc2054013f06cf004fc1b54013f06db004fc1b7c013f0881004fc027c01a7026f0069c08e401a709c904734027e0b96009f82e78027e0b9a009f84408027e03f6009f83768027e0de2009f809e8027e088e009f84698027e108e009f84828027e13de009f81078027e04f609c88043c152c010f044d0043c166c010f05330043c08a4010f08270043c08e4010f011b030a4015e02fe005780078015e0002005783798015e0b92005783788015e0dda0057809d8015e012a0057802b8021e09be008180d0820fa00af06f1002bc153c00af0957002bc1bcc00af0021002bc02f400af089b002bc015c010301fb0040c222401030961027d4015e0de20057805e8015e0042005783768015e008e0057809d8015e0de6005780728015e01e2005781378015e01d6005784228015e148608488028c255c00a306f30028c1bc400a306ed0028c120400a304750028c11dc00a304730028c04f400a301fb0028c153c00a300bd0028c008400a307bf0028c226c1319) (ReplayFast.packedGroup 3 0x3d8210800f61022003d82e8800f60b46003d82d6800f60632003d8500800f6132e003d84dd800f60bbe05d88005c00a40017041b0005c1bbc001705bb0005c20440017000f0005c0004001706f30005c1724001705d10005c168c0017000b001ec1084007b0a27001ec013c007b0051001ec11bc007b04df001ec05fc007b0109001ec10dc007b010b001ec00f401a304cb0068c16b401a303190068c280401a309970068c26ec01a305df02ec400f60ba2003d8289800f60dd6003d837b800f60de2003d8376800f609be003d809c800f608de003d8379800f60b96003d82e7800f60b9a003d850a800f60d8e003d8366800f60da6003d836c800f60a36003d8400800f61486003d805e800f6007a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9810027c1b84009f06dd0027c1b5c009f06d10027c10e4009f041b0027c1134009f05cd0027c172c009f07250027c264c009f04970027c1b3c009f02c10027c0aec009f06d50027c28f4009f04850027c1b6c009f018b0027c1b7c009f07170027c166c009f01930027c08a4009f024100d6400f60dde003d82dd800f60de6003d82e4800f6144e) (ReplayFast.packedGroup 0 0x9f))))
def a13 : List (Nat × Nat) := [(5,0xe203f418209303f01e40e2030), (20,0xe203f41820a004981e40e2030), (30,0x7101fa0c105682a412602c), (39,0xdb40c1056028412608003c81d80c205602800e005801e), (43,0x1c407f02b815009304801e40e2010), (64,0x1fc0f206102800dc03e019), (67,0x2dc13008003c81d80dc05802a80f806e03001780a8040019), (79,0x3880ff07e83c01820ae054024c120030), (105,0x7f02dc15209303f01e40c2059), (133,0xe203f81bc09303f00bc02200f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41d0042c113c010b03e10042c020c010b00bd0042c0304010b09850042c271c010b01e30042c1ac4010b023700644020e0de2008382a78020e084a008383768020e043a0083809e8020e08a6008380008020e0a96008382268020e11a6008383be8020e0106008581368021604c2008580fd8021603e209c68041c1bc40107054f0041c1bcc010709ed0041c1864010709ef000a400760dde001d82dd800760de6001d82e480076089a001d800080076088e001d8007800760016001d8229800760036001d8212800760012001d8513800760dda001d837880076027a001d8014800761022001d82e8800760b9a001d82d5800760b4e001d82d1800760eae001d82ec800760672001d81ed80076083e001d8441800760846001d800e8020e08320083805b8020e010a008380d08020e03f6008384208020e04de0614800ec1bbc003b05bb000ec1bcc003b05c9000ec1134003b0001000ec111c003b000f000ec002c003b0453000ec006c003b0425000ec0024003b0a27000ec1744003b05a3000ec1764003b03db000ec220c003b05e9000ec108c003b0811000ec169c003b05ab000ec1734003b0757000ec0ce4003b041f000ec221c003b0441000ec1bc4003b054f000ec1bb4003b021d000ec04f4003b0029000ec106c003b054b000ec234c003b080f000ec2394003b05cf000ec104c003b001d0041c07ec010708150041c1854010700ef0041c09bc010702190041c03d4010701250041c243c010702610041c0974010701210041c04b40107024b0041c10dc010705690041c1c24010709810041c1b84010706dd0041c1b5c010706d10041c1b2c010700270041c020c010f04830043c128c010f04950043c1c7c010f02cb0043c05fc010f08690043c18b4010f00730043c070c0ea9008380058020e03f6008383788020e0036008382a78020e084a008383768020e043a0083809e8020e00520083820d8020e001e008384698020e0de6008383778020e0b9a008382e58020e05820083815d8020e122e008383378020e081e0083844d8020e091a008385238020e0e2e00838238801ce031600868013c1094004f001303ba400760de2001d82a780076084a001d820d8007611a6001d826a800760932001d80bf800760582001d815d8007608ee001d833780076090e001d80c5800760026001d8298800760d82001d830b8007609a2001d821a8007606ca001d81b38007606a6093a8004c1bbc001305bb0004c2044001306f30004c1724001300030004c1734001305ab0004c169c0013032d0004c0d3400130009000ec1d5c003b063d019c4006e0dda001b83788006e0016001b809e8006e08a6001b80148006e0836001b83778006e0b76001b84088006e001e001b80008006e0de6001b82e48006e0a96001b80018006e11a6001b82e78006e0b9a001b80138006e081e001b800d80076086e001d800e801ce007a0073832c801ce00a2007380e9801ce00e60083820c8020e0732008382038020e0cf6008383108020e090e0083823b8020e00c2008380038020e0f9206ba8039c074c00e7041b0039c113400e705a70039c16a400e704990039c183c00e702c10039c135400e704770039c05fc00e7018b0039c001c1059001d8207800761022001d8000800760de6001d82e4800760b4e001d82d480076096e001d84988007603f6001d8010800760c1e001d80688130200370027000dc103c0037000f000dc00040037001b000ec00f4003b04b7000ec24c4003b0021048b4006e081e001b83768006e0016001b810e8006e0de2001b809e8006e0052001b820d8006e0dde001b82dd8006e1022001b80008006e0de6001b82e48006e0a96001b82268006e0006001b84698006e0826001b832c8006e00a2001b80e98006e095e001b826c8006e0106001b820c8006e0036001d800e801ce010a0073826a801ce080e0073833d801ce0c4200738243801ce08ee007382a8801ce0a6200738030801ce000e00738023801ce0f920073802f801ce11e60073841d801ce00e600cf81178033e0efe07e88042c2444010b06d50042c1b6c010b06df0042c1364010b04af0042c1bb4010b021d0042c1bc4010b013d0042c114c010b041b0042c234c010b05d10042c2394010b05cf0042c104c010b04390042c05fc010b01a10042c0204010b04770042c0b2c010b04870042c0244010b06450042c1c24010b024b0042c063c010b025f0042c09e403610083848b81262004f06ed0013c1bc4004f000b0013c04f4004f04530013c00a4004f041b0013c0004004f054b0013c033c004f04b70013c00f4004f06590013c074c004f00830013c1354004f00850013c1264004f02c10013c0aec004f04770013c009c01d704870075c062c01d700070075c14c400b1008580bf8021609b200858257802160dda0085837880216027a0085820d802160dde008582dd8021611a6008582d3802160b4a00858209802160832008580d08021601020085823b802160596008582438021601220085841980216086600858042803ae055a00eb820581a9a010706590041c1bbc010705bb0041c2044010706f30041c1724010700030041c1bc4010706ed0041c101c0107067b0041c188c010706210041c121c010704990041c11dc010700610041c011c010700070041c1f24010500cf83768033e001600cf810e8033e08a600cf80148033e083600cf83778033e0b7600cf84088033e000200cf83798033e0b9200cf80018033e0ba200cf80fd8033e00a200cf85138033e007a00cf82628033e132600cf837a8033e0d9e00cf836a8033e0db600cf836f8033e01a200cf8067803ae098200eb824b803ae080e06228068c1bb401a3021d0068c1bc401a3013d0068c114c01a3041b0068c152c01a308d30068c05fc01a300950068c125c01a302c10068c11d401a3018b0068c013c01a308410068c09e40c19004f82e88013e11ca004f82e78013e032e004f80cd8013e0e12004e8028c234c00a306f30028c1bc400a306ed0028c20740cb1) (ReplayFast.packedGroup 4 0x1cc1bbc007305bb001cc113400730001001cc111c0073000f001cc002c00730453001cc006c00730425001cc002400730421001cc0b5400730811001cc1a240073043d001cc021c007306f3001cc1724007305d7001cc198c00730883001cc113c00730083001cc1074007302df001cc102c0073053f001cc1514007306f1001cc153c007306ed001cc08740073013d001cc00a40073041b001cc152c007308d3001cc271c007309ef001cc07ec00730015001cc0984007307fb001cc098c0073027d001cc00e40193020901154021e0dde008782dd8021e0de6008782e48021e089a008780008021e088e008780078021e0016008782298021e0036008782128021e0012008785138021e0de2008782a78021e0dda0087810e8021e0a96008784698021e0ba2008782d18021e08460087805e8021e0182008784418021e07b6008782ec8021e087a008784e38021e039a0087829f8021e03c6008783588021e04860087811b8021e0fe6008781058021e0192008782688021e02fe008784c28021e071a04d48042c1134010b00010042c111c010b000f0042c002c010b04530042c006c010b04250042c0024010b04210042c1bc4010b054f0042c1bb4010b021d0042c00a4010b06ef0042c16ec010b08110042c1bcc010b05c90042c152c010b08d30042c101c010b03490042c0074010b05d70042c10f4010b06890042c198c010b09bb0042c220c010b))
def a14 : List (Nat × Nat) := [(4,0xe203f81fa0f8078030415c0ac054024c120030), (13,0x1c407e830412607903880c0058011), (14,0x3880fd073038018209303c81c4060011), (19,0x25811c01e00c005a02a0100074034011), (28,0x7102580fd073830412607903881a8060011), (39,0x1820ac050824c10007f03c81d80c205f02800e005801e), (40,0x71015009303f81e40e202f), (57,0x2dc13008003c81d80dc06102a80f806e03001780a8040019), (65,0x1c407e824c0fe07a03c81c40cc03001680a8048011), (66,0x1c408083f418209303c81c4060011), (67,0x1c407e830412607903880c0056011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25837a800960dce002580078009608be0025800080096099a00258376800960a9600258379800960dde002582d0800960b46002581a380096141a00258176800960baa00258220800960f8a002580128015e0046005780338015e01ea0057802b8017600ba008382188020e02fe008380b98020e043e008380fc8020e09ce008382728020e072600fe8033c1bc400cf054f0033c172c00cf05cf0033c173400cf08810033c1bb400cf01390033c152c00cf044d0033c234c00cf06ef0033c211c00cf09050033c1f1c13dd005782e88015e0006005782758015e0dea005783738015e088e005784698015e04320057807a8015e041a005780fc80172004705a70011c16a40047040f0011c008c00af0021002bc139400af0611024d400a6001200298005800a60de200298376800a6000200298001800a6099a0029809c800a6001e0029822f800a60de600298377800a60b4e002982d4800a60052005781a38015e12160057801c8015e0cb2005780518015e00ae006780748019e1036006782078019e0042006782728019e0c22049a802bc196400af01d3002bc1bb400af054b002bc000c00af08d3002bc1bbc00af00f3002bc08e400af076d002bc287400af040b002bc001c00af0433002bc28ec08f100398379800e60b9200398377800e60ba2003982d1800e60b7a00398513800e6134a05d88014c00240053000b0014c172c005305cf0014c173400530a150014c1b1c005306cd0014c000c005307210014c1b6c005306df0014c2204005305d10014c13ac005306f50014c1b9c005306f10014c1bb4005300010014c1334005301390014c003c0053045f0014c1bcc005305c90014c152c0053044d0014c234c005306ef0014c16ac005305a70014c1694005305a90014c13bc0053021d0014c07ec005300510014c16f400530a270014c16b4005305b90014c11240053001b0014c1ac40053022b0014c1d8c005302290014c070c005307c50014c1384005307110014c2724005307730014c09bc005302850014c0394005304790014c103c005300210014c062c0053049b0014c139c0053034503074006e0006001b82778006e0de2001b83768006e099a001b809c8006e11a6001b813e8006e0472001b812e8006e01ca001b821b8006e081e001b80108006e122e049a8005c172c001705cf0005c173400170a150005c1b1c001706cd0005c000c001707210005c1b6c001706df0005c2204001706f10005c1bb4001700010005c1334001701390005c1744001704eb0005c1bd4001706f30005c17240017054b0005c1134001708d30005c1bbc001705ab0005c1694001704230005c04ac001700bd0005c031400170a0d0005c12e4001704ef0005c0874001701fb0005c0144001702610005c16f400170a270005c16b40017027d0005c1f14001705b90005c11240455000980078002600020009837880026001600098229800260012001b822e8006e00ae001b800e8006e017a001b80078006e0012001b80008006e0016001b82298006e00ae001b800e8006e084a001b822e8006e03f6001b83768006e043a001b83788006e027a001b82238006e0de6001b82e48006e11a6001b800d800a6088200298124800a61392002980ed800a60cc60029813d800a60e8600298107800a6110600298136800a6086200298217800a603b600298378800a60a9e00298379800a60dde002982d2800a613da0029820e800a60ff600298318800a6081a002980ab800a607ca002981f1800a606ce0462800dc1bbc003705bb000dc1bcc003705c9000dc00040037000f000dc002c00370453000dc002400370057000dc289c003705cb000dc173c003705cd000dc28b4003706c9000dc1b3c003706d5000dc1b6c003706df000dc2204003706f1000dc1174003708d3000dc07ec0037001d000dc20540037070d000dc17440037046b000dc1bd40037001b038040076007a045a800dc17440037000f000dc00240037046b000dc1bd4003705cb000dc173c003705cd000dc28b4003706c9000dc1b3c003706d5000dc1b6c003706df000dc2204003706ef000dc16ec003706f3000dc172400370001000dc002c00370453000dc015c00370a27000dc1f140037087f000dc1174003701fb000dc1bb40037021d000dc1bc40037013d000dc00a400370811000dc1134003708d3000dc16ac003705a7000dc175c00370a01000dc1d5c0037045b000dc0ce400370815000dc107c003709ef000dc18540037026f000dc086400370239000dc02ec003708e7000dc1164003702c70033400260dda0009800580026043a0009837880026027a00098229800260dde000982dd8002610220009800780026088e00098000800260de6000982e48002608a2000982a580026089a000980018002611a6000982e8800260b9a000982d5800260b4e000982d180026003600098212800260a9e0009800480076144e001d804280076010e001d801c800760eae001d82ec80076003a0083819c8020e0882008381ed8020e110e0083833d8020e0c460083820f8020e0c3a008381f88020e0892008381c68020e0cba00838041803260ff600c980f38032609a200c9824f803260fb2048a8041c1134010700f50041c08dc010706b10041c08ac010701c304f5400e6010e0039800d800e6084a00398376800e600160039810e800e60de20039809e800e608a600398000800e60de6003982e4800e611a6003982eb800e6087a00398331800e6110600398227800e601060039829f800e6007200c981368032604c200c980fd8032603e209c6801cc1bcc007305c9001cc00040073001b001cc1094007305d7001cc198c00730883001cc1bbc007305a5001cc002c0073043d001cc021c0073044f001cc020c0073041d001cc18c4007303e5001cc1bc40073054f001cc1bb40073021d001cc04f400730453001cc003c00730447001cc234c007300390064c07c4019309c90064c076c0193026f0064c09ec019307fb0064c083c019309850064c00bc0f15) (ReplayFast.packedGroup 3 0x30004c234c001306f10004c1bbc00130a150004c1b1c001306cd0004c1744001308e50004c173c001305cd0004c172c0013000f0004c0024001707210005c13ac001704cd0005c117c001706db0005c1bd4001701390005c1b7c001708810005c002c004b00290012c12e4004b0025002bc13bc00af021d002bc07ec00af0051002bc006c00af0815002bc16f400af0a27002bc048c00af026f002bc098400af025d002bc272400af024b002bc1f1400af08e7002bc1c2400af022b002bc159400af059b038b400960012002580018009600520025825c800960016002582e5800960b9e002582e680096142a00258363800960d9a00258390800960db60025836f800961102002582e88009609d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb82de8002e144e000b82d68002e132a000b82dc8002e132e000b82248002e0676000b81998002e068a000b841a8002e0fbe000b81708002e0936000b81458002e0816000b813f8002e087e000b82448002e08f2000b81158002e0112000b80238002e0a62000b81178017a001300010004c1bcc001305c90004c1bb40013054b0004c11340013) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb82268002e0006000b84698002e0de2000b83778002e0b56000b82d28002e099a000b82778002e0056000b80828002e01fa000b810e8002e00a2000b822f8002e0972) (ReplayFast.packedGroup 0 0xb80048002e0852000b82238002e0002000b83798002e0b92000b83768002e0a96))))))
def a15 : List (Nat × Nat) := [(4,0x3880fd04981e40e2030), (5,0x7101fc0fd060024c0f2071), (13,0x7102f20fe06002b812607603700c0054011), (14,0xe203f41820a90498240058010), (17,0x7f830017c09302000bc02200f), (28,0x3880ff07e83a8152093)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21d0015c25f4005708110015c11440057054b0015c234c005705d10015c16ac005705a70015c1694005708a90015c106c005700250015c0ce40057041f0015c2014005702d50015c0b64005702db0015c1104005703db0015c221c0057090d0015c18c4005703f10015c1124005704350015c00ac0067082b0019c10cc0067018b0019c28ec08f9002b8376800ae0016002b8004800ae0a22002b810e800ae0de2002b8000800ae09ae002b809c800ae0a96002b8226800ae11a6002b850a800ae0d8e002b8366800ae0da6002b836c800ae0a36002b82e7800ae0b9a002b82e5800ae086e002b80cb800ae0342002b80cd800ae0e0e002b8252800ae007e002b838a800ae0582002b8207800ae0e0a002b823e800ae01d2002b80c3800ae047202288012c0004004b00090012c135c004b06f10012c130c004b00bd0012c153c004b06ed0012c002c004b05110012c0874004b01390012c25f4004b06ef0012c16ec004b06f30012c1724004b054b0012c1134004b08d30012c203c004b05cb0012c173c004b05cd0012c2854004b06c70012c1b34004b06d30012c1b64004b051b0012c2004004b03370012c1d5c004b05df0012c175c004b043d0012c198c004b0a250012c220c004b08810012c113c004b00150012c0094005702610015c097c005701ff0015c065c005701a10015c066c005708790015c1c1c005704a50015c16640057053f0015c1c54005702bb0015c0334005707350015c1c14005705350247400960842002582268009604da0025813e800960c320025820e800960a8a0025816f800960452002583b18009603160025827880096050a047c8005c0024001700010005c1bcc001705c90005c1144001706ed0005c152c001700030005c234c001706ef0005c1684001705a30005c114c001703470005c0f6400170a0d0005c108c0017000b0012c16ec004b03fb0012c003c004b08a90012c1e54004b04290012c2344004b041b0012c0bb4004b05d50012c2244004b08870012c19e4004b03f50012c1874004b03f10012c10dc004b039d0012c112c004b04490012c10d4004b00250015c0cb4005705050015c20ac005704330015c062c005701890015c11f4005704f10015c0a141475002580058009607f600258228800960de6002582e48009607b20025837780096068e00258506800960846002582d1800960002002582d0800960006002580078009611a20025817680096110e002581f880096086a0025830e80096089200258229800961122002581fa800960896002582dd800961152002582ea800960cf2002581ce80096086e0025822080096083600258214800960f2a00258004800960dda0025850a800960d8e00258366800960da6002582e7800960b9a00258193800960cb20025847f80096004a002b821f800ae0392002b80ea800ae039e002b81e9800ae13de002b836f800ae0df6002b81ba800ae06fe002b83ae800ae057609348012c1964004b06ef0012c1bcc004b03470012c1bb4004b054b0012c1134004b08d30012c1bc4004b022b0012c08d4004b02410012c08dc004b02390012c0094005704b70015c268c005701390464400960dda0025833e800960cb200258469800960de2002582a7800960a6e0025800e80096019a0025826a80096006601b08005c2834001704230005c1bcc001703d90005c1bbc001703470005c114c001700090005c0004001705c90005c1144001700030005c16840017059f0005c1674001706010005c273c001703f70005c28c4001703bf0005c175400170a010005c0ebc001706690005c235c001703f10005c19e40017088d0005c112c001704b90005c11240017000b0012c0094005708ab0015c0e3c005702e5044c400960012002582d0800960b3a00258001800960b3e002583008009607ee002585068009608460025800080096139e002581df80096075e00258228800960de6002582e48009607b2002581f8800960baa0025837780096068e0025833c8009608a60025851880096089600258334800960892002580058009608520025821b80096086a00258500800960972002582e5800960b9e002582e680096142a00258363800960d9a00258390800960db60025836f8009611020025837680096066e002584468009611ae00258220800960ba200258275800960dea002582668009611a60025827380096004a002b821f800ae117a002b8509800ae07a6002b832c800ae08be002b8218800ae05be002b8011800ae0816002b8014800ae0c52002b80db800ea005300030014c117c0053041b0014c024c00530957024d4009600060025827380096099a00258376800960a96002582268009611a60025811580096046a0025812080096003a0025819480096114a0025822f800960862002580d8800960836002580498009612ae049a800ec21ac0cb1000b821b8002e086a000b82d08002e0b3a000b80018002e0b3e000b83008002e0dda000b82a58002e089a000b84698002e07a2000b81e68002e087e000b82188002e06c2000b81cd8002e0456000b82708002e09ce000b81208002e031201b48004c0004001306f30004c1724001300030004c1bbc001304470004c0024001704290005c002c003b0347000ec003c003b04cd000ec0414003b0103000ec03f4003b045f000ec1964003b04b9000ec16f4003b0a27000ec0474132d000f82dd8003e07f6034c8005c0024001704290005c0004001706f30005c1724001700030005c1bbc0017000b0007c2044001f05bb0007c0d3c001f05f70007c003c003b04df000ec1354003b001d0012c1174004b01150012c043c004b06590012c00f4096d001d8376800760de2001d809e800760836001d816680076058a001d816780076090e001d824c8007608ee001d803080076034208208007c002c001f08110007c1bbc001f05bb0007c0024001f04290007c1bcc001f05c90007c000c001f05f70007c0d3c001f01050007c040c001f00fd0007c1964001f001d0007c00f40009) (ReplayFast.packedGroup 3 0x3b80958097a006706590019c135c006706ef0019c16ec006706ed0019c169c006705a50019c0064006704690019c255c006704a50019c024c006708cd0019c011c0067047d0019c0abc006708f10019c0a240c8d002b8214800ae0012002b8282800ae0016002b8288800ae0dde002b82dd800ae0002002b8226800ae0de6002b8376800ae064a002b818c800ae08d2002b8261800ae0056003381a4800ce12ae00338020800ce094a0033823e800ce113e00338040800ce082e003380bb8262a005700010015c0024005704d70015c1bc4005703190015c130c005700bd0015c0c94005704690015c1bbc005705bb0015c1bcc005705c90015c289c005704290015c1bb40057000b0015c14440057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5180c580146000e0051801f80146094a0051815d80146091e005182988014600b20051805c80146045e0051805a801460a8a0228801fc1bb4007f00470466400ee0836003b8378800ee0dda003b809c800ee0a22003b8469800ee0de6003b8160800ee0596003b8252800ee091e003b8010800ee0342003b8419800ee01e2003b8134800ee1192) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b810e800ae0002002b826b800ae0a96002b8226800ae11a6002b8214800ae00560033832c800ce014600338019801460836005181558014608d20051801d8014608fa) (ReplayFast.packedGroup 0 0xae0012002b8282800ae0dda002b8005800ae0a22))))))
def a16 : List (Nat × Nat) := [(4,0x1c407e824c0f2071), (5,0x1c407f83f4126079), (7,0x7f83f41820be05e02dc160040), (14,0x9402a012606801c00dc05e02d), (18,0x1c407e83dc1e00c105602a414209303c8184060011), (20,0x7101800ae04982400c2021), (21,0xe203f41e00e006082c4126079), (29,0x3880fe078030414209904981d80e006101800bc052011), (31,0x3880ae03b00c005e029010007c032011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b820f800ee014e003b80ea800ee039e003b819c800ee13de003b8267800ee0eae003b8099800ee0ba6003b8336800ee0c62003b8224800ee116a003b8114800ee0702003b80c581352005706f30015c1724005706ef0015c16ec005708110015c00940057087d0015c11340057000b0015c0c9c005708b70015c220c0057044f0015c1964005700030015c1eec0057041b0015c10a4005706f10015c1014005706ab0015c0c84005700010015c1bb40057054b0015c234c005700a30015c00ac0077003b001ec1054007b0007001ec00f400af021d002bc1e3c00af003f002bc014400af04c1002bc125c00af018b002bc0aec00af0485002bc14c400af0059002bc02e400af022f002bc02d400af05450114401460dda0051832c8014601460051837880146027200518469801460de6005182a780146017a0051829b801461032005181358014601b20051840b8014600f2005182ff8014613de0014801ec1964007b06f3001ec1bc4007b06ed001ec132c007b054f001ec290c007b0819001ec03640bfd003b8379800ee0de2003b8012800ee080a003b8355800ee0dde003b82dd800ee1022003b843e800ee0642003b8001800ee0b92003b83dd800ee0016003b8000800ee0076003d8240800f60582003d8165822220077002b001dc1bc4007706ed001dc04e4007706f3001dc1724007706ef001dc16ec00770811001dc00940077087d001dc11340077000b001dc0c9c007708b7001dc220c0077044f001dc000c007707bb001dc106c00770405001dc1aac00770321001dc0004007708d3001dc08740077003b001ec1304007b0475001ec0b04007b02cb001ec125c007b0931001ec1214007b01a1001ec0184007b007f001ec09a40c11003b8376800ee043a003b8379800ee0b92003b8377800ee0b76003b8408800ee004a003b843e800ee089a003b8005800ee064e003b845b800ee1106003b8227800ee0cb2003b8001800ee0f76003b820d800ee0852003b8000800ee11a6003b8019800ee0076003d8165800f605760472801dc1bc4007700bd001dc153c007706ed001dc152c00770659001dc028c007708d3001dc11340077021d001dc1e3c00770139001dc00ec007b02c1001ec28f4007b0471001ec1b24007b0013001ec1b3c007b05ff001ec1e7c007b06d5001ec09b4007b01c9001ec1b6c007b0261001ec1b7c007b01ff04f7400ee0de2003b805e800ee0a9e003b8376800ee0a96003b832c800ee0146003b8469800ee089a003b810e800ee0f1e003b809c800ee1336003b8241800ee0d92003b8009800ee0d9e003b82ff800ee0f3e003b836a800ee04da003b80e4800ee0db6003b8130800ee0dbe003b80ff827ba006706f10019c02f40067054f0019c1bb4006700a30019c04e4006700210019c2334006700e90019c1e34006700770019c09bc0c11002b8378800ae0dda002b809c800ae0de6002b82e4800ae0dde002b82dd800ae1022002b8012800ae10fa002b8226800ae0016002b8193800ae116e002b8441800ae089e002b8001800ae0f76002b820d800ae0852002b8202800ae0d56002b8190800ae0002002b833d800ae0c42002b8311800ae1112002b810e800ae005600338239800ce08ea00338238800ce017a08c28015c1964005706f10015c1bb4005700070015c00fc005704970015c120c0057054f0015c02f4005705370015c004c005708190015c0364019900258377800960b76002584088009600160025800480096000200258379800960b9200258001800960dda0025826b800960a220025810e80096004a002b8203800ae0cf6002b82fb800ae0c42002b8311800ae1152002b83ca800ae091e002b8214800ae08fa002b8252800ae0836002b8234800ae0fb2002b801f800ae0986002b801e81962004b06f10012c1bb4004b00010012c0024004b04d70012c04e4004b000b0012c1444004b06ef0012c16ec004b08110012c1bcc004b05c90012c000c004b05050012c00ac004b034f0012c009400670033001dc11a4007702cf001dc014408f900338080800ce01f60033832c800ce007a04c28012c1bcc004b05c90012c000c004b08110012c1bbc004b05bb0012c00ac004b034f0012c0024004b05050012c1bb4004b000b0012c1444004b021d0012c0004004b04d70012c00940067047d0019c0b3c006702c10019c0b2c006704690019c12940067003b0019c227c006706590019c00f4098500258379800960b920025800180096102200258377800960b760025801580096069e0025820d80096069a00258004800960a0a00258378800960dda002580008009609ae0025809c800960016002582888009611a6002582e8800960b56002582d3800960b4a002580c58009600a200258234800960066002585138009600ae0025815d80096124a00258247800960aa200258298800960d820025827b8009600ba0025826180096004a006783378019e017a006780098019e0672006784028019e110e006781b18019e00be0067821a8019e07d6006780358019e0c620067806a8019e083a00cc802fc0d9400bf0367002fc0d4c1275005d8212800f200af06f3002bc172400af0003002bc204400af06ef002bc16ec00af002b002bc0d3c00af0009002bc141400af018b002bc002c00af0511002bc1bc400af06ed002bc000400af04d7002bc04e400af0051002bc11a400af0033002bc108400af0415002bc106c00af021d002bc152c00af044d002bc16ac00af05a7002bc129400af0021002bc068400af0047002bc1edc00af07f7002bc102c00af041f002bc02bc06710051820a80146083600518378801460dda0051816680146058a0051824780146094a0051803080146034208208019c1bb4006700010019c0024006704d70019c1964006700a30019c10540067041b0019c002c006705110019c08740067054b0019c1134006708d30019c00fc006700070019c1294006702bb0019c123c006705310019c0164006700b90019c08bc006700b50019c15140451) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x783dd8001e0836000782148001e0642000782028001e0002000783768001e0a96000784698001e0de2000782098001e0056000782578001e09b20007826f8001e096e0007809e8001e043a000782a78001e0a6e00078003800ee08ee003b8310800ee0582003b8165800ee09aa003b824c800ee090e003b80d0800ee00c2003b8461800ee0c12003b83c1800ee0182003b805f800ee04ce003b8135800ee0236003b8026800ee0fca003b83d0802ca000f06ed0003c0004000f000b0003c00ac000f04df0003c0874000f06f10003c04f4000f06f30003c1724000f06ef0003c16ec000f08110003c0094000f087d0003c1134000f03270003c22dc000f08830003c0f6c000f044f0003c1964000f00030003c1eec000f041b0003c1014000f00090003c152c000f08d30003c001c0077003b001ec02e4007b026b001ec08d4007b0937001ec1afc007b025f001ec0984007b0433001ec062c007b018d001ec134c007b0437001ec1114007b04d5001ec133c007b0379001ec0e94007b09d1001ec0f9c07a5003b8000800ee1222003b836a800ee0db6003b836f800ee0dde003b82dd800ee1022003b8012800ee10fa003b8193800ee0cb2003b8190800ee096e003b829b800ee0dda003b8005800ee09be003b810e800ee0de2003b809e800ee0de6003b82e4800ee089a003b845b800ee1106003b8214800ee080a003b82a5800ee11a6003b82e6800ee0b56003b82d3800ee0b4a003b83e9800ee0cfa) (ReplayFast.packedGroup 1 0x1e0de6000782e48001e0dde000782dd8001e1022000780128001e10fa000782268001e0016000781938001e116e000784418001e089e0007832c8001e0006))))
def a17 : List (Nat × Nat) := [(3,0x3880fd060824c0f2011), (18,0x3880fd0780304126079), (25,0x1c405702000fe07a03b00c005e02d014808003e011), (40,0x3880fe07e82b015009303f81e80c803001780b4022008), (46,0x3880fd06082b4152093), (47,0x1c407603901b80cd065024c11804c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x489002cc061c00b30533002cc0224104d005780018015e0936005781488245a0077000b001dc000400770003001dc001c007704cd001dc13bc007706ed001dc087400770a15001dc1b1c007706cd001dc1c84007706db001dc1b7c00770025001dc00f400770599001dc1bc400770139001dc234c0077025f001dc16840077059d001dc00240077059f001dc1804007706f3001dc17240077054b001dc1134007706ef001dc169c007705a5001dc11e4007705bf001dc24cc00770659001dc028c007701cf001dc14ec007707a7001dc102c00770681001dc0abc007704e7001dc0afc007701a1024d40096142a00258363800960d9a0025800180096000e00258390800960db60025836f800960dda002580058009609de0025810e800960de20025800080096099a0025809c800960b42002582ce800960012002582cf800960c0200258379800960b92002582a580096089a0025846980096101e00258377800960b4e002582d28009604de002581388009604fa00258012800ee082a003b82df800ee1266003b834c800ee0cb2003b8219800ee0146003b83d8800ee0452003b8090800ee0392003b80ea800ee039e003b82a0800ee09c2003b84f7800ee0512003b80ff800ee018a003b8157800ee0f26003b8070800ee057e003b803a8126a004b027d0012c09c4004b06ed0012c000c004b000b0012c001c004b04ef0012c0874004b06f10012c0004004b04cd0012c04e4004b05a10012c1674004b00090012c167c004b06010012c12c4004b04510012c152c004b08d30012c203c004b05d10012c173c004b05cd0012c168c004b04790012c00ec004b00a30012c0484004b00470012c012c004b09810012c1b84004b06dd0012c1c8c004b06cf0012c1b24004b071d0012c285c004b06c50012c009400af04b9002bc0ee400af0323002bc280c00af0053002bc139c00af084b002bc1dac00ad005382288014e0646005385018014e0006005383798014e0806005381c28233a00770007001dc000c00770479001dc00ec00a7027d0029c09cc00a702710029c1bb400a7000b0029c13bc00a7021d0029c1bc400a700010029c133400a701390029c168400a7059d0029c002400a7059f0029c180400a706f30029c172400a7054b0029c113400a708d30029c203c00a706ef0029c173400a705ab0029c169c00a705a90029c168c00a706590029c16f400a703290029c289c00a70a070029c12e400a7054f0029c02f400a7069d0029c014c00b3049b002cc0d1400b30341002cc0bb400b305d7002cc224400b30887002cc1d5c00b30339002cc107c00b30121002cc012c00b30981002cc1b8400b306dd002cc1c8c00b306cf002cc1b2400b30a17002cc015c00b304e7002cc100c00b3038501e64015e089a005782e78015e0b9a0057821c8015e0316005784258015e0f62005781be8015e087e03ce8029c001c00a700030029c11e400a706ed0029c002c00a704ef0029c087400a705a10029c167400a700090029c167c00a706010029c114400a708d30029c1bc400a700610029c122400a709470029c139c009b008f040f400ee0b42003b82ce800ee0006003b8004800ee0b3e003b8003800ee0c02003b8005800ee09de003b8379800ee0b92003b8226800ee0de2003b8377800ee0dda003b82e8800ee0b9a003b82d5800ee0b4e003b82d4800ee0b46003b819f800ee067a003b81ed800ee0076004d832c801360b7a004d819480136144e004d8402801360bb2004d819c801360c4e004d81d5801360bc2004d8086801360862004d81c280136112a004d81538013609ce004d82fd801360102049a801dc09c400770267001dc2854007706c7001dc1b3400770003001dc001c00770721001dc1b6c007706df001dc1bb40077000b001dc13bc0077021d001dc1bc400770001001dc133400770139001dc16840077059d001dc00240077059f001dc1804007704b1001dc1bcc007705c9001dc152c0077080f001dc1744007708e5001dc173c007705cd001dc172c007705a3001dc028c00770121001dc012c00770981001dc1b84007706dd001dc1c8c007706cf001dc1b240077071d001dc1b1400770025001dc12e4007703b9001dc1e6c00770323001dc0bd4007704e3001dc0bdc0077040d001dc0a2c0077041d001dc122400770551001dc14c400770733001dc00ac0077059b001dc01b400770717001dc018c0e11002b82e8800ae11ca002b82e7800ae0b9a002b82e5800ae032a002b80c8800ae0e1207168012c1bb4004b00a30012c1084004b02730012c09bc004b026d0012c09ac004b06f10012c04e4004b054f0012c02f4004b05370012c03dc004b07d30012c2324004b096d04d94001e0016000780008001e0de6000782e48001e0dda000782a58001e089a000780018001e11a6000784078001e0de2000783778001e1022000782dd8001e004a0007843e8001e080a000783dd8001e0642000781938001e0d56000782148001e08360007832c8001e116e000784418001e089e000781ed8001e000e002b822e800ae145a002b8237800ae08b6002b809c800ae0146002b8364800ae043a002b82a7800ae017a002b847d800ae0f1e002b8367800ae0daa002b836d800ae0dbe002b8015800ee08aa003b801e800ee04d6003b8138800ee0076004d840c8013600a60120801ec1bc4007b06ed001ec04e4007b08d3001ec0984007b0079001ec07fc13dd003b822a800ee0b96003b82e7800ee0b9a003b8516800ee0d92003b8367800ee0daa003b836d800ee0dbe003b8440800ee08b6003b829b800ee0de2003b805e800ee0a9e003b82e8800ee08d6003b837a800ee0dda003b809c800ee0a96003b8226800ee11a6003b8377800ee04ca003b8136800ee04de003b813e800ee0eca003b8065800ee087e08fc8015c1bbc005705bb0015c2044005700030015c234c005706f30015c1bc4005706210015c0b04005702cb0015c119c005704590015c115c005701a10015c0184005706090015c09cc0d39) (ReplayFast.packedGroup 3 0x1782738005e0e2e001782018005e0cea001780298005e0bfa001782cd8005e09120017825c8005e09c60017829a8005e002e003b80ca800ee1026003b8118800ee0452003b8219800ee030e003b834c811e2004b0a150012c1b1c004b06cd0012c000c004b00070012c1c84004b06db0012c1b7c004b06ed0012c002c004b04ef0012c0874004b06f10012c0004004b04cd0012c04e4004b06f30012c1724004b054b0012c1134004b08d30012c1744004b08e50012c173c004b05cd0012c172c004b0025001dc1afc0077025f001dc00f4007704e5001dc10dc00770599001dc00ec00b30415002cc015c00b30047002cc20f400b301a1002cc069400b304e7002cc1c2400b30675002cc1c5c00b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1780038005e09de001783788005e004a001781258005e0e12001783798005e024e001782278005e142a001783638005e0d9a001783908005e0db60017836f8005e0dda0017810e8005e0b42001782ce8005e0012001782cf8005e0c02001782e48005e08a2001782a58005e089a001784698005e0dde001782e68005e0b96001780d08005e034e) (ReplayFast.packedGroup 0 0x5e0ba2001784728005e0b9e001780018005e0016))))
def a18 : List (Nat × Nat) := [(3,0x1c407e8304126079), (11,0x7101fa09304881e40be01f), (18,0x3880fd04982440f4079), (21,0xd5e09302e815809a01d), (30,0xd5e1c40bf03f812607f03d01d80c802f), (38,0x17f04c02000f207603080dc03e019), (43,0x7101bc0cf060024c12201e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5582288015611a60055832c80156144e005580188015600760055825c80156017a005584518015601d2005584a38015601e2005581378015609ce0055812f80156005200558096801fa008f00030023c001c008f00170023c117c008f00010023c1334008f049b0023c0084008f06ef0023c16fc008f0a150023c1b1c008f06cd0023c1c84008f06db0023c1b7c008f06ed0023c002c008f04ef0023c0874008f06f10023c04e4008f05a10023c1674008f00090023c167c008f06010023c1bcc008f05c90023c1144008f054b0023c1134008f08d30023c046c008f00a30023c1964008f0a270023c00c4008f003b0023c12e4008f054f0023c02f4008f08a30023c251c008f04e70023c0104008f06450023c00a4008f08a10023c01f4008f085b0023c08cc008f00d70023c1034008f02290023c15140199003b832c800ee063a0a068012c1bbc004b00070012c000c004b04790012c16fc004b00170012c117c004b05cb0012c173c004b05cd0012c2854004b06c70012c1b34004b07210012c1b6c004b06df0012c2204004b06ed0012c002c004b04ef0012c0874004b06f10012c0004004b04cd0012c04e4004b05d10012c13ac004b06f50012c1684004b059d0012c0024004b059f0012c1804004b06f30012c1724004b054b0012c1134004b08d30012c168c004b03450012c255c004b041b0012c186c004b02c30012c0adc004b05510012c139c004b09250012c1914004b08230012c1da4004b07170012c00940077025f001dc09740077012b001dc04b400770249001dc080c007707eb001dc10ec00770599001dc08a40077082b001dc1a3c00770231001dc08dc0077015d001dc138c00770031001dc009c007704b9001dc1ebc00770659001dc028c0f1d00318001800c6085200318080800c601f600318503812e2004b00030012c001c004b04e70012c005c004b045f0012c172c004b05cf0012c1734004b0a150012c1b1c004b06cd0012c1c84004b06db0012c1b7c004b08810012c1bb4004b000b0012c13bc004b021d0012c1744004b04eb0012c1bd4004b00010012c1334004b00090012c152c004b044d0012c234c004b02670012c09bc004b02790012c09f4004b01af0012c08a4004b07b10012c05ec004b05470012c1664004b00310012c009400770203001dc07fc0fd500318377800c60dda003182e6800c60b56003182d3800c6083e0031808d800c6015600318051800c601520031819c800c60e7200318301800c60eae003182f1800c603b205588012c1bc4004b05510012c1bb4004b01390012c1bcc004b00250018c00c40077002f001dc039c00770129030f400960de2002582a8800960dda0025809c800960de6002580708009601c60025809480096006e0070800bc1bb4002f0003000bc002c002f0007000bc13bc002f021d000bc1bc4002f0001000bc1334002f0139000bc1684002f059d000bc0024002f059f000bc1804002f06f3000bc1724002f044d000bc234c002f06ef000bc1744002f08e5000bc173c002f05a7000bc16a4002f0025000bc04ac002f024b000bc1c24002f092d000bc1b84002f06dd000bc1c8c002f06cf000bc1b24002f0017001dc126c00770a17001dc0d1400770437001dc00ec008f04790023c24cc008f02bf0023c1d7c008f06590023c0ad4008f04e50023c028c008f040f0023c0814008f00e10023c09bc04b9003b8003800ee0006003b82e8800ee11ca003b82e7800ee0016003b8277800ee0de2003b8012800ee0496003b8384800ee125a003b8370800ee0dba003b8391800ee0d9e003b8364800ee002e003b850b800ee086e003b824d800ee0492003b850a800ee0d8e003b8366800ee0e42003b836d800ee0dbe003b8376800ee043a003b8000800ee099a003b82a5800ee089a003b8469800ee0b9a003b82e5800ee00b2003b801d8011e0452004782cc8011e0b36004784f78011e0e2e004780258014a00770a15001dc1b1c007706cd001dc000c00770721001dc1b6c007706df001dc1bc4007706ed001dc04e4007704ef001dc234c007706f3001dc1bbc007705cd001dc172c0077022f001dc09f400770241001dc097400770205001dc13940077064d001dc192c007704e7001dc106c007702b9001dc06cc00770489001dc064c00770531001dc193c0e2d001782e88005e11ca001782e78005e0006001780058005e000e001782778005e0de2001780128005e0496001783848005e0492001783798005e024e001780968005e0b96001782e68005e142a001783638005e0d9a001783908005e0db60017836f8005e1102001783768005e043a001780008005e099a0017809c8005e09d60017837a8005e0a96001782268005e11a6001784078005e08320017800b800ee0076004780238015600a6005583f5801560b320055802a8018604ba0061802c801860452006181198018604760061803d8018601be0120802cc173400b305cb002cc061c00b30183038b401560b320055820c80156043a005582a580156089a005581348015604fa0055835d8015604520055847a8015600aa005982bf81cca00a706f10029c1bb400a701390029c080c00a707cf0029c09c404b9003b800b800ee0006003b8005800ee000e003b8277800ee0de2003b8012800ee0492003b8379800ee025a003b82e5800ee0b9e003b82e6800ee142a003b8363800ee0d9a003b8390800ee0db6003b836f800ee1102003b8376800ee043a003b8000800ee099a003b809c800ee0ba2003b8275800ee0dea003b82d0800ee0b3a003b8004800ee0b3e003b8300800ee0b92003b82a5800ee089a003b8469800ee0dde003b823c800ee0b7e003b8499800ee0d32003b832c800ee0866003b8051800ee0076005381148014e0f62005382cc8014e039209ee801dc196400770419001dc1134007705a7001dc169400770233001dc09f400770235001dc097400770203001dc1fac007701cf001dc14ec0077078f001dc02c4007700db001dc102c0077007f001dc106c055d) (ReplayFast.packedGroup 4 0x11e0de2004783768011e0002004780018011e000e004782668011e02720047800b8011e08be004780808011e147e004782a58011e0016004782778011e043a004784698011e0842004782268011e0f1e004782d18011e0962004783678011e0d920047838e8011e0d8a0047850a8011e0d8e004783668011e0e420047836d8011e0dbe004782d08011e0b3e004782ce8011e04d60047813e8011e129e0047851a8011e0dfa004780e48011e003e00478515827ba004b06ef0012c001c004b00030012c11e4004b05bf0012c005c004b045f0012c172c004b05cf0012c1734004b0a150012c1b1c004b06cd0012c1c84004b06db0012c1b7c004b08810012c1bb4004b000b0012c13bc004b021d0012c1bc4004b00010012c1334004b01390012c1744004b04eb0012c1bd4004b05a10012c1674004b00090012c167c004b06010012c152c004b044d0012c234c004b00250023c126c008f00470035c015400d704210035c040400d7078f0035c019c00d7026b0035c09bc00d7027d0035c28d400d70a290035c07240fd50067812f8019e04ba006781248019e040607ea8030c040400c304210030c1bc400c306ed0030c04e400c3054f0030c02f400c305370030c03a400c300f30030c03d400c3099104ed4015600060055822f80156099a0055824d80156004200558378801560dda0055809c8015609de00558379801560b92))
def a19 : List (Nat × Nat) := [(11,0x1c407e824c122079), (18,0x1b683880fd04981e40bc018), (24,0xe203c41c80c004980c405e011), (29,0x3880f107202b4126028), (35,0x6340e205fc25c0fd04981e4052026), (41,0x3880fe04001fc0ec06702f00e005e016), (42,0x3880fe07e83c41800b8057027812609003b0178050026), (44,0xdb46af04981e40b2019), (48,0x15f83880ae04980e005e02d014809802200e), (51,0x3ab1c0c2fc0fe04001fc0ec06402f00f807602f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37002ac15bc00ab0063002ac15b400ab0609002ac122400ab0279002ac194400ab04e7002ac062c036500378378800de00060037825c800de017a003782a7800de09de00378125800de142a00378363800de0d9a00378390800de0db60037836f800de0dda0037809c800de0de6003782e4800de11a60037834e800de026200378139800de026a0037812f800de007a00378013800de032e0037829f800de0912003784a280332004b06f30012c1724004b06ef0012c0404004b00310012c1964004b05bd05134004e0006001380038004e002e0013822f8004e0dda001380058004e09de0013810e8004e0de2001380008004e099a0013809c8004e11a6001382e88004e11ca001382e78004e08f2001380128004e0e12001381258004e00aa0013824d8004e12ae0013820d8004e0c36001381618004e056e001382a88004e00c6001382738004e032e001380c78004e0c12001381338004e04f2001380378004e03620013801b8004e0dda001380008004e0006001380038004e099a0013800b8004e08be001382e88004e11ca001382e78004e004a001383848004e0de20013802a8004e0936001384ab8004e0c36001380318004e08360013823c8004e056e001382a88004e0016001382778004e04960013809c8004e043a001384698004e0586001382738004e032e001383048004e04ce001383bf8004e0b42001382cf8004e0b3a001382d18004e0962001382ad8004e1302001383708004e0dba001383918004e0d9e001383648004e0e3a001383628004e04e60013834e8004e031e001380378004e0a5a0013837e8004e0152001380628004e0846001382068004e0dde001383798004e068a001382e58004e0b9a0013850a8004e0d8e001383668004e0e420013836d8004e0dbe001384408004e09d60013837a8004e0012001383008004e0b92001382a58004e089a00138009801b6084a006d81dc801b61402006d8179801b60e02006d82d6801b60b62006d8386801b60f1e0658802ac001c00ab0003002ac174400ab08e5002ac173c00ab0025002ac1c2400ab055b002ac260400ab06e1002ac1b7400ab0723002ac002c00ab04ef002ac1bc400ab024b002ac1bbc00ab0479002ac16fc00ab0017002ac117c00ab06ed002ac087400ab0001002ac133400ab0139002ac168400ab059d002ac002400ab059f002ac180400ab08d3002ac106400ab0021002ac069400ab0065002ac182400ab0269002ac09bc00ab007b002ac046c00ab0047002a4004e0de2001381258004e0dda001380018004e099a0013809c8004e11a60013825c8004e0a9e0013805e8004e0026006d824d801b6034a006d8032801b60c12006d813981a72002700030009c1334002706f10009c12e4002700bd0009c117c002706ed0009c04e4002709570009c106c0027061b0009c004c00db006303c2400960dde002580038009600060025823c800960b7e0025800b8009608be002582e5800960b9e002582e680096142a00258363800960d9a00258390800960db60025836f800961102002583768009600160025827780096043a0025837880096000200258266800960272002582e88009609d60025837a800960b42002582ce800960012002582cf800960c0200258379800960b9200258496800960dc20025836e800960e4600258367800960d9200258012801b6086e006d8038801b600da00758055801d601460075832c801d6144e00758018801d600760075825c801d6017a0075803b801d609360075803a801f60f66007d8124801f603fe007d801e801f604de00e4803bc000c00ef04b9003bc114400ef01a1003bc228c00ef09470273401d6000e00758001801d60b42007582ce801d60012007582cf801d60c0200758376801d6000200758266801d600da00758051801d60dde0075823c801d60b7e00758379801d60b920075832c801d6144e0075801d801d609720075829f801d60b3200758378801d6017a007582a7801d6002e0075822f801d600620075850a801d60d8e00758366801d60e420075836d801d60dbe00758005801d609de0075810e801d60a9600758226801d611a6007584ab801d60c3600758161801d6002600758273801d6019a00758322801d6046e02288036c000400db00030036c001c00db04cd0036c005c00db045f0036c24b400db06e10036c1b7400db07230036c1b3c00db06c90036c009400db04370036c01c400db06ef0036c11e400db05bf0036c1bc400db06ed0036c04e400db05a10036c167400db00090036c167c00db06010036c1bcc00db05c90036c01ac00db006d003ac196400eb0a27003ac00c400eb003b003ac03a400eb00bd025c401c6081e007180108267a00db00070036c000c00db092d0036c1b8400db06dd0036c1c8c00db00250036c01ac00db06590036c11e400db0a150036c1b1c00db06cd0036c1c8400db06db0036c1b7c00db06ed0036c002c00db04ef0036c087400db06f10036c000400db04cd0036c04e400db054b0036c113400db08d30036c203c00db06ef0036c173400db05cb0036c049400db02390036c048400db05690036c1c5c00db059b0036c08a400db07630036c10cc00db04e10036c0a141475006b8001801ae000e006b800b801ae08be006b82e5801ae0b9e006b82e6801ae142a006b8363801ae0d9a006b8390801ae0db6006b836f801ae1102006b8376801ae0016006b8277801ae043a006b82e8801ae09d6006b837a801ae0002006b8266801ae0a96006b8226801ae11a6006b8378801ae0842006b8080801ae0f1e006b8035801b604de006d8079801b60472006d801e801b6146a006d8124801b6039207ea8035c1bb400d7054b0035c000c00d7000b0035c001c00d704ef0035c087400d708d30035c108400d7044d0035c000400d704cd0035c005c00d7045f0035c040400d7078f0035c285400d706c70035c1b3400d707210035c1b6c00d706df0035c1bc400d701390035c1bcc00d700470035c00f400d7012b0035c096c0c29) (ReplayFast.packedGroup 3 0x378370800de0dba00378391800de006e0063802a8018e0842006380518018e0f1e006380358018e00ce006381378011a00ab06f3002ac172400ab06ef002ac196400ab003b002ac16f4144d00378003800de000200378001800de099a003782d0800de0b3a00378004800de0b3e00378300800de002e0037822f800de004a00378009800de0dda00378005800de09de0037810e800de0de20037802a800de093600378046800de00ca0036802ac000c00ab000b002ac001c00ab04ef002ac1bc400ab024b002ac000400ab04cd002ac168400ab059d002ac002400ab059f002ac180400ab0017002ac117c00ab0025002ac004c00ab06ed002ac087400ab0139002ac234c00ab0957002ac106c00ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3782d0800de0b3a00378004800de0b3e00378300800de002e0037822f800de004a003782e5800de0b9e003782e6800de142a00378363800de0d9a00378390800de0db60037836f800de110200378376800de001600378277800de043a00378378800de0272003782e8800de09d60037837a800de0a9600378226800de11a6003782ad800de1302) (ReplayFast.packedGroup 0 0x378003800de000200378001800de099a))))
def a20 : List (Nat × Nat) := [(9,0x1c407e824c0f2018), (18,0xe203f41e20c004980c405e011), (27,0x1c407e824c0f205b), (42,0x3880fd07882b4126028), (53,0x31a07101fa09303c817c052026), (56,0x17403880de04980bc02200f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66f0010c0484004302cb0010c0aec0cfd001f80018007e0972001f84088007e0822001f83788007e0dda001f809c8007e084e001f84698007e081e001f84d18007e1262001f80108007e0996001f848b8007e048a001f821b81822003706f3000dc170c003706ef000dc16ec00370811000dc1bc4003706ed000dc04e400370427000dc00040037044d000dc000c003705cd000dc16ac003705a7000dc2324003700e9000dc19640037041f000dc0c9c00370339000dc0d34003703fd000dc229c003705d703ab4002e04b2000b811e8002e0472000b811b8002e0de2000b83768002e0272000b82138002e0002000b82a58002e089a000b80018002e11a6000b83798002e0dde000b850a8002e0d8e000b83668002e0b9a000b82d58002e0b4e000b82a78002e017a000b80048002e0016001b83488006e12ea001b800b8006e0036001f84f78007e0dbe001f836d8007e0daa001f83908007e0d9e001f84088007e0b76001f82e18007e0d92001f800f80096064e002581a68009607fa002584538009612e2002582eb80096048a002583ab800960c120025834e800960672002584d080096083e00e8800fc1bc4003f00bd000fc153c003f0239000fc08dc003f0235000fc1bb4003f0139000fc1964003f08c9000fc2064003f002d02ff4006e0de2001b805e8006e0a9e001b811c8006e046e001b811a8006e0822001b83768006e0272001b82138006e0006001b84698006e0de6001b83778006e087a001b80558006e136a001b80748006e0c2a001b84938006e0b02001b81a38006e003a001b80118006e0b7a001b81938006e0b86001b81fe80d32001706f10005c02f40017054f0005c0964001702390005c08dc001706ed0005c04e4001704270005c000c001708d30005c172c001705cf0005c173400170a150005c1b1c001706cd0005c1b4c001706d90005c146c001708010005c002c0037050f000dc13a40037097d000dc25d400370811000dc005c00370879000dc02ac003709b5000dc28dc0a210017829f8005e03d200ca8005c1bb4001706f10005c04e4001702390005c02f4001700130005c153c001702370005c1dec001702590005c234c001706f30005c104c001707cd0005c211c0017000b000bc25d4002f01e5000bc1e1c002f097f000bc2164002f0595000bc00340ea50013800f8213a001706f10005c1bb4001701390005c08e4001708470005c08dc001707cd0005c02f40017054f0005c090c001704270005c234c001709d50005c2924001701f30005c1e2c001707fb0005c00bc041d0009837880026017a000982a78002604720009811b800260dda0009809c80026000200098001800260a8a000982cb80026019600098348800260a1e0009842382922000f00010003c1bb4000f054b0003c1134000f00030003c234c000f06f30003c1bbc000f05cb0003c173c000f05cd0003c2854000f06c70003c1b34000f06d30003c1b64000f051b0003c2004000f05d10003c1694000f05a30003c1ec4000f02290003c1644000f04490003c165c000f05990003c13b4000f06910003c1ba4000f08110003c16ec000f05c30003c18c4000f050f0003c1bdc000f00f90003c074c000f08790003c1964000f04410003c16bc000f08050003c1764000f09150453400060dda000182a580006089a000180018000611a600018407800060de600018378800060dde0001850a800060d8e00018366800060ba200018472800060b9e000182e6800060b42000182cf800060b3a000182e5800060b92000180008001e0012000780058001e000e001383908004e09d6001382668004e09de001383008004e0db60013837a8004e02720013810e8004e0dbe001384408004e002e0013822f8004e0026001b80128006e006e001b83848006e00b2001b80238006e0cb2001b802a8006e0b7a001b825c8006e144e001b805e8006e00c6001b80328006e00ce001b801e8006e0492001b812d8006e0f66001b800d8012e0f96004b81148012e0096006b82cd81c5a00cb00010032c000c00cb00070032c133400cb06f10032c168400cb059d0032c002400cb059f0032c180400cb00470032c015400cb04b90032c02f400cb054f0032c168c00cb04b10032c174400cb08e50032c173c00cb00370032c1c2400cb092d0032c1b8400cb06dd0032c1c8c00cb06cf0032c1b2400cb071d0032c1b1400cb0a150032c1b1c00cb06cd0032c1c8400cb06db0032c1b7c00cb00130032c016400cb00170032c117c00cb00250032c1bb400cb000b0032c13bc00cb021d0032c04e400cb054b0032c113400cb08d30032c166400cb053f0032c08a400cb02370032c08e400cb077b0032c264400cb06fd0032c007c109d006380008018e0006006380038018e099a006383788018e0b42006382ce8018e0012006382cf8018e0c02006380238018e00aa0063825c8018e017a006382a78018e0b46006382588018e0ba2006384728018e0b9e0063801b8018e0e12006384968018e0dc20063836e8018e0e46006383678018e0d920063838e8018e0d8a0063850a8018e0d8e006383668018e0e420063836d8018e0dbe006380098018e00b20063800b8018e08be006380128018e0dda006380058018e09de0063810e8018e0272006382758018e0a96006382268018e11a6006384078018e04da006381388018e04fa006383bd8018e0452006382a28018e0b36006384c88018e10a20063837e8018e015201208023c001c008f00030023c1744008f08e50023c173c008f00370023c1c24008f092d0023c1b84008f06dd0023c1c8c008f00010023c1334008f05a10023c1674008f00090023c167c008f06010023c005c008f045f0023c0094008f05cb0023c1734008f0a150023c1b1c008f06cd0023c1c84008f06db0023c1b7c008f08810023c1bb4008f000b0023c13bc008f021d0023c1bc4008f01390023c13ac008f06f50023c152c008f044d0023c234c008f04210023c028c008f078f0023c01ac008f00670023c09bc008d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb81218002e0472000b812c8002e00160021826480086097200218262800861326002182a9800860b2e002182e1800860dea00218367800860daa0021836d800860dbe0021800f800860042002d8261800b60f46002d8012800b60876002d80f0800b60fb6002d80e6800b60fe6002d8338800b6049e002d8303800b6089e002d825e800b60c62002d821a800b60862002d8441800b6083a002d8331800b60bca002d82f4800b60e76002d843980daa004b05cb0012c173c004b05cd0012c2204004b04270012c27bc004b07fd0012c02ac01c5002180058008600020021826480086003e002184c9800860d9e0021836a800860db60021836f800860de600218001800860972002182e1800860dde002182dd800861022002182cb800860de2002182a980086095a0021812c8008604760021811c80086046a00218208800860dda002182a580086089a0021846980086082600218223800860f760021800d80086025600218062800860186002181288008604a60021821a8008602be00218221800860042002581fe80096069a00258193800960cb200258051800960f1e002584a78009613de002580f580096134e0025846f81d2a004304bd0010c000c004304b90010c1bcc004305c30010c108c004308830010c2044004300010010c1324004306f10010c1bb4004301390010c109c0043054b0010c234c0043080f0010c229c004304cb0010c1754004305e70010c25ac0043005f0010c03740043) (ReplayFast.packedGroup 1 0xb83788002e0dda000b809c8002e084e000b80008002e089a000b80018002e11a6000b83798002e0dde000b82e88002e0b4a))))
def a21 : List (Nat × Nat) := [(0,0xe203f4126079), (3,0xe205e015c0ac04981e40ec058), (4,0x1c40bc82b012607903a80c005e02d), (5,0x38817e0bc82b012607903b00c005e011), (9,0x9700f806e03001780a8022007), (11,0x9602b00fa06501e00c005a02a), (13,0x71025c0f106082b012607901800bc05400e), (15,0x38817e056024c0fa07601780b002200f), (18,0x3ab1abc25c09303881a80c803e01b80c005e00e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1f83788007e0dda001f809c8007e0002001f82a58007e0006001f84698007e101e001f83798007e0dde001f82e88007e11ca001f82e78007e0b9a001f82e58007e0992001f825c8007e098a001f84c98007e0aa6001f82cb8007e11c2001f800f800861022002182dd800860b8600218367800860daa0021836d800860dbe00218010800be0986002f8017800de005a00378220800de048e00378062800de114e0037800d800de07fa00378092800de026e0037812b800de069a0037834e800de04a200378193800de0ada003782ae800de0cb200378384800de0e2e00378051800de0ace01208017c130c005f05cb0017c173c005f05cd0017c264c005f06cf0017c1b54005f06db0017c1b7c005f08810017c1bcc005f00030017c12e4005f05c30017c1bbc005f05bb0017c2044005f04c50017c0004005f04c90017c234c005f06f10017c1744005f08e50017c15cc005f01cf0017c2894005f06590017c0c9c005f05f70017c0d34005f04c10017c1ed4005f06450017c0914005f06090017c065c0e11002d82e5800b60b9e002d82e6800b61102002d8379800b60b86002d8377800b60b76002d8408800b60de2002d8376800b60272002d82a5800b60006002d8469800b60ba2002d84f7800b60d36002d84d6800b6136a002d832c800b60f6a002d819380d32004306ed0010c152c004308d30010c2384004305970010c1bc4004301390010c109c0043044d0010c1ac4004307c30010c070c13dd) (ReplayFast.packedGroup 2 0x2184bc800860036002180eb8008609620021827581d42001b043f0006c02f4001b054f0006c04e4001b05750006c15f4001b05770006c257c001b01dd0006c0954001b02570006c1fec001b077b0006c004c001b08c90006c00340043074900eb4007e084e001f80058007e000e))
def a22 : List (Nat × Nat) := [(6,0x5602000fa07903801ac0d204801d80dc06002f016804802200e), (15,0x38817e056024c0f207601800bc058011), (16,0xe205e025c0f107402b012608003e81e40e006a034819009004001f00e006e03001780a805000e), (22,0xd5e1c40bf05e01e20c104981f40f207203801a80c802f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1322 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 14, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1322 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<78) : outRef i%2≠0 → outRef i/2<1322 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<78 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<78 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<78 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<78 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<78 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<78 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<78 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<78 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<78 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<78 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<78 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<78 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<78 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<78 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<78 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<78 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<78 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<78 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<78 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<78 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 42, newAt (1280+i.val)<78 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1322) : newAt i<78 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7238 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 14, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7238 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<78) : outRef i%2=0 → outRef i/2<7238 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.H1 := by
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
