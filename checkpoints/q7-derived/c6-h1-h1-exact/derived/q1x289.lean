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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x58819a2cf81952e301262e14b821d2843c116874f10f88c51d1c2930bac2e71f0db01085826016f425e07c07c51f047be6b8c14815e0149052818c16dc18a182411b181448004dc13804e414104f446209381790b780d004301de0b802d904201db095425609401cf061419106040fd else 0xb45b61487024444ac27946c81a54488f2c2784e2d6da4ca41f28ca33285b686d1c5dc1878b94185cf3a0e4446e11d0c4711ac478312846c35944723105b5c6d19b056ba0e2b0ac4b5b0af42b30c01b456b9cd7308c8b1d08d02373248c9d07e4c97324db286c69ae6314415f2c44161) else (if page < 3 then 0x39293d26dd0cf23618d884878d853631222361d398362d22136293d02fa8c6031991b731891b4318539531913aa6d31b0b28f4a3a28d929a4a6c9f027f09f84b709fa4c248e923ac8ef23a121b4b107741df11af1de12c11de83cf1234487121848a1225215123048b49852116db5262 else (if page < 4 then 0x4125be26f81bd66e15b7d6dc5b666d3db346c39af240a102440890204c74ffe40090056f7dbd56e11b7c6dc1b656d39b336c95b0d6bc4f653d88f603d7d2f84be4f433cfcf423d11b6f6d91b4d39ace673998e643a38e914a89b7548c4dd438f8e3b3924e3c392ce3d3930e4849d53ad else 0x61ecc8b63458c830d8c2e30c187656d587562698926234b352904a475ad57b75a917f55aad6aa5eb58115ac16af5ecd6a25fc56a826d96695fd88a81c8c4225885597565559b585d615565166d5955658595d63c589161d05c15b256995a06f91be36e19b7e6dc9b676d41b0f6bcd04f))) else (if page < 7 then (if page < 6 then 0x674d6dc68519d667559fc493525159f19c8671120d482119346559bd66950cd43710d360dd93560698ff5f4100f404901140357833d30f4b3d40f4a646d6d15b0d8b65b056c963a16c862b56bd62b18fd5b2d6be62bd8e55b1d8e462ace0d386989659b8d3e3554d43350563561f1634 else 0xc4c27f06a14e5538d9936a6d9966665a6e69c1aab53614d753554d46a61a6a6a65a9a6aa996551e9478650194150a542650854245089a974fa990a6445a21643590f63c18f368258f54edd8bf63098c44e39841692582760b1826686931260197ff4bb52e84ba5a285b756d767656da) else (if page < 8 then 0x1fa071b1c6070f1c247011bac6e21b406a21a4c66c1968640105c414102c4030fe43ef0f983dc0f303ae0e783790d9c3520cf54de52f148b5209458513d4354fd93e84f593c54ec539f4e013364c892fe4a9d22347591b94580e98393cd8d32a4c672e64b4c29bc9fe23c078015c848f else (if page < 9 then 0x501d3574d453474d05247491123648b120348011f247a918f463518145c516942e10b342a50a44279093421907d41d0e073810dfb37d4dea3740dc736e8d3134b4d223470d1033eccee338ccb82c1caff2bdcada26ac9a62678998263c96424e0927240889f227088d221485920bc81d else 0x50fd43a329d1d34f3d3a92d253942bed3d42be93af4eb139b4e5d3931f447d34c186201888621171c5c64b0130d4b852db4b0c0e73fc08de35d8f291da45c82d2c5c02d0c0be2cfc0bd2cf4a9e2a40a8f16fc5ba16e01dd073412104280ff03ec0a20261c3a70d9c265231443510540b)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1c894ad2d70f5628b09b83d849ba4128e6542742395e0169d31b50db663155069e9aa7636da8d62858a36a059b969e19b769d585869fda7669c975d5d5d7565d557fa63a995a64c97c162e19315d918816549880652987e61e98785d196f95bc16ef5c315e955a55304e752c94e7144d else 0x435414059399f86164d351e7938b5a30c5552590b45d2574a5d1d75c56295a956246185d6572f5c017105d3572e351d54530cd7075a457175a548dd22b87a30a6d70a4bdc14e28a85d75951714591cd775bd1887350976538900df19c821f51d0e6117550d743250d643610c7085c72a) else (if page < 13 then 0x4ddd2ab4b5d25b4e893a74e453904c153044aed4834f3402e467519c50dd438655cfe064bcf1e53714bb70d5c28709dc247089c21707dc1e7075c1b7069c19705dc167055c10703dc0d7019c057009c016ff5bfc6fc5bed6fb1be86f9d4e65225043162101c397cf63187cf5b0825007 else (if page < 14 then 0x31a40ac22fd7f805959153d68b0e5fc15d35749a3d69984a600544bc12d800a0190028009c02100640183220c7f2dc4b692cccb2a16885a3166c59a16645a416590174058e9c3a84e772c4cb7b2cdcb364ee53b82924a481ee93ef4f813df43790dd23c4a8a15ec60316d544a4bfd375 else 0x2300b5a059cd5c65e4ead4004fea2d4ce736245a2f391423b39750be408538929c527235102f134ec88640993f235450c035a4e4e35a160e05602bf08396c038850d24fdd38743085d92d6416042fc5741634feb39602b01e705db17690c31e74cf32d542a32d402c51e590c1359cf3d))) else (if page < 17 then (if page < 16 then 0x5c616832c916f13194a07326174f60b973263042e2238cd7e5d318725c354c55d2d4955f3d72c68c1a3130ed3885868b18451057f30f9936588c8be62c88c30578ffa6218aad35e565253e0f2116008d21d1101d23045a73c90fe5237cd5d6220f3560ccfe83cbc9e33cd0a2415dcc4b else 0x5a14d5602ad7011da04425a718b1563015a1df568a232d64a5ca56865bf5753385c9b436b97123fb0e194f2973f3cd971c5c8170e0e40f4d5cecb1b5cc4de961d0f254321761391141a3d6476b61488d16a78f6638881163fa56bf622d4280004b265a3d03f5a1c9e05cd82b9582d40f) else (if page < 18 then 0x312138648c0db02c7ce16386d7435d093845d44dee2d1141332dce2c06ac0dd1198c525ce08722d59703213972726d446722cd20c0fc964b270969835381e4209486b229c26f5c792d300f023d505d2d131c4d742e00b174e141f43fd901e38316fe01107a535d4b201104f5d5cd1735 else (if page < 19 then 0xa0447039044760b082be31acd634b9d4810b90c3511e477e391c43d29b8d660b7c91a4bd07555bcca0c2874c7539a4c2934a96990834b10098419b466599d11742ab43fca3c354171d3134c6c07947341c8446906742e110c02b84ea169b2d792f65a5d75f5b18997313172d30d0a03 else 0x1c3e)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x9a6b300029a9e050663a8c6b0027057661a8c29169e011a00bcb23164402160254b10161a29b85368055803926fc00ac01a91cc00963bf075a003f1d583aa8018800b00ba2f2802388f21158224843d08640052011403c807f0b8c16f801085840a3812d001e818503120a38142000f01be08b807c000d else 0x4b33a641cba0800aae505c6cb8d00698003000eb7996bb2d345a64b4b00c3800100fa014542000374de002dc057a40c43fc007d0da004f008203740099e820022736813e9c8e03727188e2e0023003a005c07b806d)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4005b01b801101b806e01b806e01b804001b806e01b806e01b806e01b801b01b806e01b806e01b805a014003f008c06e006401201b804f008000901b8028016002501b801d00c806e009801300e006e011000d014804301b806e0108069013404b0010000007006d018c03d019005c else 0x1b806e01b806e010406e01b806e01b806e01b806e01b806e01b806e000c04e01b806e01b806e019406e01b806e01b806e01b806e01b806e01b806e01b806e015806e01b806e015406e00a406e01b806e01b806e01b806e01b806e01b802e01b806e01b803301b806e01b806e01b806e) else (if page < 3 then 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e00bc06e01b806e01b806e else (if page < 4 then 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b804701b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b8007017400801b806e else 0x1b804901b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e))) else (if page < 7 then (if page < 6 then 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e00dc06e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e00ec06e else 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e) else (if page < 8 then 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e else (if page < 9 then 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e else 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e else 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e) else (if page < 13 then 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e else (if page < 14 then 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e else 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e))) else (if page < 17 then (if page < 16 then 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e else 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e) else (if page < 18 then 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e else (if page < 19 then 0x1b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e01b806e else 0x1b806e01b806e01b806e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x12805401a00700300148090011a4062029004e901880a404b880a404a009ce037017809f7017809c00f9c06e029013ee02f014809f0808403a0198403a019008e1010807c0238404201f00cc201f00c80470808403e01d8403e01d00cc7813c03e010007c0340160075f00f805c01ff00d805c01f7c04201f00dc742331c04e00f004001d00d00500197403a015006dd00e806c02bd00d805401b6c07601b005db01d807c0376c07601d00df601f00e806e321118c026007002000c80580280088c02600b0038010006402c0148c02600b003800c80580280088c02600b00380100064028008b201900a8026c806402e015c805c02a009ae03700c805f700c805c00fb807c032017e2051018804620090018008002200e006002220090028008002200e00600222009002800c002200e00600222009002800c004001100700222009002800c00400110060022880c4042011a20110078036200f00680271017804401f0e047013803c010007802800d7807c01e007bc03e00f005cf017804401f7807c02200fbc02200f003de011007802f1016804401b3405a011006da01d0088036d0088034017880a40220099202900c8026900c804401348044012007,0xdf10d8d0d5f0d310d040cd60ca90c7b0c4e0c200bf30bc50b970b6a0b3c0b0f0aab0a7d0a510a230a0d09a9097b094d092108f308c50897086a085407f0078c072806c406960668063c060e05e105b40586052204be045a03f6039203640336030a02dd0279024c021f01f101c40197016a013d010f00e200b50088005a002d0000) else (0x14e06701b80bc050027812801d4d096fd036817409b4c06601b00b80500268110019740a204d022d1026812c01be40d2059024d90288124013640a2049022ff01f80ec06ff80ec06e01ffc076037017cec25f7607b01d80aeec07602b00ddd80fc07602bbb01e80ec05737097cdc2533603b00f8070037019009802d6e07701b805edc0ee037013db80dc04e017b703b80fc06f3005801c008003101700b0021c4062029008f101880b4023c406202d014e202d0148047880c405e011e203101780a7101780a4023c406202f016e202f0168047101780b40532f096cbc2532f08ccbc223c40de031017cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01f00c005e02a0074b815c06e01f00bc0540260076f01880bc01f2d094cb4223c40da031016cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00b40540240064b015806c01e00c005a0240066202f01680af580ec05e02bec05e02b005eb01d80b4057d80bc05a02b94847e5211d948447881a40620299402a007003001480980480089402a00d003801800a404c0249402a00d00380148098048008,0xd710d0d0cf70cc90c650c370c090bdb0bad0b7f0b510b240af70ae10ab20a830a540a250a0f09f9099509660937090808d908750847081907eb07be079007620735070706da06ad06970681066b0655062705c3055f04fb049704690453043d040f03ab034702e3027f0252022401f701c9019c01860170015a012c00c800640000)) else (if page < 3 then (0xe206f03580bff81c40de06bb684c6d80ec03801b40d406402600b3e81b409a02dfa06d03280b7e81b40ca04de206d02680b7e81c40da02dfa0710368137881b40ca02dfa0710368197e81b40d602dfa06d0358137881b40d602dfa07103681aed00e803801a40cc06402400a3c81a4092029f207103480a7c81c40d2049f206903280a7c81a40ca049e206903280a7c81c40d2065f206903380a7c81c40d2067b084a6c2119b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102e01600a0020c205d02c81470817c0b2051be057027807ff81840be01fc205f02b807ff81840be057c205f02d807ff81840be05bfa05d0268077e81740aa01dfa06102e80770817409a01dfa06102e8137e81840ba055f20590248067c81840b2019f206102c8127c81640aa019f206102c8157c81640ae019a803400c00510270130090010e2061028804788144092011c205102480478814409a011c20510268047881840a204de205102780470814409e011e2061028813f0814409e04da784bf881bc0a204f,0xc640c360c080bf20b8e0b600b320b040ad60aa80a7a0a4c0a1e09f009c209940966090208d408a60878084a081c07ee07c007920764074e073806d40670060c05de05b005820554052604f804ca049c046e0440041203e403b60388035a032c02fe02d002a20274021001e201b401860158012a00fc00ce00a000720044002e0000) else (if page < 4 then (0x2fc0fe04001fc0f407602f00fafa179be85c6fa161be84eefa137be84befa12dbe84a6fa11fbe8466fa111be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfa07b0368177e81ec0b603bfa07b03580eff81f40f603bbc85c6f2161bc84eef2137bc84bef212dbc84a6f211fbc8476f2119bc8446f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3c81d40d2059f20770348167f81dc0ce037f207702b80dfc81dc0ce037fe07903b80dee212fb884b6e2129b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030e206d02880c7881b40d2031e206f0348146de131b703b80fc07003781a80cc04eb703b80e006f035019809c02efe06f02780bf7819c09e02ffe06f03380bf781ac09e02ffe06f03580bf881bc09e02ffe07103780bf881bc0ce02fe206f033813ff81c40de067,0xc3a0bd60bc00baa0b940b7e0b680b520b3c0b260b100afa0ae40a800a1c09b80954092608f808ca089c08860870085a0844082e0818080207ec07d607c007aa074606e2067e061a05ec05be059005620534050604f004da04c4046003fc03980334030602d802aa0294023001cc019e01700142011400e600b8008a005c002e0000) else (0xb105682ac14bd40ae05602ac14408a0157582ec15e0abbb05782b4157d00b805802a414c0a40147402e01520a60520220051d00b805802a41480880147482a414e0a5a90538294113620a905382979c16e0af053f382dc1520a7b705782a414fc80ac054029414408401270028413c09c04c0240041c00c00508278138098010708304142091e10608284133820a104c8247841820a104ef0828413a091c10508274123820a104e8267841820a104ff0828413e091c1050827c123820a104f82668413e099048e0828413e09da104f82741237c0a004f826812c08e00f6f828413e08fe106e828413b780a004e826812808c00e5c028013209604a0220031a00b0050024411808800868828412208dd104882341134209104682274412208f044e8824411e08da1048823c11b2208f04682277c19e09f047d0827c12208fcf04f824411f5e09f048823fb419a0ad046e682b412208dad04e824411b90098048022410c0840046482a4132089c90548244113520990488226fe17dbf85e6fe13bbf84defe12fbf84b6fe129bf8466fe111bf03f810007f03d01d80dc03e,0xce80cb90c630c340c050baf0b590b030ad40aa50a760a470a1809e90993093d08e708b80889085a082b07fc07cd079e076f0740071106e206b30684065505ff05d005a1054b04f5049f04700441041203e303b403850356032702f802c9029a026b023c020d01b701880159012a011400fe00e800d200bc00a60090007a00640000)))) else (if page < 7 then (if page < 6 then (0x78834419a0c9f1068833c123e20e1068833fc41a20cf064f0834419e0c9f1068833c19bdc0d0067832818c08e0277703781a00cf065023809dde0cf063823fbc1be0cf063f7833c1960c7ec06e034019a0ca0620133b01a00cd065031011804ce8068032418c0c40440123a01b00d00648310110048e7067832418fca0cd06483170417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102020c10588287fc17e0bb05bdf82ec16e09fbf05d82dc15ff40be05e02ec1640aa04d7d82ec15603bfb05f82ec077f60bd05d80eef41760ab01dfb02f81700b7059029812dee0b705380defc16e0a701bfb82e416e037b905b829c06f010788304163e20c10588247c41620a9048f883041620a9c105882a4123e20b10568247c41820b1056e082c415a091f105882b4153620ad0548247041620ad054f883041620afc105882bc123620af0548247041620af054f882c415e0adb105782b4123820b105782b6c415e0ad054df02c015e0aa053023805ddc0be05802bc1540a60177782bc1560a7af055829c11f780b005682a814808c0167602f01600ad0550290059d80bc05802b415408c0167602f01600ad0520230059620ad0528237b415a0ab052d682ac14a08d,0xe5b0e2c0dfd0dce0d9f0d700d410ceb0c950c660c370c080bb20b5c0b060ab00a810a5209fc09a5094e091e08ef08c00891083b080c07dd07ae077f072906fa06cb069c066d063d060e05df05b005810552052304f404c5049604670438040903da03ab037c034d031e02ef02990243021401e5018f013900e3008d005e002f0000) else (0x47803e3401b120098083f81f80f807803801010107f03f01f00e00600202020f10708306020fd07c83c6020ff0708306020ff0788306020ff0788386020ff07c8386020ff07e83e6000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83ec1ee0ef8083fc1ee0df8083fc1ee0ef8083fc1f60ef8083fc1f60f7ff07d83ac1770007c83d81e80e805c01e2000f907b03d01b00b803c7f83dc1ce0b7ff07c83dc16f0007883b81d80e806801c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107603a01a00b00384041fe0f1077ff03bc1d40e606702b80dde20ef06782bffc1e20ef057ff83c41de0cff1077839c15fe20ef07582bfc41da0cd056f883b41ca0adf1076839419be20ed07582b7e01e00e90730390190068f10748324153e20e907282a7c41d20e7054fa03b01d00e506202900c9010708344143c20df06e8367fc1be0cf04fff83841be09fe106f833c13ffe0e106f833ff01ba0da06a033013805cfd070837413bc20dd0668277e01c00d906b0350190058e006c83581a80c804c0163e01b20d606a03201300588083c41c20d1f10708344123e20d10648247c41c20d1064f8834419a091,0xe970e820e6d0e580e010daa0d7a0d4a0d1a0cea0cba0c8a0c5a0c030bac0b550aff0ad00aa00a700a400a1009e1098a0933090408d5087e082707d1077a072306f3069d066e063f061005e105b205830554052504f604a004710442041303bd038d035e032f030002d102a2024c021d01ee0198014200ec00bc008d005e002f0000)) else (if page < 8 then (0x4f027012601e00e7f026012607e00c7e026012607c00c4c024c0e6018f004c024c0e0018e004c024c0c0018cc04c024c098018c804c024c090018c004c024c080018ae04c024c05c018ac04c024c05801898049808c0313c0980498078031380980498070031fc09304801f8021f809304801f0021260900398043c01260900380043801260900300043381260900270043301260900260043201260900240043001260900200042b81260900170042b012609001600424c1200230084f024c12001e0084e024c12001c0084c024c1200180087f81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eec8167440a39a04dcb025e481271c08f62031af017d680b6ac05752029a7013d28096840433e01f9d00ecc80664c02722011,0x977093b08ff08c308940858081c07e007a40768072c06f006c106850649060d05d105a20566052a04ee04b20476043a03fe03c203930357031b02df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 9 then (0x3f01e009303e01c3f81c009303f0183f01c009303e0183801260730307803801260700307f033812607e0277e033812607c0277803381260700277003381260600277f033012607e0267e033012607c0267803301260700267003301260600267f032012607e0247e032012607c02478032012607002467032012604e02466032012604c0247f030012607e0207e030012607c0207c030012607802060024c0e6040f0060024c0e0040e0060024c0c0040ce060024c09c040cc060024c098040c8060024c090040fe057024c0fc02efc057024c0f802eae04981cc05de00ae04981c005dc00ae049818005d980ae049813005d900ae049812005d800ae049810005dfc0ac04981f8059f80ac04981f00595809303980b3c015809303800b38015809303000b33015809302600b32015809302400b30015809302000b2b815809301700b3f012607c011f8024c0e0023e0049818004780093020008ff813c09303f007bf013c09303e007a7812607300f78027812607000f70027812606000f60027812604000f57027812602e00f56027812602c00f4f024c04601efe04e024c0fc01cfc04e024c0f801cf004e024c0e001ce004e024c0c001cc004e024c08001cae04e024c05c01cac04e024c05801c,0xe7e0e420e060dca0d9b0d5f0d230ce70cab0c6f0c330bf70bbb0b7f0b430b070acb0a8f0a530a1709db099f0970093408f808bc08800844080807cc079d0761072506e906ad0671063505f905ca058e0552051604da049e04620433040403d503a6036a032e02ff02c30287024b020f01d301a40168012c00f000b40078003c0000) else (0x1ec0e7dc0e7bc0d602bda06b025ef03681af781a40cfa40ca025da069032eb011f3035e7011f3033eb033f3032eb032e7032db025806ee816c0377c0ba05bae04700bdf02b805ec815c02f740aa015b205500add02c81579816f9815ed815ed81568c0c602b01380900470037d01e80efd01d8077d01d80b7c80e406fc80dc033d402bd404b28057280b404b6809400b94052025a404a005b4052025ac0473808e5011d500e8056a806402bd00c8057600f005f80340171c02e007b803c00f7004801fc012007a803400b50048017a01cb78b1c0f4c1a17f81f809303f01f3f812607e039fe024c0f8073fe078024c0fc070,0x78d0779076507440723070206e106c0069f068b06770663064f063b0627061305ff05de05bd059c057b055a0539051804f704d604c204ae049a0486042f040e03ee03ce03ad038d0379036503520331031102f002d002b0029d028a027702560235021601f701d901b80199017a015c013d011e010600ee00d6009a006b003c0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x6082e013e09904b02501100188003f41f40f407602ec0f92e03700f806002f015009afc17803f81e80f207603a01840ba03e01c4001fc0f407603081780b005001f0083fc19e0be04f826812c08e00f5e00f207603a01c40b0038e105f027c134096047007afc08003f81e80ec05e01f5c010007103601a00a0030f0060022810c08403801025803c01d80c005e02d01480337817c0a004f826812d520a004c82581280919783f015808003e81e80d803c01800b4055c20c105f02f01700b00207083781b80d80680307981ac0ce063821be41ea0e5fd07c83d7bc1d60abfb07683af9c18e0a7ef073829fdc1de0e7f50728317d41da0e5e90728317d41d20e5f207503981c80a2eb073f583979c1cbe6093db049eb824f541277a0bb04ede82ec15b820bd05dfc82e416f720b704cdc82dc153820b905bfa02f01700b20520252f414bea0b9b9052de82e79415a0a5e50548296b41520a5b3049cd824e5c1272a093a3049c9822e4c10f26085fa075032f903a8157c81d40cbf40f2075,0xbeb0b880b310ada0a4f09d2096f091808c2086b081407be075a071106c8063d05e7059e05620540051e04fc04da04b80496047404520430040e03ec03b0039b03860371035c03470332031d02fb02d902b7029502730251022f01e601d101bc01a701920170014e012c0117010200ed00d800c300ae009900840063004200210000) else (0x3841820be05c02b41520408801c40c2029010004401c008ee05d82c015e0a60474001f80e106f03681b00d40680333fc1e40f10778390145d80cc05e02c015a0a404e024010802c9d01e807c03c01d80a8035d00e0606a0326c02dc132093048de00fa07903a0184092038014c041fc0fc078830412607cfc078824c0f8040e506282f0170093e907282f0170093e907382f81700b7049ff03f01f60ea049fc03201700990498223e01d00e0068032418c0c4054824c113c20b704c824c1115809e04c024c06e02c00bfe03e01ea0e4049f883a81820b1055824f701780a004e824f901580a8052824fe41da0e505e024fa815c0ac055824fc41ca0bc05682a814809101667027812008f045021aa0126028ff06782bc13e093dc05e02741260918003fc1ec0e607202f81760a8053824f8419e09f0498246f808003e81d00b603c01d80778419a0a004e824c12201c9d03fc1f60eb01f00f007603200d4f02700b803e01e00dc04001f00e806803200eff070830413e093db46af04981e40c20598c02600b002000c80580117c0b004001fe0ee07002f810007d03a01840b805801e00823c05e02d80f807602000f805b7817c09f049824411fcc0ae054029c1277c0a004f824c11d7c07e02000fa074030813407802dd805c0280132093f507402c01520a6ec06082b415208c0167a03041760b70520252e008003881a00c204f01800be2c05600f006002e0120037403601700b705802a413208801b80a00311c03e818407802000e80500190007c83d81e80c905c01e2e007903881b80d006102800c23c05e01f008003e01a00b4001820be05d82e015e0a90204001c20c105f02ec17009d02070830417c0bb05c02bc152040e106082f81780b805782b408100070830417c0bb05c02640811c01e008003a01a00a00330417009d04c8258110018,0x151a14c41460141713a6135d12e012891257121b11b71160112410e810ac106310270fde0f610f250ecf0e930e4a0e0e0dd20d960d5a0cf70cae0c8c0c500c140b960b5a0af60aa00a2f0998095c091008b907fa0796074d071106d50664062805ec05a3055a04f6049f041503b1035a02f6029f023b01d70174011100ad00560000)) else (if page < 13 then (0x1c08dda0e00306da35783581a805602a6d836183580adab8d320ce02774038a83a81cc06a03372c38b83980cdcb0e060e403271637683900c9c10db60da02d70236c83680b5b08d320d402a4c108003e810007aeac72d07501aabf022810c0840050018009a20cba0c802468632d8320091da8e820f203975707901cb880bae200eb880b6e200dbb583f80fddac1f807ce286edd60689d5c687d1065fd0c65dd0865bcbc637cb8635cb4633c6c5fbc685f9c645f7bf45d3bf05d1bec5cfb4c57f9d44c39804998b44338b04318643f78603f5fd879ffa0f37761a7e9c327d3064b920bf72217dceb08002027583e80f57e04001fc0f407602780fa3809c02e00f007602000f8074029f80f004001f40f407403881b80d806802800f2e00f004001c40d806802780c2f00f804001e40ec07103280e2f00f804001e40e805701c005ef00f804001e40ec05d02a80e22007102680bc0400110070032000f106082ec12203b,0xb190ae70a9b0a690a3709eb09b909870955092308f108bf0880084e07f507c30791075f073a0724070e06f806e206bd069806800668065006380620060805f005d805c005a8059005780560054805300518050004e804d004b804a004880471045a0443042c041503fe03e703c2039d034602d5023e01da0176011200ae004a0000) else (if page < 14 then (0x3c015808003c81c40d806502800f006002d0154b015803c01800b4054011002cf01fc0fa04f01f00ec05e02d010007c03be20cd05802b415209d9402a00d00300148098011f20f107703b01a00b0bc03e010007903b01d00920389402a009203801800a404c024fc07003741b40d404e75036819c0cb0457503681980cb0457f03e01ee0e606b7e03ec1de0dfe406a03301900b405602a0088025c80d4066032008802400a0030012de07202d01580a8012a881c80b405602a004a500a802200e006002a01200500180096f04a015003801800a80480096d01100480140060025a4044012005001800947011004801400600245c04401200500180090f01100480140060025f41d407a03701b00d604a0154bc1d407a03701b00d604a0155e41cc07603701a00ce0460134bc1cc07603701a00ce0460135f41c807403601a00ca0440124b41c807403601a00ca0440125e40e803c01c00c8048014be81d007803801900900292f03a00f007003201200525a07401e00e006402400a4a40e803c01c00c8048014bf81d007803801900900291903a00f00700320120053ce1d182f817803e01e7983a105f02f007c03ce886ee0b805900e0065d00ddc164032dd869a0b001869c323053029004c024d3864a0a601369c32505200934c19182900492608b60e803449622c83a00d1930bf4140020c905f60a00106482fb04d006a6112641dc06e98449907601b260125c1d806ccbc63506001032e18cc180040ba45a7051027804401eba05a7051008afc04b025002c014be812c016be81280149d44c107a01d3821b641c00da030016b821b6c1c0060,0x12a6120f11ab112110d8108110380fd40f700f270eeb0eaf0e730e440dd50d660d1c0cd20c550bf10ba70b5d0b130ac90a7f0a1b09b7095308ef088b082707d00779072206cb0674061d05c6057b053004e504b404830438040703d603a503730341031002df02ae027c024a021801e601b40168013600f800d400b0007e00320000) else (0x3f816e09e04001fc0fa06101d80dc04001f00ecb815c04f01f00c005e02a0134a015003701800bc05a0290044001e40e206e03280ec06002f016f101820bfe200cef808003f81f40e206501ddf010007d03c81b00d603c01dca015006803280e00600290137803a01800b805702b01520a605200c3c81d40e405b82a414fbb0d320da06b0353ab1c0c0e206f03200be5806c01e00c005a02a0065c010007103701a009a030c105f02ec1700a904c82440817c04001f40e806c02e00f3ab1c0c0d40660327e03901bc0d4066032013805c022eac70303881bc0c804fe506682f015a0aa04600b38813a09b01cc078038015009803e00fec05e02b415209104600b2e8038014409c0300072f808003e81e80e206501e75638b83940fe071037f283341820ad0548274059820be05c02a413a0910205c410007d03d01c407602f016f5638b83a81cc07103780be5807103280ec05e02dc104e826813208ce205f415006801c00c005202000c8023e016e0ae05602000f2071036019407c03c01d80e006e03001780b401d5c06e01f00f007603001780b404800e0067283241700b00548246000fa07403881ac0d003c01d80c005fe20c105f02f01700a002074108083c818207e03901c3ab1c0c1c806a0330192000c105f02f01700910205401d80d003e01b80c8060029013009002d7f07c02a010007903b01c4070030014809be015008003c81d80e806801c00a404c0240046082f81780b805682641220408e82600e803c01c00c8062029010006402c0149c04001f40e805b01d808003a014be02000fa07403881ac07803b8003e81e80e807103701b00d003c0185702a00d003e01d80e006002f01680a404c00efc04001f40f407403600f807803b015006a000fe07a03b01b807c03801b80c804c016f804001e40ec07403400f8070037019009802dc4080030417c0b80488102000fe07a03b01b807c03c01d80a80356c03801b40d406402600b3e015008003c81d80ca03801800a404d5c07a01f00f007603001780a804c01a0075402000fa07a038819407803801800a404d2e05701c40d603e01d80c005e00ef406e01f00f007603001780a804c01ac105f02ec1700a905002440817c09602000fa07a03880f007602f016de010007d03c817c0ae037,0x1a02196b190718a31833181017fa17a3173f16db165e161515d6158a153314dc1479142213e31374132812d2125411fe11b2115b110f10b910630fff0fa60f5c0f200ea20dbd0d330cea0c6d0c170bbe0b720b1b0a910a06096f090c0874080407a00723068c0602057804e1048a040d03b6033902af022501b4013800d500570000)))) else (if page < 17 then (if page < 16 then (0xf807483901900be05c02dc150093e105b82a01400990498243880fe07e03e41e20d006002b014009d04981e80e80400168093e41c20b804e8264127d58e060e403c81a80d2029e203c015809c04c024c12007403800c0052020e203e81800bc049810005a02be203901980c5049f102000c105f02f01700a0fe07e03a817c0bc05d82b81580938003c41dc0ec06802a7fc1e00be04981c005e011007f1018009e04c024c0bc04902000778810007f83e81d00e106002a414809c04981c008002def07582f81780bb049f883a016e0af0548293f41f20bb05c0290127c408003fc1ec0e405e02a412607eed07582f81780bb049f102000fd07c83dc1e80e405e024c0f9c407d02a814a09f04d7101f40c105e02a8127c08d5e0da06b03536c1abc1ac0d4f107382dc15a0a901474037681a80cc064cc056024c12008d9402a00e206701b80c0052024e2031408b1804c016006e02000f80640292e03700f806e03001780a8053fe0fa07c83841bc0be05bf503681960ad0488236d30270039e20ed05b82bc153fc08003f81f40ec06101d808003e01dfe07c038013809804981f80fa03c01b80c80480200047f03f01e20c004981ec08003bed07282e01600a90534b015806c01e00c005a023be03f010007d03d019407802dee05f02c015e0aa04766027012008d0450212f00f803f81f40f204901c00de3009802c015c07003701000640296007002000fa06102f016004001d8c02600b003801b808003e01d00cdf01f808003e81b00c205501e7e02000fa06c02a80f007602000f80778808003f81f40e206501e00e005a014bc03e010007d03c81840ae03801bdf01f808003e81d00c205b01e00eef80fc04001f40f405501e00778812e038819c07c03001780b73c17c0b005782a814d7e07f01fc0f2071037017807c037f107083781b80d80505f00fe07d03c817007803bfe07d03c813c09a03b01bdf81fc08003f81e80ae03e01b807e000fe07d03d01e40b804f01f00f006f0007903b01d00c205e02e0160070020f804c02000f207603a016007002000c8058029760a804001fc0f207101d80dc05e029,0x184417d4177e16b2166916101578151414d71480141013c6136312f2124011f711ae116510f410ab102d0fe30f990f5a0f280edf0ea00e640e000ddd0d790d150cbf0c760c510c150b980ae70a840a3b09e40980093708ee088a081907a8073706d3065605d8056704f60492042e03e50374032b02d4027f020e01910114007d0000) else (0xe202b814009f0498243b01760af05682a40592805400e0060029013004400bf80e005e028013a093bc02000fa07902b80e006e019b003fc1f80be04f824c11c08003e01e4040019008f101e20af054824c123e20e505b82bc153c407883b01d00d005e02c01520930445e02300f805b82000f205801c00dc04001900470032012607902c8067880f807882f01520990498246f811c07e02ec13808003e817007803b012808003bc4070827c12608ee203f41f20f1054824ff81c00ce05f02b813e0930487101f20f105602a414009d049c041f20f106e8330127e20e607202f81760b0057829812602ee2037813e093047007b8817c07e02b812607f03a01c40cc03c0177101fe0e705c02981277c07e02000fe07d03a01b007803bc680ae04980bba01c0c1cc06ae203fc1d60ad049f030bf03c81e008003f81e80d406701f00df880ff07202f015e0a9049f101ec0af054824f981c80bb05582a014a093e205e02580ff07c03c41dc0ec07402b012609003b01d00c803c01c00c0052010e203fc1e20c105c02b406ff00f707582f81760ad049cb009a03c01800b40540248083d41e20c105f02f01760ae056024fc81e20e607002f01760b705802a414809303000bbc41d60bb05802b41497804001fc0f207403400e006f820be05c02c013e09d0206c02e014009904b0253a01bb40e206f03200be000ff07903c41c80de06802f81600a20385e01f008003c81d00e206102480e2f008003c81d00e204901c0067c81e20ef07202bc1456007001f40e206102c014004001de0a0f2bc02000fa07903b01a0071d58e0617004001c40d805002280c005f2805401a00ce030014804400fd58e0617c04001f40f2071034819007803bee06782f816e0af0548247d81e20ee073833c1920a68003fc1e20ec074038419e070e2024c1030007e03c41dc0ec07403841800bc05682a012609002000e006e024fc06602f015a09d04982478810007f03e41e20e407082e015c0ad04f024c12007d02000fb8810007c83c41c20ad054824c121c00cd05f02e015c09c030010005e01f8003c41ca0d005e02e01600ad049cb807c03701800bc0540290077e033017809d0498232000ff07883a01c80e1056824c122070,0x1964191a18d1186d182417c0171b16d116951617157f153614d2142d13f013a6134312df1295121811ce114310f91088105610240fe70f5a0f030ec60e700d700d190cc30c6c0bee0b4a0b010a9d0a4709fe09b2092708b60852080907980780072906a9064505b80562050c04a8048503ac0356028a0219019c012b00c7007e0000)) else (if page < 18 then (0x1c409701c40d603e01800bc053abc12606a03301934c833812606a033019009dc40bf03f81700af055029812609103f81e807c02e9601c40d603c01d80c005a024e807302f81760b805802bc1520a604980bbc41dc0be05d82bc15a0a60177101fa0eb057824f880f907382bc127f809303e01a80cc064f107503a4192093ae04981a80cc0640177883a016e0af04980b404be20ee07603a01920af04881c3fc1f60ea05f02f01700b705802bc15a0aa04980b80597e04001fc0fa06701f00ec06e02fafc128054024c0d0038018009801e00ad5c1c407f824c0e406a033013805e029012803c00dc0838812808c02b415009303e81740ac0380180098044011bc02000fa07903380e006e029f907282f016e0ad049eae06e02ec15a0930260072500a803c8194070030014809b7019a0bb0568274127ac0d0e1c40be02b413a09303e81e80e803c00e7101fe0e7054824ee807101bc093047007ae8071025c0ae049818007c030017808c02374013809300e6ae066024c099760ad04e824c12007d02e8158021f80f105f02f01760b005782a812608eba009e049807b880b005782b4152093048df8056024c0592c01e00ec06002d0120044017760ae050024c09802e00e7802ec1400930380130039b80bb04e824c11801cdc05d82b812609001700b401bc4078839815e0a9049eb1049815ae807102200ae049824006002200b804401800a0025f02580bb04001f40e806c01e00ec06002d006741078024c0e1abc12606a03301900ad7809702000fa07903380f807003701800bc0557c04001f40e806b01e00ec05b7805b82c01520a404001f40f203801b80a004f7809402dc15008003e81e40d003801b80c0052024fe04981f80d40660324e825807a01f00f007603001680900177e07f02000fe07d03b01b807c03bd5e1c40be024c0fa06c0308158079c405782a412609104400bb341760a004e824f901a80c8037014809c02400a0027102c011e050826412609103e81780ae03e00d5f010007d03c81ac07803b016cb00fa06b01e00ec06002d01246013005802b80dc05202000c80478817807c038013009303e81800ae038f907502f81780b705782b4127c407d02bc15a093,0x192918c51886182d17881724169a163715fa15bd1574153814ef1499143613851314129411ed112c10c8107f10260fc20f790edf0ea20e560dc90d970d650cf50c780c460bef0bbd0b590b030aad0a640a0109b7099208eb0853082107d5073d06d90641059c055304d5046403f1039a035e02ef025701f3018f011e00a0003d0000) else (if page < 19 then (0x2b010007d03c81c00d606902400ec06e03001780b40240110077102fc0ac04981e40ec03001780b0023abc38817e0bc03c418209303e81e40e4070035019005fc40bf05e415809303c81d806002f008f5635784b8126071035019007c03701800bc01dc409703c41820ac04981e406002f015003a580ac03e819407803001680ab88179056024c0f207501800bc05bc40bc02b815809303c81d80b1c407e824c0f37403880de04980bc02200fe203c41c80ad04980a3880f1072030012603101780476d1abc12607902c80675787102fc0fe04981fc0f407603200bf880ae03b00c005e029010007c032011e2030015c093048018404328054024c0d003801b80bc05bfe0c005f024c08002f008803f041580a104982000fe07903b01840be05001c00b003dfc0b7054824c0fc0790308167f81e40c205001b807c033f00e005c02a4140099049c6015c09e04e026012607903080dc05c0208c03f813c09c04c024c0fc07903080dc0412e05701c40ce03e01b80c005e02ae2038015c09e04981c40c0030e203f81f00f705f02c01260880147101fc0e0056028412609103c80b3880f0072030415a0a90498247880f006082a414209304802240f2070030817807c01f0070032a010007903b01d00d003801800a404c024e2030012605d00a8037e01900c005c024c080029004fc03a01c00d006483181880930488123a01b00d00648318189c407f02f015809303c81840a003e016007c023c405602a414209304481fc0f206102800b003e00ee2024c083abc2c009304001fc0f206102e0140041c407f83c41d40af056824c059c407e03e01e20c005782a41277809402dc10007903280e006e030014cb01f809303e01c40da06601e00c005a02a9702b807c03b01800bc04c011005dd004c024c031b00b704c824c1100189703fc1e00be057024c0e003e01800a804c011fe06c02dc12609003f00a401374038809303f018005e011007dd004982400218d025c0ae04981ac07c03b018009801dd00e06066e203fc1780af054824c1237809402a012608003c81d80e2038018009ae802dc12609103c81840b3d40e606482e015c0ab054824c123738127c4078833c15e0aa048ff83c019e0be04982380e001ebc04a016e08003c81d00ca03801b80c0053c407f83f4154093e203c41c80b0056824c051c40bc046015809804981e40b003801880b0052020,0x1b3a1a6f19f1193d18bf1825179a173616c51661163115d8158e152a14de145e13e01389132512c2121111ae1159110310780fed0f7c0f180ea70e360dd20d060c7c0c320bcf0b520b090a7109cc09a9092908c5086107e3075806e706b5066c05d40571050b04d90459043403dd035202f902890271022701c4013900fc00a50000) else (0x7102f012e07883a015809303e81e40e006a034819009004001f00e006e03001780a805000e,0x1270000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1217 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7230 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank) i else 0x100000000000000000010000000000000000004000000000000002010000000000000010000008000022010610000001014181850000004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7231 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7231 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7231 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7231 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7231 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7231 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7231 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7231 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7231 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7231 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7231 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7231 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7231 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7231 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7231 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7231 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7231 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7231 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7231 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 1, refAt (1216+i.val)<7231 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1217) : refAt i<7231 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7231, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1217) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7231, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1217
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2380058008e074e0023845981022002306590008c023c002306550008c03a40023096d0008c12f4002308130008c004400470023018cc1e54063308a3023f4008e0cb2002380478008e097e002381cb8008e12de0023832a8008e097a002381df8008e10260023829d8008e0a720023829b8008e002e002383e98008e0b320023848b8008e03f6002380f88008e114e002383048008e11fa002380b18008e02fe002383b28008e004601a4800bc0054002f0017018cc1964063304bf018cc0e0406330397018cc25b406330655018cc12f406330933018cc204c0633065b018cc14dc0633053b018cc14e40633090d018cc18cc06330639018cc18fc06330645018cc122406330769018cc14f40633064b018cc19e406330647018cc190406330691018cc18ec06330777018cc14c406330635018cc25ac063308bf018cc0c64084f087f0213c092c084f02470213c0c74084f09250213c231c084f07ed0213c048c084f049f0213c1504084f03b30213c11e4084f091d0213c11ec084f04770213c19fc084f079d0213c19740e610011800a800460022042780098109e06fe0427832c8109e011e0427825f8109e072e042784b78109e12da042782868109e0a16042782848109e0a1e0427805c8109e01ba042780f98109e0dfa042783328109e0c62042782b48109e0b32042783258109e0c8e042783208109e0c760427831a8109e0d1a04278213818de084a063780b781ec20b33065902ccc12fc0b33096d02ccc19540b3304bd02ccc0efc0b33081302ccc14f40b33053b02ccc14e40b33053702ccc1f4c0b33091702ccc229c0b33060902ccc23f40b3304ed02ccc222c0b330651032f415a60a1a05698285815a60a1205698332815a60c620569832c815a60caa05698074815a6097a056983ba815a60a7a05698411815a6070605698287815a609d60569803b815a60d1a05698369815a601b20569831a815a609aa0569831d815a6115a056982cc815a60c8205698326815a6024605698323815a60c9205698325815a60c86056984b2815a60c7a05698340815a60c6e0569843281a3a0577097d015dc0e5c05770979015dc25bc05770659015dc1954057700e9015dc25b405770933015dc204c057705e9015dc1b74057702bb02b4c02dc0ad300b902b4c00840ad305c702b4c1fac0ad308e1040a400860cb20021825f800860caa002181c8800860ef600218010815a2057706dd015dc005c05770979015dc1954057704bd015dc204c05770933015dc25b4057705e9015dc2084057703b1015dc0efc05770501015dc1bcc057703b9015dc19640577097d015dc023c057704bf015dc03a405770397015dc196c0577090d015dc18cc05770639015dc18fc05770645015dc1224057708a3015dc2054057705c7015dc1f0c05770157015dc0edc05770981015dc2284057708fd015dc23ec0577064b015dc191c05770661015dc1a44057702f9015dc1ddc05770531015dc26240577034b015dc0aec068d0981832c82606097e0981832a8260603de098180f8826060ef609818010815a2102b06dd040ac25e4102b0655040ac12f4102b0813040ac24cc102b096d040ac17a4102b0821040ac0ec4102b03bf040ac1404102b06f3040ac1964102b097d040ac023c102b04bf040ac0e5c102b096f040ac03a4102b07eb040ac0f14102b01d9040ac225c102b018b040ac260c102b0973040ac07c40f5d07eb849981fae0cb607eb832b81fae130a07eb822d81fae05aa095a836ec204c0dbb0979036ec0efc0dbb0655036ec12f40dbb0933036ec25b40dbb05e9036ec14040dbb06f3036ec19640dbb097d036ec023c0dbb04bf036ec0e5c0dbb096f036ec0e940dbb0657036ec24340dbb0633036ec18e40dbb053d036ec208c0dbb053b036ec00040dbb05c7036ec1fac0dbb0973036ec02e40dbb01f1036ec25d40dbb07af036ec1a440dbb044b036ec07740dbb0647036ec19bc0dbb064b036ec25940dbb03ef036ec086412450001832c80006011e0001825f80006074a0001832a8000601d2000183ba800060cae00018288800060706000181c88000600e20001825580006100a0001835f80006016e0001805c8000609a2000183bd8000610f6000182b4800061172000181bd80006000206dd800181b76001606dd849181b7607d206dc83f5c0e0c0fd7065503f5c19640fd7081303f5c25f40fd703b903f5c24cc0fd7096d03f5c17a40fd7097903f5c12f40fd7082103f5c0efc0fd7050103f5c1bcc0fd7097f03f5c0ec40fd7008f03f5c12fc0fd7039703f5c25bc0fd703a503f5c03a40fd7065b03f5c24340fd7063303f5c18e40fd705c703f5c26040fd701f303f5c260c0fd703af03f5c23840fd7098503f5c1a440fd7044b03f5c116c0fd7064703f5c192c0fd7098703f5c11440fd7036d03f5c1fac102b0525040ac14d4102b02c903f241fae060607eb81b681fae0cae07eb832d81fae05aa07eb829581fae126607eb82f481fae077207eb829e81fae0a7207eb828581fae0a1e07eb84c481fae0fd60815840a8262e0bee098b82ae8262e0bce093884c4c204c1313065b04c4c145c1313050d04c4c14541313050f04c4c0ed4131307db04c4c079c1313027d04c4c0f04059d098782808261e12da098784098261e0cb20987829e8261e10460987829d8261e0b66098783cc819ba130b065704c2c14ac130b093304c2c196c130b077704c2c14c4130b02b504c2c1584130b02db04c2c0dbc130b0957023e4260e0cae098382958260e1266098382f48260e07720983832c8260e0caa098380748260e072e098384098260e0cb6098384868260e0c660983831c8260e0c7e098383228260e09120983847e8260e0c96098383238260e0cc2098383488260e0eee098382988260e056a0983816d8260e06de098383f68260e1136098383f18260e0fb60983844b8260e0326098381a38260e05f208fa84c0c0ec41303093304c0c25b4130305e904c0c0ee41303065904c0c1954130300e904c0c12f41301) (ReplayFast.packedGroup 3 0x23829c8008e0a1a002382888008e0a6e002382878008e08fe002382298008e114e002382808008e1042002382988008e0be20023827a8008e0fa6002383258008e0c8e002383208008e0c760023831a8008e0d1a002383188008e0046004f80bb8013e0632004f839d8013e1156004f81c68013e0b3a004f82eb8013e0a82004f813e8013e0faa004f81e08013e0e0e004f80f28013e009e042782678109e0cda0427833d819aa06330933018cc114c0633065b018cc19540633050d018cc142c06330509018cc002c06330009018cc1024063308b5018cc199406330253018cc00d412490023823f8008e03e60023805c8008e0cb20023825f8008e10260023832d8008e0eca002380f08008e06fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23832c8008e01d20023803b8008e0eea002380478008e0022002380578008e01ba0023806c8008e09aa0023825f8008e01720023837e8008e03e6002380598008e09ce002382758008e09c2002381c08008e12da002381df8008e1266002384098008e0cb60023832b8008e121a002383198008e0c720023831f8008e0c8a002382448008e0a76) (ReplayFast.packedGroup 0 0x2381cb8008e12de0023832a8008e097a))))
def a0 : List (Nat × Nat) := [(0,0x71012607402c80e006002f01680a402200e), (8,0xe205e01e00ac04981e40ec03001780b402200f), (11,0x35707101e00ac04981e40cc05901780b402200f), (16,0x1c409604a006002f01680a402200f), (17,0x1c40bc03c015809303c81d80e006701800bc05a011), (349,0x38817e07882b012607903b00c005e011), (716,0xd5e1c40be05e01e009303c81d80cc02d), (1218,0xe203c41820a904981f80f2059), (1219,0x6af0e205f012607d03c81840b203c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758286801d60a220075829b801d60a1e007583bb801d60a62007582ce801d60bae007582a6801d60a82007582a5801d604fa007583f6801d60faa007581e0801d6009e007581f0801d61236007581ef801d602de00758381801d60e8e0075831a801d60cba007583b2801d60c76007581be801d60c8200758323801d60c96007583e9801d611fa007583b3801d60d9e007580d2801d6073e007581d1801d601ea0075817380f5a009f065b0027c14c4009f07770027c195c009f052b0027c0e94009f09330027c1cbc009f05ef0027c0acc009f03710027c1ce4009f086b01f8400d60cae00358295800d612da003581df800d612660035832d800d60a2200358229800d607ba00358230800d60b3a00358159800d60e7205d68015c008c005705c70015c0e5c0057096f0015c06e4005703a50015c19640057008f0015c12fc005706550015c03a40057096d0015c12f4005708130015c1dd4005705370015c14ec005705390015c2434005706330015c18e40057063f0015c1914005704890015c1da4005700350015c0274005704f10015c01140057047f0015c229c0057002b0027c2224009f06bf0027c228c0f990045825f80116013a0045827880116029a010a801ac195c006b0023001ac171c006b052b001ac06e4006b03a5001ac1964006b04bf001ac1954006b00e9001ac12f4006b0933001ac1dd4006b065b001ac2434006b0633001ac18e4006b050f001ac02e4006b01f1001ac1af4006b002b001ac1e54006b0599001ac192c006b0647001ac1904006b0691001ac18ec006b0777001ac14c4006b0635001ac246c006b0911001ac17bc006b02b3001ac1d24006b0925001ac1584006b049f03a8400ae0cae002b8295800ae1266002b8229800ae07ba002b83bb800ae0bde002b83a4800ae07ee002b824f81022004706590011c12fc0047096d0011c204c004705370011c14ec004705390011c2434004706330011c18e40047063f0011c1914004704890011c1da4004704ab0011c055c0047014f0011c056c0047047f0011c229c004707cd0011c222c004701f10444400460cb20011832a8004601d2001181cb80046097a001184bc8004612de001184be800460576001180088008e0012002381c88008e00e20023838e8008e037200008004c008c001300110004c19640013008f0004c12fc001303970004c25bc001303a50004c25b4001306550004c12f4001303bf0004c204c001307750004c195c001305370004c14ec001305390004c2434001306330004c18e40013063f0004c1914001304890004c1da4001303830004c171c001300090015c11fc005708a70015c1404005708210015c245c005706f30015c11840057097f0015c1f34005704b30015c05d4005709730015c07c4005706bd0015c079c005704d10015c07740057066b0015c19b40057067b0015c21dc005703f70015c086412450009832b800260b8e0009829580026004600098008800260cb20009804780026097e000981cb8002612de000981d2800260caa000980748002612da0009825e80026077e00098499800261026000983ba800260a6e0009829d800260a7200098486800260c660009831c800260c7e00098322800260912000983b4800260a7a000981c1800260a1e0009830480026006a000981c780026094e000980698002600ea000980228002601560009838480026030e000980c48002611da0009847e8002611360009833c800260a02000984108002602de00098325800260de6000981d880026033600098323800260cc200098320800260d220009831d800260c6a00098346800260c6200098004800ae013a002b80f8800ae0d7a002b80f3800ae03c2002b8268800ae09fe002b80ee800ae074e002b832e800ae0dca002b83ae800ae0f36002b833f800ae05ee002b818b8157a001305c70004c0e040013050d0004c142c001305090004c0e34001304b10004c09d4001306650004c0dec001300090015c1d94005700a3001540116077e0045832a80116097a00458409801160c120045832b801160b8e004582958011612da00458499801160cb60045832c80116121a00458319801160c720045831f801160a720045828b801160a2600458286801160a220045828780116016a0045805c8011603e600458027801160216004582cc801160de6004580e080116071a0045825a801160c96004583308011607620045813a801160c8e004583b68011606f60045810c801160c82004583bb801160a62004582ce801160c7600458162801160bae0045831a801160a7e004582a080116124a004583748011604fa00458022804560faa011581c58045606ae02d8801ac0efc006b0655001ac12f4006b0813001ac1824006b0023001ac0044006b0659001ac023c006b04bf001ac03a4006b0397001ac25b4006b0933001ac1dd4006b065b001ac195c006b090d001ac18cc006b0639001ac1434006b0511001ac143c006b00af001ac02cc006b00b9001ac0374006b01f3001ac1bf4006b00d9001ac1664006b064b001ac191c006b0641001ac1a44006b063b001ac14c4006b0635001ac042c006b038d001ac1294006b059d001ac175c006b0541001ac09f4006b07d5001ac00d4022b03c1008ac0024022b0703008ac24a40ec900358287800d60d1a00358318800d607020035832a800d60a1a00358285800d60a120035828a800d61156003581be800d6001600358332800d60f7a0035801a804560e8209248085c12fc021708f70085c02740217016f04764013e097e004f825b8013e0a02004f847b823b2004700110011c19640047008f0011c12fc004703970011c25bc004706550011c03a4004704bd0011c0efc004708130011c1dd4004703830011c0ebc004704eb0011c01dc004700af0011c06b4004700b90011c0374004706fd0011c0364004704d50011c008c009f014d0027c0614009f01c10027c068c009f06c90027c12dc009f010b0027c0454009f039b0027c1264009f08b90027c1b540989) (ReplayFast.packedGroup 3 0x2b8079800ae0372002b8011800ae0b8e002b8015800d6071a00358259800d6006a004f80a68013e0156004f83bb8013e0a62004f82ce8013e00ea004f82eb8013e03e2004f82a08013e04fa004f83f68013e0faa004f80278034e078200d381f08034e02de01e68055c195c0157052b0055c19640157008f0055c1954015700e90055c0e5c015709330055c2434015706330055c18e40157053d0055c14ec015705390055c14dc015706910055c11540157076d0055c191c0157065d0055c0e3c0157064b0055c1f4c015705990055c1d9c015701f302bd401d6006a0075832c801d6011e0075825f801d6072e007584b6801d6077e00758409801d60cb60075832b801d60a7a0075829d801d60a72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b001ac2084006b0459001ac11fc006b03e1001ac1ddc006b0529001ac14c4006b072f001ac17bc006b03fb001ac048c006b047b001ac1584006b0371001ac0acc006b0487001ac1e040b8d002b81cb800ae12de002b832c800ae011e002b825f800ae12da002b81df800ae1026002b832d800ae0cae002b8286800ae0a22002b8287800ae0762) (ReplayFast.packedGroup 1 0x15c0e5c0057096d0015c1954005704bd0015c24cc005708130015c196c005706590015c195c0057096f0015c0e940057))))
def a1 : List (Nat × Nat) := [(4,0xe205e01e00ac04981e40ec03001780b4050011), (8,0x1c40bf02b012607903b00c005e011), (17,0xe203c012607903480c005a029), (21,0x7102f00f0056024c0f207601800bc05a010), (34,0x9603f015809303c81c40d203b01800b4054024), (58,0x1c409603c01820ac054829012607903301900b204801800bc05a010), (133,0x9603f015809303881980c803b01800b4054024)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64b000cc1f4c00330075000cc25bc003306f3000cc02ac003301f1000cc07cc00330973000cc25d4003308a3000cc25ec0033001b000cc006401a708890069c12ac01a704b10069c1b5c02bd00ab848d802ae0c6a00ab831d802ae0c8200ab8323802ae0c9600ab81ef802ae0cb600ab8298802ae0cae00ab8294802ae0eee00ab8499802ae12da00ab82f4802ae0a0200ab81dc802ae0cb200ab825f802ae102600ab8450802ae130e00ab84bd802ae07b600ab80ab802ae0ac200ab815a8171a00eb008f003ac12fc00eb00e9003ac0e5c00eb01cd003ac073c00eb01fd003ac25cc00eb08a1003ac1d7400eb0077003ac13d40159005f83bb8017e1266005f832b8017e0a52005f832d8017e0a62005f839a8017e0716005f84b68017e0bd2005f82808017e0caa005f825e8017e1026005f83ba8017e0cb2005f802f801d6079600758125801d6048e00758128801d6078e007581e4801d607b600758091801d6093e00758096801d612de00758361801d6038e007580fe8219a00bf0777002fc24cc00bf0657002fc14a400bf065b002fc14c400bf0735002fc25b400bf05e9002fc140400bf0655002fc12f400bf0775002fc196400bf0511002fc180400bf025f002fc095400bf024d002fc096c00bf083b002fc0ffc00bf0417002fc0f9c00bf059d002fc048c00bf049f002fc0e3400bf06c304b740116123600458126822fa003b0933000ec25b4003b0011000ec00ac003b05e9000ec1404003b0659000ec023c003b04bf000ec1954003b00e9000ec0e5c003b04bd000ec0efc003b0813000ec1dd4003b065b000ec195c003b0539000ec145c003b0513000ec1444003b0383000ec2084003b01cb000ec0734003b01cf000ec0744003b01d3000ec07f4003b095d000ec25cc003b08a1000ec14ac003b0045000ec1ddc003b0531000ec1cd4003b0975000ec0ad4003b037f000ec0b6c003b036f000ec20ec003b07ed000ec1674003b0543000ec0e34003b06e9000ec1b0c003b009d000ec027c003b02c5000ec1244003b049b000ec0e3c003b077d000ec0364003b0497000ec013c003b001d002fc1b4400bf03cd002fc0934081d005d826b8017609aa07a48027c195c009f052b0027c1ddc009f09330027c196c009f05310027c0ad4009f02db0027c0dbc009f05610027c1cd4009f038b0027c25b4009f05e90027c1404009f06550027c12f4009f08130027c1964009f005f0027c0174009f05f30027c0764009f01df0027c2614009f0785023e401160cae00458295801160722004584998011612da004582f4801160cb20045832a8011601d2004581cb80116097a004581df801161026004583ba801160cb600458486801160c660045831c801160d22004581e9801160c8e0045815b801160c960045847e8011600ee0045847080116015e004583be8011601b20045822d8011606fe004582278011605aa0045801a801160066004581f78011610d20045810a801160a4a004582ef8011606520272801ac144c006b0515001ac15d40829002b832c800ae097e002b832a800ae01d2002b84b6800ae097a002b8499800ae1026002b8486800ae0c66002b831c800ae0a1a002b8285800ae0a12002b8015800d6038a003580eb800d60396003580e6800d6039e003580fe800d612e20035801a80116008a004f84ae8013e009e00758348801d60ad60075822c801d60c8e007583a1801d60f2a0075839b801d611fa064a8027c1964009f008f0027c12fc009f06550027c03a4009f03970027c25b4009f04bd0027c0efc009f08130027c196c009f06570027c1434009f05110027c143c009f05310027c013c00eb0743003ac1e5400eb010b003ac0e3400eb059d003ac175c00eb0541003ac09f400eb07d5003ac0f0400eb0703003ac23b400eb0929003ac05fc034d004f83bb8013e0cae004f82958013e1266004f832d8013e0caa004f81ee8013e0e92004f83828013e0ec2004f82048013e0716004f81268013e07ee004f83d181062008b01cb0022c0734008b01cf0022c07f4008b09710022c00d4008b01c50022c1954008b04bd0022c24cc008b065b0022c195c008b00230022c171c008b052b0022c013c008b07770022c011400eb03dd003ac1d2400eb0705003ac1d8400eb0409003ac0e2c00eb024d003ac0fdc00eb07a3020c401160cb600458298801160cae004582958011603fa004580e6801160cb20045804780116097e004581cb8011612da004581df80116102600458286801160a22004582878011602b200458022801d6071a007582ce801d60bae007582a0801d604fa007583ea801d6078200758381801d607c200758231801d6056607388027c1964009f04bf0027c25b4009f09330027c204c009f090d0027c18cc009f06390027c1434009f050b0027c1424009f06910027c15ac009f04590027c191c009f07430027c0534009f08a10027c23f40c950035832c800d6097e003584b6800d6126600358409800d6121a00358319800d60c7200358286800d60a1600358284800d6009e00358011800d60b8e0035801a801d60d22007582b5801d608b200758323801d60e86007580a6801d611420075847e8192a009f06590027c12fc009f06550027c03a4009f096d0027c12f4009f09330027c204c009f090d0027c18cc009f06390027c1434009f050b0027c1424009f095d0027c00d4009f06910027c15ac009f04590027c191c009f07430027c1e54009f07370027c23f40c950035832b800d60a56003581d2800d612660035832d800d60eee00358298800d6006a004f81ee8013e0bde004f81598013e07ee004f82b08013e02460476801ac196c006b0531001ac0e94006b0659001ac023c006b04bf001ac1954006b00e9001ac0e5c006b096d001ac0efc006b0813001ac195c006b050d001ac1444006b050f001ac1d0c006b0795001ac042c006b038d001ac1674006b0075001ac175c006b0125001ac1504006b027d001ac1f54006b03c1001ac1c0c006b03e1001ac17bc07f5) (ReplayFast.packedGroup 3 0x25b0027c0dbc009f083b0027c1fb4009f059d0027c1504009f05430027c1f8c009f07db0027c0e34009f02650027c1ba4009f03470027c0b14009f03050027c0e3c009f00ab0027c0734009f01cf0027c0744009f01d30027c0274009f09750027c013c01b100ab832a802ae097a00ab81df802ae102600ab84b7802ae0de600ab843580fc200330397000cc004400330659000cc12fc0033002b000cc017c0033001d000cc0ec400330933000cc25b4003305e9000cc1404003303b9000cc023c00330655000cc03a4003304bd000cc0efc00330813000cc14f40033053b000cc14e400330383000cc14dc0033091b000cc0f7c003303cd000cc18d40033065d000cc18ec00330641000cc191c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x96d000cc00440033002b000cc17a400330501000cc0ee400330659000cc023c003304bf000cc1954003300e9000cc0e5c003304bd000cc0efc00330775000cc196c00330657000cc14e400330517000cc144c00330511000cc14240033050f000cc1ddc00330529000cc14c400330735000cc017c003300190027c1804009f02b90027c097c009f) (ReplayFast.packedGroup 0 0xcc0074003303b1000cc24cc0033))))
def a2 : List (Nat × Nat) := [(12,0x38817e06082b012607903b00c005e02d), (14,0x38817e056024c0f207603400c005e02d), (21,0x3880f0056024c0f207601800bc05a010), (26,0x7f833c1800be049823808001e), (34,0xba00c1050824c03c010), (46,0x16007002000fa06102b808003a017), (47,0x7101e20c105702b012607903b00f003c010), (58,0x75638185e415808003e81d00d203b01b80c005e02d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50f00c4c175c0313054500c4c1674031303af00c4c178c0313038d00c4c0a0c0313094100c4c05740313018900efc06e403bf046500efc077c048f00ad0123c02dc048f01cf0123c0214048f01bf0123c0e94123d01df81dc8077e076e01df80c68077e068e01df817c811d20373018b044b40626121a01898319806260c720189831f8062611360189847e80626022a0189832581982030f065500c3c12f4030f03bf00c3c204c030f03ad00c3c25a4030f039100c3c01c40e1d015f82808057e0caa015f825e8057e077e015f84098057e0a7a015f84118057e0a76015f809b8057e0266015f83378057e02be018780fe8061e037e018780918061e0b66018784928061e0c960187831a8061e0c8e01878320818ea02bf065900afc076402bf050100afc130c02bf096d00afc204c02bf065b00afc14e402bf053700afc1e3402bf01e700afc03ec02bf012d00afc049c02bf067d046a4045607720115832c804560caa0115807480456102601158486804560c660115831c804560c7e011583228045609120115844b8045611c2011580c980456076e011580c58045611f60115817c80d1a015703970055c0f8c015703fd0055c2584083d0019832b800660a52001983bb800660cb60019829980066072e001984b6800660caa0019825e80066077e001984998006610260019829e800660a2e00198289800660a2200198287800660e5e0019839380066055a0019816e800660ac2001981c58006604aa0019812680066003200ab800e802ae0b8e00ab8038802ae00ea00ab82ce802ae071a00ab828e802ae015601158420804560bd20115828080456128201158069804560762011580ae804560a8a011582f0804560faa011581418045601e6011581a3804560aa2011582a780b1201e709330079c25b401e705e90079c196401e706550079c0bf401e703050079c0c0401e7045f0079c119401e7078b022e4034e0cae00d382948034e0eee00d3832d8034e0a2e00d382898034e0a8600d3841f8034e0b5202c48055c25b4015706550055c12f4015703bf0055c204c015703f70055c11dc015704090055c11fc015704190055c048c0157049f0055c14040157003303c1401d60cae00758294801d60eee007584b6801d60caa0075825e801d6077e00758409801d60a720075828b801d60a26007581dd801d60bae0075829f801d60b5200758162801d60dd2007581b7801d607ee0075823b801d608120075820c801d602460075824f801d600660782800ec196c003b0533000ec24cc003b0777000ec195c003b0529000ec0ab4003b02dd000ec0e54003b096d000ec0efc003b0511000ec0e44003b0519000ec1674003b05d7000ec151c003b054b000ec09cc003b023302cf400660cb600198299800661266001983bb800660cae0019829480066055a0019816e80066072a001982888006607720019800c800760722001d84a2800760a32001d82f2800760b3a001d8139800760a96001d81198167a0033065b000cc14cc00330933000cc1ddc00330657000cc14a4003302ad000cc0b740033024d000cc1c9c00330659000cc1954003300e9000cc25b400330775000cc171c00330071000cc056c00330019000ec12dc003b0501000ec1cb4003b03fb000ec00cc08390019832a80066097a001982e38006600e20019840980066077e001983878006602b6001983bb800660cae00198294800660cb60019829980066126600198156800660ac2001984b6800660e5e001981dc8006606f20019842680066072e0019816e80066049a001984a580066072a0019832c8006601d200198486800660c660019831c800660c7e001983228006609120019829d800660a2e00198289800660a22001980e0800661282001980eb80066039e001981c6800660b360019847f800660b3a001982eb800660a7e001982a5800660b520019814580066050e00198162800660726001983df80066046e001981168006606ba001981ad80066129a00198178823ea002309330008c204c0023065b0008c1964002306570008c195400230011000cc0064003b042b000ec0f3c003b0777000ec14a4003b0531000ec1cbc003b001d003ac10cc00eb00750055c1584015703710055c0acc015704390055c1e040b8d0075800e801d608660075829b801d60a760075829c801d611760075831d801d60c8200758323801d60c96007583e9801d60a7a0075821a801d60cba0075832d801d6126600758215801d60a620075832b801d60a52007583bb801d612da0075821b801d60a020075832c801d609860075832a801d601d2007581cb801d6097a007581df801d6102600758218801d6009e00758382801d610f2007582e3801d6080200758038801d602b600758387801d6025a00758410801d60ece007580e7801d603fa00758056801d601ca01e48027c25b4009f04370027c1404009f09330027c10ac009f06550027c12f4009f03bf0027c204c009f038b0027c0954009f024d0027c096c009f04010027c0fac009f05d90027c127c009f012303c1400761266001d8215800760cb6001d8298800760cae001d8294800760eee001d8397800760e6a001d81b78007606ea0946800cc004400330659000cc1954003300e9000cc0e5c0033096d000cc24cc00330813000cc196c00330657000cc243400330633000cc18e40033053d000cc208c0033053b000cc14e400330511000cc14dc00330515000cc12fc0033008f000cc00ac003305e9000cc14040033001d000cc0064009f06910027c1154009f03d30027c191c009f065d0027c192c009f07d30027c01d4009f096f0027c0e94009f05ef0027c0fbc009f01230027c2594009f04510027c19bc009f01dd0027c013c0157004b0055c1014015705350055c170c015705bb0055c08f4015703a70055c11340157037d0055c0794015701770055c07c40ec9004b80ee8012e0b7a004b8025802ae03ee05f28027c24cc009f08130027c1964009f038b0027c095c009f04050027c127c0e45) (ReplayFast.packedGroup 3 0x39300efc0c9c03bf051100efc167403bf05a100efc0e3c03bf05eb00efc140403bf065900efc130c03bf065500efc03a403bf04bd00efc076c03bf01b900efc261403bf01bf00efc073c03bf01fd00efc15ec03bf04f700f3406260cae01898294806260eee018981cb80626077e0189829c806260a2e0189828980626031201df829f8077e0b5201df837480b120313065b00c4c00440313053300c4c25b4031303bf00c4c0e5c031300d300c4c1784031307d500c4c0e4c0313065500c4c171c0313007100c4c204c0313065700c4c14a40313077700c4c24cc031302db00c4c15840313037900c4c061c031305eb00c4c14040313001900c4c1964031300e900c4c12f40313053d00c4c14440313))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24781df8091e1026024781f18091e130a024780df8091e0386024780e78091e004e024782bd8091e0746024781db80d1a03bf065b00efc004403bf053300efc0e5403bf018900efc146403bf081300efc0efc03bf096d00efc195c03bf052900efc1ddc03bf093300efc0b6c03bf056100efc0de403bf039100efc240c03bf033100efc0a2c03bf) (ReplayFast.packedGroup 0 0x91e07720247832c8091e0caa024780748091e097a))))
def a3 : List (Nat × Nat) := [(8,0xe205f815809303c81d806002f), (12,0x1c406082b412609103c81d806002f), (14,0x7101820ad054824c122079), (37,0x8003e81d00b603e01e00ec05401d), (39,0x1c4056028412609103c81d80c202c), (58,0x7102020f5070030415c0a804f027013009303c81d80e0020), (85,0xe203f813c09804982400fc07601800bc052020), (105,0xe203e01d60c105702b4150093), (121,0xe203f81e20d104982440f2048), (138,0x38817e07f03c41d80e806482c012607f03e81d80c802f), (175,0x7101b80ad04c024c0fe07d03c81d80c205f), (195,0x1c407882b412607903b019406002f), (196,0x7102fc0fe06082c015009303c81d806002f), (220,0x2fc0fe04001fc0fa07603580f807602f), (239,0x7102fc0fe06082c012607903b01ac06002f), (291,0x1c407f03c41d80e806082c015209304801f80f207603a00c005e02a0130080018008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39100efc146403bf05ff00efc0a9c03bf08cd00efc167403bf02dd00efc151403bf03bb00efc151c03bf05a100efc152c03bf038b00efc0eb403bf027300efc0e3c03bf02c300efc167c03bf028b00efc0dec03bf037d00efc0e4c03bf02cd00efc074c03bf03dd00efc091c03bf07e900efc02cc005d01d381bd8074e078a01d3832c8074e0caa01d380748074e072e01d384b68074e121a01d383198074e0c7201d3831f8074e0c8a01d382448074e030a01d380e98077e129a01df80578077e0efa01df82bd8077e11fa01df847d8077e076e01df83258077e06c201df83238077e063a01df83208077e0c7601df831a8077e123601df800a822fa03a7037b00e9c196403a7065500e9c03a403a704bd00e9c0efc03a7081300e9c1dd403a7090d00e9c18cc03a7063900e9c18fc03a700b300e9c037403a701cf00e9c036403a701bf00e9c1bcc03a701c100e9c181c03a7014d00e9c229403a7064b00e9c191c03a7066100e9c190403a7021900e9c18ec03a7063500e9c246c03a7092500e9c00bc03a70123048e406160cb20185832a8061601d2018581cb806161026018580bf80616015a018580598061603e60185806f8061609860720806fc0f8401bf047b006fc045c004d0093832a8024e0cae009382948024e1082009384268024e0032009383bb8024e0cb2009380748024e12da0093825e8024e077e009384098024e0cb60093829e8024e0a22009382878024e0b8e009380388024e0e1e009380498037e0bae00df82a28037e0b3a00df81d78037e071a00df806f8061602b6018584a08061601060185828080616016e0185847f823b201bf0655006fc12f401bf05c7006fc204c01bf03bf006fc01c401bf070f006fc25b401bf0659006fc14dc01bf053b006fc14e401bf090d006fc18cc01bf0639006fc18fc01bf0645006fc122401bf0769006fc11fc01bf08a7006fc140401bf07cd006fc025403a50093832a8024e097a009382e38024e1026009381df8024e00e2009383878024e0cae009382948024e10820093800c8024e0eee0093832d8024e0a66009381ca8024e072e009384b68024e0cb20093829b8024e0a760093829c8024e121a009383198024e0c720093831f8024e0c8a009382448024e0ed20093828b8024e0a26009382888024e07060093829f8024e0a3a009382f28024e0b52009382ce8024e058a009381dd8024e03a6009381c98024e0952009380728024e01be009380718024e012a00938049806160faa018581ab8061606be0185830a806160c5e018580c28077e07ba01df823f8077e114e01df83e68077e11b201df80a78077e039601df80fe8077e10f601df840e8077e03ca01df80f38077e0db201df807d81c42030b065500c2c12f4030b05c700c2c204c030b03bf00c2c01c4030b070f00c2c195c030b052900c2c1ddc030b065900c2c03a4030b077500c2c145c030b050d00c2c142c030b051100c2c1424030b051500c2c143c030b015b00c2c1c5c030b094100c2c0624030b04b500c2c12b4030b049500c2c1a1c030b066500c2c1a6c030b063100c2c1aa4030b068d00c2c187c030b063500c2c1ac4030b063b00c2c1ad4030b064100c2c188c030b064700c2c189c030b064b00c2c18ac030b08fd00c2c1a8c030b0185034c4074e0caa01d3825e8074e0b8e01d384098074e077e01d380388074e0e1e01d3832c8074e01d201d381cb8074e12da01d3829b8074e0a7601d3829c8074e121a01d383198074e0c7201d3831f8074e0c8a01d382448074e0ed201d3829e8074e03a601df82418077e0ca201df823f8077e0cbe01df80ad8077e105e01df80e08077e039e00ac80e9c195403a704bd00e9c171c03a7081300e9c0efc03a7007100e9c1c3c03a7065900e9c03a403a7039700e9c25b403a7077500e9c14dc03a7053b00e9c14e403a7090d00e9c18cc03a7063900e9c18fc03a7064500e9c122403a7076900e9c130c03a701d300efc02b403bf00b500efc02dc03bf00dd00efc073c03bf01f300efc036403bf091300efc236403bf060700efc0f7403bf042500efc229c03bf07cd00efc245c03bf01db00efc236c03c901d3832c8074e098601d3832a8074e097a01d382e38074e102601d381df8074e00e201d383878074e01d201d381cb8074e0eea01d384868074e0c6601d3831c8074e0c7e01d383228074e091201d382898074e0a2a01d380ef8074e038201d3838b8074e128201d380c48074e039e01d380e88074e03a6027d824a809f60efa027d8402809f606fe027d8123809f6030a027d80bf809f611fa027d847d809f611ba027d83aa809f60aea041a8123c248407b901df832c8077e098601df832a8077e00e201df80748077e072e01df84b68077e102601df829b8077e0a7601df829c8077e121a01df83198077e0c7201df831f8077e0c8a01df82448077e0ed201df80ad8077e029e01df81ee8077e114e01df83e68077e124201df80ed8077e09ee01df80f98079a031303bf00c4c0704031301cb037b404560cae01158294804560eee0115832d8045600220115829980456072e011584b680456077e0115829c804560a2e01158289804560a220115808a80626054e01898069806260bc2018983ea8062604fe018982ce806260bae0189829f806260b520189837480b12022b0011008ac0064022b0657008ac14a4022b0777008ac196c022b0533008ac0e54022b0659008ac1954022b00e9008ac25b4022b03bf008ac24cc022b0813008ac2434022b0633008ac18e4022b063f008ac1914022b0489008ac142c022b0511008ac1424022b02dd008ac1584022b02db008ac0e2c022b0379008ac17ac022b03b9008ac1404022b0187008ac0624022b0391008ac1464022b0903008ac1674022b0331008ac0c9c022b05a1008ac167c022b028b008ac09cc022b038f008ac0df4022b0393008ac0dec022b01df008ac091c022b0897008ac2384022b0193008ac045404fb03b7013ec23ec04fb021b013ec0d1c04fb0253013ec0bd40be9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1df841b8077e0f9e01df84868077e0c6601df831c8077e0d2201df83238077e0c9601df84b68077e08b201df82808077e0cb201df82618077e0caa01df80748077e072e01df825e8077e077e01df84098077e0eea01df806e8077e039e01df80f98077e01b201df80df8077e0de601df81d28077e130e01df82258077e08a201df810c8077e060601df81f78077e068e01df849c8077e100e01df80198077e076e01df81a08077e067e01df81768077e05de01df842c81052022b065b008ac0044022b0533008ac0e54022b0659008ac1954022b00e9008ac0e5c022b0933008ac195c022b053d008ac1444022b050f008ac1ddc022b0529008ac0064022b011500efc213403bf084100efc024c03bf) (ReplayFast.packedGroup 2 0x13ec243404fb0633013ec18e404fb0933013ec1a4404fb0647013ec192c04fb0659013ec1ed404fb0963022d4077e126601df82298077e055601df81c88077e120601df81938077e0a2e01df832d8077e0a6601df82888077e0cae01df82958077e0a3201df82938077e0b4201df81c78077e04e601df82f38077e0662))))
def a4 : List (Nat × Nat) := [(73,0x3880ff06082b415009303c81d806002f), (111,0x4401f80e004982400f80710180080018008), (138,0xe205f818209303c81d806002f), (194,0x7101f80e004982400e807103580c005e02a0130080018008), (196,0x2a010007903b01d00d003801800a404c008), (233,0x1c407f83e81ec0e005f02a412609004481e40ec074038819006002f015009804000c), (239,0x38812f06002b415209303c81d80e002f), (291,0x9703fc1e00be057024c12007001f00c0054026), (318,0x38817e07f03f01e20c004981d80c802f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b780d380ade0ee602b7822d80ade109a02b783a280ade119a02b782e380ade00e2076e8141c0374050703b90141c14dc0507053b0141c14e40507090d0141c18cc050706390141c24cc050701150141c1a44050706470141c192c050707d30141c25b4050704590141c1404050706590141c130c0507053d0141c11540507065d0141c196c050700110141c14cc050706550141c03a4050704bd0141c0efc050708130141c195c050708230141c145c050705110141c1d9c05070283015bc07ec056f01f7015bc07f4056f01bf015bc1bcc056f01c1015bc0e94056f044b015bc0ec4056f015b015bc0534056f05c7015bc23f4056f052b015bc1464056f03b3015bc0254056f01db015bc0584056f0527015bc17cc056f06cf015bc0694056f05d7015bc1534056f04df015bc0e8c056f02e3015bc19bc056f0219015bc259407dd0283829e80a0e12660283808a80a0e08aa0283832e80a0e01ba0283829b80a0e0a760283829c80a0e121a0283831980a0e0c720283834880a0e0c8e0283832580a0e0fa6028383b380a0e0cb20283840980a0e0caa0283825e80a0e12da0283822c80a0e050602b7828080ade098602b7832d80ade002202b7829980ade072a02b7807480ade072e02b781df80ade0cae02b7828780ade0e4202b7840d80ade12ee02b783ae80ade038202b781d780ade11c202b784a680ade03ae02b7822d80ade072602b783b180ade05aa02b7842680ade12b602b7822680ade0a8a02b781e980ade043e07568141c1404050704c30141c0efc050701cf0141c07cc050701c10141c1824103500dd829b803760a7600dd829c80376121a00dd8319803760c7200dd849980376022a00dd8348803760c8e00dd8325803760fa600dd84b68037608b200dd8280803760cb200dd8261803760a7a00dd822a803760cba00dd821080376002200dd81ca803760caa00dd807480376072e00dd825e80376077e00dd8409803760eea00dd832d803760cae00dd841180376070600dd822980376030e00dd813e80376050600dd816a803760b8e00dd803880376056e00dd81e98037612b600dd815c8037601ba02bb80e780aee03e602bb806c80aee11b202bb830380aee11fa02bb804a80aee03b602bb838680aee03ca02bb830280aee09ba02bb8337819f205730071015cc1404057304c3015cc03a405730397015cc12f405730805015cc249c057300e5015cc02540573075d015cc23640573014f015cc072c057301fd015cc20740573087b015cc0794057301e7015cc1b64057300fb038840ade050602b782e380ade002202b784b680ade022a02b7849980ade08a602b780c380ade04fa02b7842680ade0a6e02b7829d80ade0a7202b7848680ade0c6602b7831c80ade0d2202b7832380ade0c9602b783e980ade0a7a02b7822a80ade0cba02b7832d80ade0a6602b781ca80ade0cb202b7832a80ade01d202b7815880ade056e02b981bf80ae6057202bb840280aee072602bb804a80aee0cce02bb833980aee0a3a05ca815cc24cc05730453015cc243405730633015cc18e405730691015cc191c0573064b015cc25b405730459015cc140405730659015cc130c05730655015cc12f4057303bf015cc204c057301cf015cc07cc057301bf015cc1bcc057301c1015cc236405730987015cc112c057303b1015cc23f405730451015cc0c1405730771015cc0db4057303b501a140ade0caa02b7814180ade0b8e02b7803880ade121a02b7831980ade0c7202b7849980ade022a02b7834880ade0c8e02b7832580ade12da02b7822c80ade0a0202b7832c80ade098602b7807480ade097a02b781df80ade102602b783ba80ade0cae02b7815b80ae601ba02b980e780ae603e602b9806c80ae6037e02b981d280ae6130e02b982f780ae608a202b981f780ae610ca02b9801981052056f0655015bc0a0c056f05c7015bc01c4056f0011015bc25b4056f0115015bc24cc056f0453015bc061c056f027d015bc2134056f0657015bc196c056f02d5015bc14dc056f053b015bc14e4056f090d015bc18cc056f0639015bc1a44056f0647015bc192c056f07d3015bc1164056f0501015bc14f4056f0455015bc1974056f0533015bc0e54056f0659015bc03a4056f0397015bc12f4056f03bf015bc204c056f0775015bc0acc056f0521015bc14b4056f03ef015bc0adc05730667015cc1d7405730673015cc053c057305cb015cc1c5c05730393015cc00cc0573077d015cc00d4089d02b7832a80ade00e202b7832b80ade0cb602b7816a80ade12da02b7849980ade08b202b7828080ade0cb202b7826180ade01d202b781cb80ade097a02b7840980ade0eea02b7804a80ade03b602b783be80ade0f8602b7822780ade09ee02b7801a80ade03ce02b7801980ade03ea00d88159c24cc056704530159c0ac4056706550159c01c40567084d0159c195c0567065b0159c0b54056705370159c14ec056705390159c2434056706330159c18e4056706910159c191c0567064b0159c1f4c0567053d0159c11540567065d0159c1964056700e90159c0e5c0567050d0159c143c056702b3015bc1514056f0673015bc17dc056f0855015bc178c056f0667015bc154c056f0095015bc1df4056f044f015bc0bf4056f0347015bc0bcc056f0333037540ace126602b3822980ace056202b3832a80ace00e202b3832d80ace0a6602b381ca80ace0cb202b3807480ace072e02b3828e80ace066202b382f280ace0b9602b381c980ace0efa02b383e180ace089e02b381db80ace05fa03468141c25b4050701150141c24cc050704530141c0044050701870141c09f40507065b0141c14cc050703950141c1964050706550141c03a4050703970141c195c050705170141c1444050703910141c14ac050705190141c0aac050709030141c149c050703310141c0c9c050705a10141c0a2c0507038f0141c0b04050703930141c077c050700af0141c1df40507057b0141c113c050703b70141c0d1c050702fd0141c256c07a5) (ReplayFast.packedGroup 3 0x2b7804a80ade03ce02b783ae80ade076a02b7846c80ade0b8e02b7815580ade0a32028a8141c1964050706550141c03a4050706570141c1f0c0507057b0141c171c0507038f0141c14ac050705190141c0aac04ed0115832c804560986011584098045609ea0115847e8045609ee0770806ec208401bb04c3006ec0efc01bb0609040d4004612da0011832a80046097a001181df80046126600118409800460cb200118486800460c660011831c800460a7a0011829d800460a720011829b80046002200dd808a803760d2200dd822a8037608b200dd8323803760cba00dd8325803760fa600dd82458037601ba028381dc80a0e050602b780b480ade02a202b7830480ade03ae02b780e580ade03fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53d015bc1154056f065d015bc084c056f0211015bc082c056f0655015bc03a4056f04bd015bc204c056f0115015bc0adc0573042b015cc023c057308a1015cc228c0eb902b7828080ade0cb202b7826180ade042602b7810880ade041602b784b680ade0caa02b7825e80ade102602b7832d80ade072a02b7829980ade050602b781c980ade01ca) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x53b015bc14e4056f090d015bc18cc056f0639015bc24cc056f0691015bc191c056f064b015bc1f4c056f03b1015bc25b4056f0459015bc1404056f0659015bc130c056f) (ReplayFast.packedGroup 0 0x15bc14dc056f))))))
def a5 : List (Nat × Nat) := [(8,0x7102fc09303c81d806002f), (110,0x1d58e0617c0bc02000fa07903b01c4076038), (138,0x6af0e205f012607d03c81bc0d2064), (321,0x38812e07883a015a09303700c005e02a), (345,0x38812e07f83001700ad049824411c07003200c005e029), (347,0x38817f0788300126079034819006002f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8330800ae0c82002b810c800ae0c76002b831a800ae1236002b8492800ae004e002b8091800ae0746002b81a3811da001301870004c0004001300190004c0044001302110004c1954001304bd0004c0efc001308130004c0ae4001305010004c06fc001308210004c081c001302090004c084c001302b70004c196c001305310004c08340013020b0004c1964001300e90004c0e5c0013096d0004c1dd40013050d0004c142c001305090004c143c001303910004c01c4001300d30004c024c001300d90004c1784001307d50004c0e4c001307c30004c02bc001301150004c125c0013064b0004c191c001306410004c18ec001306350004c246c0013087b0004c249c001300150004c1994001308bf0004c18c40013087f0004c092c0013068d0004c24940013012304644000603a6000180088000604220001832a80006097a000184098000605720001841080006001200018000800ae004604328000c061c000307770000c195c000305290000c144c000305170000c0e5c000300090000c0e44000303bf0000c25b40003065b0000c1444000306550000c12f4000300110000c081c000302090000c0844000302130000c0adc000302b90000c1404000308130000c06fc000308d90000c1964000300e90000c0834000307750000c01c4000300d90000c00ac0003059d0000c175c0003053f0000c16a4000302c50000c14c4000305410000c1fb40003054b0000c074c000308210000c0ec4000306f30000c130c000309330000c20ec000302db0000c1c54000305d50000c1f54000303c10000c0d7c000301e50000c079c0003034b0000c210c000300fb0000c000405db042d0176c0bfc085d0001801080002005706550015c01c4005703910015c0e94005706590015c130c0057065b0015c14c4005702130015c083c005702090015c081c005700e90015c0e5c005708130015c1dd4005706570015c0e0c0057038d0015c1744005706b90015c0214005705410015c00ec0057037b0015c123c005704950015c1734005709230015c1f54005703eb0015c0fa4005703f90015c0f04005708a10015c22640dc5000980e980026002200098108800260caa0009825e80026077e000984098002605720009828080026037e000981d2800261042000981d8800260de60009832c8002609860009832d80026030e00098298800260cae00098294800260eee0009810980026041a0009807480026072e000984b6800261266000983ba800260a720009828b800260a2600098288800260b8e00098004800ae056a002b84c2800ae05b6002b81e2800ae0f1a002b8429800ae1076002b83f6800ae01f6002b81da800ae0b3a002b82a1800ae0fc6002b81c6800ae0dd2002b81a3800ae0d72002b8162800ae071e002b8137800ae01b2002b801d800ae0b2e002b81f8800ae05fe03f28004c074c001300110004c0844001304330004c0024005501d380088074e042201d3832a8074e097a01d384098074e057201d384108074e0a0201d3832c8074e098601d381038074e041201d381098074e030e01d3815b8074e077201d383908074e02b601d380a68074e11fa01d383258074e0c8e01d383208074e0c7601d380e980bb6117602ed8004800aa03a7001100e9c084403a7065500e9c12f403a7081300e9c0ae403a7082100e9c056c03a705c700e9c0ee403a703b100e9c140403a7020700e9c082403a7021300e9c061c03a702b700e9c196c03a7053100e9c195c03a7052900e9c1ddc03a7096d00e9c0efc03a7093300e9c196403a7051100e9c0e5403a7001900e9c146403a705ff00e9c0a9c03a702bb00e9c167403a702dd00e9c0b6c03a7027300e9c227c03a702c300e9c175c03a7054b00e9c0e2c03a7037900e9c0a2c03a7059f00e9c0e4c03a702cd00e9c0df403a502b980c380ae6002202b9810880ae6040e02b984b680ae60caa02b9825e80ae6077e02b9849980ae6102602b9832d80ae60cae02b9828880ae60bd202b9823f80ae605da02b980e080ae6077602b982ce80ae6057202ef828c80bbe0b8e02ef80388244a05730813015cc0efc05730011015cc084405730655015cc12f4057302ed015cc06f40573096d015cc24cc057305e9015cc11fc0573020b015cc1964057300e9015cc10dc05730795015c40bb6002202ed810380bb6041202ed810880bb6042602ed80c380bb6056e02ed829b80bb60a7602ed829c80bb6121a02ed831980bb60c7202ed831f80bb60c8a02ed824480bb60ed202ed84b680bb6126602ed82f480bb608fe02ed829e80bb6090602ed832880bb60cbe02ed841780bb60cae02ed829480bb6041602ed832c80bb60caa02ed807480bb6072e02ed81d880bb602b602ed80a680bb60b8e02ed847680bb6012a02ed82bd80bb6071e02ed815d80bb60572096e815dc1464057702a7013b40ae60a6e02b9829d80ae60a7202b9829e80ae612da02b9824180ae60ca202b9832f80ae6122e02b983e980ae6126602b982f480ae608fe02b9800880ae6041602b981cb80ae60cb202b9832a80ae601d202b9810380ae6041202b9810880ae6042602b980c380ae6056e02b9847680ae60e1202b9821b80ae6002e002a815bc25b4056f0655015bc12f4056f03bf015bc24cc056f0813015bc195c056f0503015bc1824056f0907015bc06fc056f01c1015bc171c056f04f1015bc0adc057305e9023f40ade0cae02b7832d80ade0a2202b781df80ade12da02b781d680ade0bae02b782ce80ade0a3202b7828180ade102602b7832c80ade098602b7842980ade03ce02b784c280ade01ca02b784b9810ca030f001100c3c084c030f021100c3c0824030f096d00c3c1954030f04bd00c3c24cc030f081300c3c1964030f090d00c3c18cc030f063900c3c14f4030f053b00c3c14e4030f053700c3c1a44030f045500c3c1164030f064700c3c1974030f04c300c3c2084030f064b00c3c1f4c030f00dd00c3c114c030f02b700c3c061c057304f1015cc13cc0573042b015cc023c0139) (ReplayFast.packedGroup 3 0x3a30004c0edc0013019b0004c0d1c001302470240400060cb20001832a8000601d2000184b680006097a000181df80006126600018409800060cb60001832b80006121a00018319800060c720001831f800060a220001800880006040600018103800060412000181058000604220001810980006030e000183bb800060a520001829880006056e0001815c800060a020001841080006037e00018379800060762000180e9800060002000981ca80026003200098004800ae0b8e002b828c800ae0bfe002b8153800ae0b3a002b844f800ae05ba002b8139800ae0bae002b82a5800ae0716002b81bd800ae0b3e002b8145800ae06fa002b81c9800ae0af6002b81db800ae022a002b8325800ae0c8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bb000cc204c0033090d000cc18cc00330639000cc18fc00330721000cc0564003308fd000cc192c0cc10011832c80046098600118409800460caa001182d880046124a001181fe800460c6a00118420800460c76001181fb800460c8200118390800460c8e0011847e8192a001303810004c0e5c001300470004c02d4001300270004c15ec0013) (ReplayFast.packedGroup 0 0x330659000cc130c003303bf000cc25b4003305d7000cc0eb40033))))
def a6 : List (Nat × Nat) := [(0,0x38809303c81d806002f), (4,0x11907603a017c0b004981f80d203e01800bc0540260100044018008), (8,0x1c40be04601820b8056826012607e03e81d00cc06402c008002c008), (12,0x38817c07a832012607d03c81c40d2066), (349,0x3a01820b805682a414c028)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9330004c204c001307750004c2434001306330004c18e4001305170004c1444001305c70004c14ac001305190004c149c001303bb0004c175c001305470004c152c001303ad0004c024c001304c30004c00240057002b00c2c1a44030b045b00c2c191c030b02d500c2c192c030b08fd00c2c076c030b073700c2c114c030b02ab00c2c0a2c030b02cd00c2c0614030f06a300c3c18ac030f062700c3c188c030f06b500c3c1ac4030f06ad00c3c186c030f06a500c3c1864030f04b50345406160c2601858317806160c5a0185834b806160cd20185827b80616068206988023c1874008f05130023c1a24008f05110023c1a74008f069f0023c1a9c008f04b50345400ae0126002b8004800ae077e002b84b6800ae0a2e002b832d800ae0a66002b8288800ae0cae002b82e3800ae0a56002b828c800ae0a4e002b82eb800ae075a002b82a5800ae0a8e002b81dd800ae072a002b829e800ae0002002b827e800ae0cba002b832a800ae0362002b80d7800ae01aa002b832c800ae01d2002b81cb800ae1266002b829b800ae0a76002b829c800ae121a002b8319800ae0c72002b831f800ae0c8a002b8244800ae0ed2002b83bb800ae0bfe002b8153800ae003a002b82cf800ae008e002b816e800ae05b6002b8139800ae0516002b81be800ae0716002b81bd800ae0726002b80158061611fa018583e6806161136018583ae806160c9601858399806160cfe0185832380616022e0185832080616004e0185831d8061601660185831a80616015e018583be8061612d60185800a806160cf20185818e822fa005707770015c1964005704c30015c1954005700010015c06bc005706570015c0354005700e90015c0e5c0057096d0015c12f4005703bf0015c204c005707370015c00ac030b098500c2c06ec030b01cf00c2c07f4030b00ad00c2c13dc0ee1009381df8024e12da0093828b8024e0cb6009382998024e0a220093832b8024e0b8e009382958024e0a32009382938024e0bae009381d68024e0a96009382a38024e0776009381ca8024e0caa009380008024e03620093806a8024e12660093832c8024e08b2009382f48024e11da009383bb8024e0bfe009381538024e003a009382cf8024e08fe0093804a8024e05ba009381398024e06fa009381c58024e06f601848004c0efc0013096d0004c145c0013065b0004c14cc001305110004c195c001305c70004c14ac001305190004c149c001305d70004c0eb40013054b0004c151c001303bb0004c0e54001306550004c0004001301b10004c06bc001306590004c03a4001309330004c204c0013090d0004c18cc001306390004c130c001300090049c011c012706910049c116c012703d30049c191c012702d50049c0aa4012707530049c192c012702730049c0a2c0127021f0049c0874012708fd0049c08cc0127022b0049c0e4c0127044d0049c1014012701db0049c169c012701650049c1c6c01270049020a4011e077e004784b68011e0a2e0047832d8011e0a66004782888011e0cae004782e38011e0a560047828c8011e0a4e004782eb8011e075a004782a58011e0a8e004781dd8011e072a0047832a8011e0002004780d88011e035e0047806a8011e1266004783bb8011e0bfe004781538011e003a004782cf8011e05ba004781398011e0516004781f18011e1236004781be8011e0716004781bd8011e0726004784208011e0c6a004781ee8011e0c76004780c28011e0c820047847e8011e0c9606468004c0efc0013096d0004c145c0013065b0004c14cc001305110004c195c001305c70004c14ac001305190004c149c001305d70004c0eb40013054b0004c151c001303950004c1954001300010004c06cc001308ad0004c1934001306490004c06c4001301af0004c0354001306590004c03a4001303970004c24cc001308130004c0e04001300090023c07a4008f01f30023c00bc008f07770023c17fc008f02a70023c167c008f02dd0023c0b6c008f02730023c0a2c008f037d0023c0e2c008f037b0023c0e4c008f00270023c02b4008f03a30023c0edc008f019b0023c175c008f054b0023c151c008f03470015400be0cb2002f832a800be01d2002f81cb800be1266002f832d800be0cae002f8486800be0c66002f831c800be0d22002f822d800be0d26002f8323800be05aa002f84ad800be0c96002f848c823f2001306590004c130c001303bf0004c25b4001305170004c196c001305330004c1444001306570004c171c0013052b0004c1464001305270004c175c001303ad0004c0eec0013053d0004c0004001304fd0004c1974001306550004c06c4001301af0004c06cc001300d50004c03a4001303970004c24cc001308130004c2434001306330004c18e4001308230004c14ec001305390004c14dc001300090017c1a44005f045b0017c191c005f02d50017c256c005f064b0017c1f4c005f08fd0017c206c005f00950017c076c005f07710017c114c005f01e50017c1c34005f01650017c0aac005f04dd0017c1134005f066f0017c1be4005f067d0017c1e5c0809000981c0800260cb200098261800260002000980db80026077e000984b6800260a2e0009832d800260a6600098288800260cae000982e3800260a560009828c800260a4e000982eb80026075a000982a5800260a8e000981dd80026072a0009832a800260362000980d78002601ae0009806a8002609fa0009807480026126600098409800260a6e0009829d800260a7200098486800260c660009831c800260c7e00098322800260912000983b4800260a7a00098284800260eee000982ff80026054e000982cf8002605ba0009816d8002604e6000981458002606fa000981c58002606f6000981c9800260012002f8008800be04a6002f810c800be0dde002f82fa800be0742002f800c800be0e66002f83e6800be122e002f80ed800be0fa6002f833f800be03ca002f809682352005703810015c0e5c005703790015c091c005707e90015c02cc005d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x10015c06c40057090d0015c18cc005706390015c24cc005706910015c191c0057064b0015c23f4005700950015c195c0057065b0015c06bc0057045b0015c0b540057096d0015c1164005705010015c130c005700090015c0e44005705330015c06cc005708ad0015c1934005706490015c035c005700d50015c0ef4005700e90015c0e5c005708130015c1dd4005705170015c144c0057053f0015c1474005705a90015c0b14005705230015c14b4005703230015c0fbc0057002b0049c187c012706af0049c1acc012706210049c1894012706290049c024c030b015d00c2c056c030b044b00c2c114c030b02df00c2c1134030b016500c2c1dc4030b01f300c2c00bc030b00ad00c2c0f4c030b03b700c2c0ac4030b030501a34024e0a3a0093832c8024e121a009383198024e0c72009384998024e0d22009383238024e0c960093847e8024e03b6009382618024e0cb6009382998024e072a009384098024e0e6e009382298024e0126018581e9806160d42018582e58061605620185816680616050e0185830980616043e0185834280616089a018580b281a52012703910049c00bc012700030049c02dc0ded002b8289800ae0d12002b830b800ae0a22002b8355800ae0d52002b825a800ae0c32068a8004c196c001305330004c0e54001305130004c1954001306570004c0004001300d70004c1a24001306170004c06c4001301af0004c1964001300e90004c25b4001304bd0004c0efc0013) (ReplayFast.packedGroup 0 0x5706590015c19540057))))
def a7 : List (Nat × Nat) := [(4,0x71015a09303c80c005e028), (21,0x7101d80e8072830015a09303c819006002f), (23,0x32f071025c0c004981f80cc06401800bc04c011), (35,0x69c0a4050024c040016)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d8320802360c76008d831a80236030a008d81568023607c2008d8499802360bd2008d823f80236035e008d824380236074a008d80a580236011a018781cb8061e0eee018781de8061e0a260187828b8061e0a52018781628061e0b52018782a88061e01ae0187832c8061e01d2018782888061e030e019b816c8066e10fe019b84188066e06e2019b820e8066e1296019b81fd8066e00ce019b80268066e026a058e80c3c25b4030f048700c3c1ddc030f081300c3c1964030f038b00c3c0b5c030f036300c3c0ea4030f05ad00c3c1074030f024b00c3c0904030f087501fd4061612da01858499806160bd20185823f80616074a0185832b806160a52018583bb8061605ba018582b08061607160185823d806161222018580918061607c2018581fd806161246018581258061606f60185820e80616002a05fc8017c0efc005f05030017c204c005f00090017c055c005f06550017c12f4005f03910017c195c005f00010017c0354005f08d30017c072c005f01bb0017c0e94005f01ef0017c02dc005f01a90017c138c005f065b0017c1444005f002b0017c25b4005f03970017c1ddc005f03bd0017c144c005f05170017c14a4005f02c50017c16a4005f053f0017c175c005f059d0017c0e34005f05510017c14cc005f01b10017c06bc005f01b30017c13f4005f06590017c03a4005f09330017c1dd4005f090d0017c18cc005f06390017c18fc005f06450017c1224005f053d0017c208c005f053b0017c14e4005f03830017c14dc005f04c30017c1aec005f04d10017c19ac005f067b0017c00bc030b018500c3c0f04030f00e500c3c0774030f07d500c3c02b4030f077d00c3c1b84030f027f00c3c065c030f056100c3c05a4030f056d00c3c1a0c030f014100f0406160c9601858323806160c820185831d806160c6a0185832c8061609860185832b806160a5201858409806160cb60185829e8061610460185829d8061603ce018580f28061602e6018581d38061611aa01858096806160b7a0185824f806160d06018584928061604ba05a28017c1964005f04c30017c195c005f05290017c1ddc005f065b0017c14cc005f06550017c06c4005f01b30017c24cc005f08130017c14f4005f08230017c14ec005f05390017c14dc005f07d30017c261c005f067d0017c245c005f066f0017c1a04005f01dd0017c1584005f074f0017c0abc114d002b8004800ae0722002b832a800ae0002002b80d9800ae115a002b832b800ae01aa002b84b6800ae097a002b81df800ae1266002b8409800ae0eea002b832c800ae121a002b8319800ae0c72002b829e800ae1046002b829d800ae0a72002b829b800ae0d22002b822c800ae0c8e002b8261800ae0a02002b8325800ae0056002f8469800be095e002f80ab800be0396002f80f7800be0d76002f80dd800be09a2002f833e800be0cde002f80ee800be0b7a002f8467810120057090d0015c18cc005706390015c24cc005706910015c191c0057064b0015c25b4005704590015c1404005706590015c130c005700090015c0e440057065b0015c14cc005703950015c1954005700010015c06c4005706570015c0354005700e90015c12f4005708130015c23f4005700950015c00bc005703d30015c06140057002b00c3c0ec4030f073700c3c114c030f02b100c3c061c0337016500cdc13dc0337044d00cdc1f0c0337021f00cdc02dc0337028700cdc0e340105018784b68061e12660187822c8061e0cb2018780ed8061e012a018782878061e08420187832a8061e0002018780d98061e115a018783268061e0c92018783498061e0c760187831a8061e0d1a018783188061e0a02018782618061e0cae0187806a8061e01d2018781cb8061e097a018784098061e0ee20187838d8061e03de018780f98061e015e0187824e8237a030b093300c2c00bc030b03d300c2c25b4030b045900c2c1964030b065500c2c0004030b01b100c2c2434030b063300c2c18e4030b069100c2c191c030b064b00c2c23f4030b01db00c2c0254030b050f00c2c1084030b01b300c2c22b4030b064d00c2c1924030b069300c2c18ec030b063500c2c1a34030b063100c2c06bc030b045b00c2c2134030b050100c2c130c030b000900c2c0e44030b065700c2c0354030b03bd00c2c03a4030b039700c2c12f4030b081300c2c14f4030b03b500c2c1dc4030b071b00c2c07bc030b01f300c2c02bc030b00ad00c2c1df4030b08ff00c2c0dfc030b049d00c2c0edc030b044f00c2c114c030b02b300c2c237c030b033100c2c0af4030b015d00c2c1514030b08170225400ae1266002b8017800ae07a6002b84b6800ae08b2002b832c800ae0caa002b8000800ae0362002b8486800ae0c66002b831c800ae0d22002b8323800ae0c96002b847e800ae03b6002b804a800ae0a1e002b8210800ae0366002b8456800ae0c9a002b8324800ae0d26002b831d800ae0c6a002b8346800ae0c62002b8280800ae0986002b80d7800ae08b6002b8004800ae0722002b832b800ae01aa002b8074800ae072e002b825e800ae1026002b801580616030a018783b88061e0e36018780f78061e03e6018780578061e015a0187847f8061e093a018781db8061e08a60187846f8061e0126018780ae8112a030b053d00c2c143c030b016100c2c0594030b045300c2c1134030b05f700c2c0ac4030b030101a3400be12da002f8499800be08b2002f832c800be0caa002f8000800be0362002f8486800be0c66002f831c800be0d22002f8323800be0c96002f847e800be03b6002f804a800be0cae002f832d800be035e002f822d800be05aa002f8280800be0986002f80d9800be115a002f8326800be0c92002f806a800be01d2002f81cb800be1026002f829e800be1046002f829d800be0a72002f829b800be005e018584ad8061603e601858386806160ee2018580f28061602ca018581d38061609ba01858226806160cde01858468806160cfa018583cb81012012702b10049c0c14068d) (ReplayFast.packedGroup 3 0x4bd0017c0efc005f08130017c2434005f06330017c18e4005f063f0017c1914005f04890017c14f4005f053b0017c14e4005f05370017c140c005f08d30017c055c005f01cb0017c06ec005f03a50017c00bc011b06510046c197c011b09170046c0234023f066d008fc19ec023f066b008fc047c0297011d00a5c0fec0297047b00a5c09740b45008d80178023612da008d8015802360cb6008d8299802360012008d832a80236097a008d81c8802360cae008d80008023601aa008d8469802360112008d81df802360a06008d84098023602ae008d80e5802360376008d829b802360a76008d829c802360362008d829e8023609fa008d8328802360cbe008d848b802360fa6008d8325802360c8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d8162802360b52008d829f802360bae008d82ce80236071a008d832a802360362008d806a802360cb2008d807480236097a008d8499802360bd2008d84768023608fe008d80ad8023611fe008d805b8020a005f06570017c00ac005f05290017c0024005f03910017c1954005f00010017c06c4005f01b30017c0354005f04fd0017c25b4005f) (ReplayFast.packedGroup 1 0x8d8017802360cae008d832d802360a22008d801580236077e008d84b680236072e008d8004802360722008d83bb802360002008d81de802360a26008d828b802360a52))))
def a8 : List (Nat × Nat) := [(21,0x7101800ad04981e406002f), (23,0x71015a09303c819406002f), (70,0x71015a09303e01e406002f), (73,0x7883b81d80e806482b4122070)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x933004ac204c012b065b004ac14ec012b0539004ac14dc012b07d3004ac122c012b0917004ac197c012b0651004ac194c012b04c3004ac1404012b02d5004ac02dc012b05c7004ac14ac012b08cd004ac19d4012b0187004ac14c4012b019b004ac06dc012b08fd004ac1d9c012b009500e9c1c8403a701f302bd406de001201b784b6806de000201b781de806de0cae01b7832a806de01aa01b780d9806de035e01b780d8806de0a7a01b7827e806de0cba01b7829b806de0a7601b7829c806de0fa601b7848b806de0cbe01b78328806de0ca601b78280806de016e01b782e3806de126601b7832d806de05aa01b78295806de091601b78466806de0cea01b780c3806de0a6201b780cd806de036e01d3845d8074e0c7601d383208074e0a2601d3828b8074e058a01d3832c8074e098601d384568074e0c9a01d3825e8074e077e01d384098074e0a2201d381d68074e02a201d380b48074e0bae01d383ee8074e0b3a01d381b88074e071a01d381388074e04de01d382188074e112a01d380fd8074e03fa01d383638074e0ada01d380dd8074e105601d383e38074e074601d381d28074e05c6066280dbc196c036f053700dbc14ec036f053900dbc1f4c036f048b00dbc2334036f067500dbc061c036f053100dbc1964036f04c300dbc1f44036f081300dbc14f4036f082300dbc023c036f016f00dbc06dc03a703ad00e9c25cc03a707dd00e9c07c403a7037100e9c079c03a7089500e9c07740d0501b780b7806de0cb201b78047806de098601b7829b806de0a7601b7829c806de0fa601b7832a806de01d201b78409806de11fa01b783b3806de03b601b782b1815ea0337053d00cdc229c0337073300cdc0ad405b50187832b8061e0cb60187816a8061e0cb2018782618061e115a018783268061e0c920187832a8061e01d2018781cb8061e1266018784098061e0a1a018782858061e0a12018782878061e0842018783498061e08560187831d8061e011e0187831a8061e0d1a018783188061e030e019b80178066e1142019b80b38066e0962019b80f88066e03e6019b83b28066e015e019b83be8066e0936019b81bf8066e089e019b83328066e0036003480c3c1964030f093300c3c10ac030f008f00c3c195c030f065b00c3c0b54030f04c300c3c1954030f00e900c3c0e5c030f08fd00c3c199c030f097300c3c05d4030f035500c3c02e4030f01f100c3c2254030f00ad00c3c1df4030f045100c3c0edc030f044f00c3c0c5c06c100b7832b802de0cb600b7832a802de000200b780d7802de0a7a00b7827e802de036200b7829b802de0a7600b7829c802de0fa600b7848b802de0cbe00b78329802de05aa00b784b6802de0ca200b78280802de0cb200b78261802de001200b7806a802de077a00b781cb802de097a00b78499802de102600b781c8802de005600b78029802de085600b78047802de011a00b78255802de005e08fc8046c0e44011b08d30046c029412e5005384b68014e077e0053832d8014e0cae0053828b8014e0a26005382888014e0a52005382ce8014e058a005382eb8014e0a7e05a88017c130c005f08a10017c07c41111002b828b800ae0a26002b8290800ae0ba2002b8162800ae0a7e05a88004c1954001300010004c06c4001301af0004c195c001300d50004c0ef4001304fd0004c0e5c0013096d0004c12f4001303bf0004c196c0013053d0004c14ec001305390004c145c001305130004c1444001305370004c0024005703910015c00ac005f07770017c14a4005f02c50017c16a4005f053f0017c175c005f059d0017c0e34005f00b70017c020c005f015b0017c00bc00a707d30029c245c00a7065f0029c229c00a708410329400be011a002f832c800be0caa002f8000800be035e002f80d8800be0056002f80178014e00120053832b8014e0cb6005382888014e077e005384b68014e072e005381c88014e0eee005381de8014e0a260053828b8014e0a52005381628014e0b520053829f8014e0bae005382ce8014e071a0053806a8014e097a0053805b8014e0106005380ad8014e0296005380ed8014e012a005382778014e010a005382808014e0986005380748014e1026005383ba8014e0a1e005383258014e0c8e005383208014e0c760053831a8014e0d1a005383188014e030a005383b88014e03ca005380b28014e09ee005381d38014e0f86005383838014e11aa0053802981afa030b065900c2c1954030b00e900c2c0e5c030b077500c2c1434030b050b00c2c1424030b01f300c2c07dc030b06c100c2c02bc030b05f300c2c123c030b049d00c2c124c0cc9014b832b8052e0a52014b832a8052e0a6e014b829d8052e0a72014b84868052e0c66014b831c8052e0c7e014b83228052e0912014b83b48052e0f9a014b844d8052e108208a6805bc0234016f0501005bc1964016f04c3005bc00bc016f0657005bc196c016f0511005bc00ac016f03bf005bc25b4016f0397005bc0024016f0391005bc1ddc016f0001005bc0ef4016f0513005bc145c016f0529005bc0b14016f05a9005bc14fc016f05d7005bc1674016f038d005bc14f4016f04fd005bc1974016f0655005bc06c4016f01af005bc06cc016f00d5005bc03a4016f04bd005bc204c016f0775005bc14dc016f053b005bc14e4016f090d005bc18cc016f0639005bc18fc016f0645005bc1224016f0769005bc072c016f01ef005bc1aec016f00b700a5c1f340297089b00a5c047c0297084100a5c19ec029708a700a5c19ac0297015b00a5c1344037500b780f7802de016e014b82618052e072e014b804a8052e0ee2014b827b802b2023f0659008fc130c023f0657008fc14a4023f0777008fc24cc023f0813008fc196c023f0537008fc14ec023f0539008fc2434023f0633008fc18e4023f063f008fc1914023f0489008fc1da4023f08fd008fc226c023f075d008fc192c023f066d008fc191c023f0799008fc16f4023f0641008fc19fc023f063b008fc0dc4023f058b008fc18d4118d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3bd005bc03a4016f0397005bc25b4016f0813005bc14dc016f053b005bc14e4016f063f005bc1914016f0489005bc1da4016f016f005bc02dc023f0771008fc079c023f075d008fc047c036f03c100dbc19ec036f07d500dbc19ac036f05cd00dbc155c036f07a100dbc19fc036f089b00c3c0dc406cd00b781cb802de0a2600b781c1802de0a2a00b780f8802de03e600b7804e802de0f6200b783b2802de015e00b78056802de096200b7824d802de06fe00b780bf802de0dc600b78009802de003600b78022802de048608be804ac0024012b053d004ac0004012b04fd004ac1974012b0655004ac06c4012b01af004ac06cc012b0657004ac0354012b03bd004ac1964012b00e9004ac25b4012b) (ReplayFast.packedGroup 2 0x16f0501005bc1964016f0009005bc0254016f064b005bc191c016f0641005bc18ec016f08bb005bc023c016f04bf005bc18d4016f065b005bc2434016f0633005bc18e4016f0933005bc1a44016f0531005bc1ddc016f053d005bc0004016f04fd005bc1974016f0655005bc06c4016f01af005bc06cc016f0657005bc0354016f))))
def a9 : List (Nat × Nat) := [(4,0x3880ad04981e406002f), (21,0x7b02f816e0ae05602a014a093), (23,0x4001f40e806b01d80c005a024), (41,0x1c407b030417c0ae0540290126079), (70,0x2b00fa07903280f007003001680a8052026), (74,0xd5e1c404981e406002f), (91,0xe2024c0fa079038819006002f), (165,0x1c406082b412607e03801a80cc064), (194,0xafc1c40be824c0f407401e00e006002f0150098048009), (195,0x7f83e81ec0ee070830417c07e), (205,0x1d041820be05e02e015209303f01c80e0040)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ab0015c0ef40057034f0015c00bc0057002b0056c0e4c015b07d50056c0d54015b05450056c0254015b03ad047e40256097a0095846c80256029e0095803980256039600828015c1964005700010015c25b4005704470015c130c005704290015c171c005704ab0015c204c005705010015c00bc0057002b004ac22e4012b0445004ac1954012b04bd004ac0e0c012b0973004ac1bf4012b08e9004ac223c012b014f04a0400ae0002002b8428800ae0c82002b8323800ae0c96002b84b6800ae088e002b832a800ae097a002b8409800ae0cae002b8052800ae039a002b846c800ae125608fc800bc14dc002f053b000bc14e4002f0001000bc2144002f0641000bc191c002f064b000bc1f4c002f053d000bc1114002f065d000bc25b4002f0447000bc1404002f0659000bc130c002f0429000bc196c002f0531000bc1954002f04bd000bc0efc002f0813000bc1dd4002f0657000bc208c002f0511000bc05bc002f00170015c079c005701e10015c0f04005700e50015c0774005707d50015c19bc005705cd0015c1504005705d70015c16740057038d0015c0274005706bd0015c0734005704d30015c0374005701b3033e4005e0a6e0017829d8005e0a72001780008005e10a2001783208005e0c8e001783258005e0fa6001782458005e0a7a001782228005e0cba001784b68005e088e001782808005e0cb2001782618005e08520017832d8005e0a620017832a8005e097a001784098005e0eea0017832b8005e03de001780fb8005e03fa001780098005e002e002b81c9800ae01c2002b8071800ae0122002b83ea800ae0b72002b847e800ae0cce002b8483800ae0cea002b84668171a002f01f1000bc07e4002f01eb000bc0004002f0429000bc25b4002f0447000bc05bc002f0659000bc130c002f0813000bc196c002f0515000bc0274002f0765000bc12ac002f037d000bc171c002f002b000bc0f44002f08b1000bc0034002f000b000bc005c012b03a7004ac100c012b08b7004ac1d04012b023f004ac0e2c012b03ed004ac1104012b012300a1400ae0cb6002b8298800ae0cae002b8294800ae0eee002b8000800ae1266002b832a800ae0e5e002b83a4800ae0ec2002b8382800ae049a002b81b8800ae0716002b84a88252a002f0381000bc0034002f000b000bc045c002f08b1000bc10fc002f0403000bc0c4408810013825e8004e077e001380d88004e029a01c08004c245c001304e704274000612da000184998000610260001832d800060cb20001832b800060caa0001829b800060a760001829c80006121a00018319800060c720001831f800060c8a00018244800060ed200018327800060a7a0001828b800060a2600018288800060a1e000181cb8000601d2000180008002609fa000981de8002601aa000980d7800260362000980048004e012a001383258004e0c8e001383208004e0d220013831d8004e0eee001382948004e0a620013845d8004e058a0013825f8004e011e0013800d8004e04d2001380098005e0bd2001783288005e090e0017823f8005e0cbe0017800b800ae0782002b81aa800ae0a8a002b833b800ae0a36002b82f3800ae02fe002b80b1800ae0b3a002b82bd800ae0a96002b80d6800ae0172002b8366800ae034a002b83b2800ae073e002b81d1800ae06fa002b807a800ae05ce046a800bc195c002f090d000bc18cc002f0639000bc24cc002f0095000bc192c002f0647000bc1a44002f0777000bc0004002f03bd000bc144c002f0517000bc14a4002f02c5000bc0e5c002f0009000bc006c002f0269000bc1954002f01b1000bc14f4002f04fd000bc25b4002f0013000bc1944002f065f000bc1234002f0675000bc17a4002f047f000bc06bc002f0487000bc1964002f0641000bc18ec002f08bb000bc023c002f04bf000bc18d4002f065b000bc14c4002f04bd000bc0efc002f0813000bc14dc002f053b000bc14e4002f063f000bc1914002f0489000bc1da4002f07d5000bc1734002f0557000bc1504002f0187000bc19c4002f047b000bc140c002f0743000bc0544002f016b000bc1bfc002f0117000bc0734002f01bb000bc244407c10013832b8004e121a001383198004e0c72001384998004e012a001383258004e0c8e001383488004e0eee001380008004e077a001382898004e0a2e001382948004e058a001381cb8004e00120013800d8004e04d20013832c8004e0c820013831d8004e1176001380478004e097e0013831a8004e0cb6001382988004e0caa001380d88004e035e001380d98004e01aa0013827e8004e01d2001384b68004e097a001384098004e0eea0013829b8004e0a760013829c8004e0c7e001383228004e0912001383b48004e0c9e001381c18004e0a02001380098005e002e002b80cd800ae0f9a002b833b800ae12e6002b80ba800ae0966002b83f1800ae0172002b80f8800ae0d7a002b8056800ae0efa002b80f3800ae03c2002b8269800ae032e002b80ee81b82002f0501000bc1964002f0009000bc0254002f064b000bc191c002f0641000bc18ec002f08bb000bc023c002f04bf000bc1954002f0001000bc06c4002f01b3000bc13f4002f00e9000bc0e5c002f096d000bc12f4002f03bf000bc204c002f0775000bc195c002f0383000bc0ee4002f016f000bc02dc002f06ff000bc0eb4002f0973000bc12cc002f0151000bc1de4002f073d000bc0e8c002f0101000bc0734002f01f1000bc1af4002f01bb000bc1b14002f01e7000bc0784002f04d3000bc005c005700ef0015c0774005701410015c03dc005706df008c4006e0eee001b832b8006e005600528009c19640027008f0009c12fc002707770009c1954002700e90009c0e5c002708130009c144c0027050d0009c142c002705090009c14540027050f0009c13bc002701db0009c00bc002701670009c1a340027071b0009c158c002704b10009c18c4002700af0009c0dfc0027049d0009c199400270013000dc006c023f0045008fc090c117d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x541000dc150c003707db000dc03b4003701d9000dc06bc003705d7000dc1ba40037059d000dc0b140037001b0056c09c4015b026f0056c09b4015b02dd0056c1584015b02db0056c0e2c015b04410056c0de4015b086f0056c0e8c015b002b0056c0794015b09870056c1e64015b01270056c15dc015b066f0056c04dc0cf9002b8109800ae03f2002b80fe800ae0af20930800bc0004002f0851000bc1904002f0647000bc192c002f096d000bc111c002f0501000bc10a4002f065b000bc14c4002f0657000bc14a4002f0777000bc24cc002f0813000bc1964002f0655000bc14f4002f050f000bc005c005704430015c0dbc005702db0015c1c54005702b50015c0f44005705c70015c006c0057) (ReplayFast.packedGroup 2 0xbc196c002f0531000bc195c002f0529000bc1ddc002f0001000bc25b4002f0655000bc12f4002f03bf000bc24cc002f0813000bc1964002f053d000bc208c002f053b000bc14e4002f0517000bc144c002f0511000bc14dc002f0447000bc2144002f04c3000bc1404002f0641000bc191c002f064b000bc005c003707ed000dc11240037))))
def a10 : List (Nat × Nat) := [(0,0x1c404981e406002f), (4,0x1d00e060e6), (9,0x5e010007903a01c40ce037), (11,0x7101820ae056024c0f2030), (21,0xd5e17d04982000fe07a03c81d80e806102800f8070020), (74,0xa804001f40f206701b80c0052024)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29816e800a60dd2002981bc800a61292002981c5800a6066e00298192800a60772002983dd800a610e600298473800a606f600298149800a60bf6002981a3800a61236002981c9800a606fe002981d1800a60052006d8051801b60386006d841e801b60de6006d8462801b605fe06608027c005c009f065b0027c14c4009f06570027c14a4009f07770027c0004009f096d0027c0efc009f09330027c204c009f053b0027c14e4009f05370027c1f4c009f00090027c013c00db00ef0036c158400db02db0036c02e400db00f70036c01b4020303790080c1214020303b900cd403de0cae00f78133803de0cb600f78298803de0a5200f783bb803de109200f78466803de0bca08f4805cc013c01730537005cc14ec01730539005cc1f4c01730009005cc140401730659005cc130c01730655005cc12f4017303bf005cc204c017305c7005cc03d4017303ad005cc23f4017304ed005cc02e401ef08a7007bc056c01ef0721007bc07f4038100f584b6803d6077e00f5832d803d60cae00f58288803d60bae00f582e88167201df05370077c14ec01df05390077c1f4c01df00090077c140401df06590077c130c01df096d0077c195401df04bd0077c0efc01df08130077c196c01df06570077c144401df02a50077c0a7c01df08a70077c171c01df015b0077c070401df01fd0077c1c8401df08fd0077c0eb401df05d70077c17440b39004f829b8013e0a76004f829c8013e0fa6004f80048013e0cb2004f82618013e002e004f832b8013e0a52004f84098013e0caa004f829e8013e0a26004f82888013e09c2004f82748013e0cba004f80568013e038e004f80e58013e03fa004f805c8013e114e004f840d8013e009e00ef814f803be054600ef82e3803be00e600ef804a803be0dee00ef825a803be095600ef81bd803be079e00ef8001803be07d600ef82bf803be0b0200ef82ed803be047600ef8208803be080200ef8218803be071600ef80968183a009f04e90027c02e4009f03af0027c005c009f065b0027c14c4009f06570027c14a4009f07770027c0004009f096d0027c0efc009f09330027c204c009f05610027c0b6c009f03790027c013c01df02670077c212401df05e5047a4013e0cb6004f82988013e1266004f83bb8013e0cae004f82948013e05ba004f81c58013e0ac2004f832c8013e0986004f82708013e002e004f829b8013e0a76004f829c8013e0fa6004f80048013e015a004f80fe8013e1026004f829e8013e09d2004f832e8013e0172004f84538013e1036004f80ea8013e0396004f832a8013e0b8e004f80398013e012a004f837b8013e0956004f82188013e130e004f8027803be079e00ef808b803be000600ef8412803be07d600ef81298100201730537005cc14ec01730539005cc1f4c01730009005cc005c0173065b005cc14c401730657005cc14a401730777005cc24cc0173053d005cc0ee4017302a5005cc0b6c0173036f005cc01b40e6500ad81d7802b60a0200ad832a802b6097a00ad8409802b611b200ad8009802b60b8e00ad84578229a001309170004c0ebc0011006d829b801b60a76006d829c801b60fa6006d8280801b6002e006d832d801b60a62006d832b801b60a52006d83bb801b60caa006d825e801b6077e006d8499801b61026006d832c801b60a7a006d8411801b601da006d80ec801b600da00ad8109802b603fa00ad8100802b603fe00ad80e0802b6037e00ad8380802b609ea00ad848b802b6015a00b98453802e6054a00b982b0802e6016e00b98263802e6026600b98340819f2016f0539005bc14dc016f07d1005bc14f4016f0823005bc14ec016f066f005bc16cc0d0500ad81df802b60c1200ad80be823f200db06590036c076400db05370036c14ec00db05390036c1f4c00db05010036c130c00db00170036c196c00db05310036c195c00db05290036c1ddc00db096d0036c0efc00db09330036c204c00db053d0036c208c00db01e70036c079400db03a70036c03ec00db00ad0036c1cd400db02d90036c0b7400db05d30036c0de400db029f0036c0a8c00db07fd0036c171c00db00b70036c16f400db012f0036c19bc00db067d0036c02e400db03dd0036c1fd400db006d01fb402e60a7a00b98265802e60cba00b9832a802e6097a00b98409802e60cb200b980b7802e601ba00b981e7802e607d600b980e2802e600da00b9808d802e6093e07a6805bc22d4016f016f0200402b6003600ad8280802b6102600ad832c802b603b200ad8261802b612da00ad80f2802b603ce00ad832a802b601da00ad829b802b60a7600ad829c802b60fa600ad800b802b60cb600ad8298802b60cae00ad8294802b60eee00ad825e802b6126600ad829e802b6104600ad8056802de015e00b78263802de099a00b782de802de09b600b7833e802de0cba00b782b7802de0d0200b78108802de0ac200b7812c802de01ba00b7815281022015f05390057c14dc015f07d10057c1964015f04c30057c196c015f05310057c195c015f05290057c1ddc015f09330057c204c015f053d0057c208c015f053b0057c19bc015f06830057c19f4015f05610057c0964015f07970057c0a94015f04010057c05bc081100ad81c5802b6003600ad8409802b60a0200ad832c802b6098600ad80ec802b612da00ad80f3802b60caa00ad8076802b60a6e00ad829d802b60a7200ad83e9802b60fa200ad800b802b60cb600ad8298802b60cae00ad8294802b60eee00ad825e802b6126600ad829e802b6104600ad8265802b6099200ad832e802b60d0600ad82b0802b60b1200ad812f802b604b200ad8128802b604ba00ad8152802b60b8e00ad83fa802b602de00ad806e802b6082200ad810881e2200370501000dc204c00370659000dc0764003704c3000dc25b4003701e5000dc1954003700ed000dc12f4003703bf000dc14f400370823000dc14ec00370539000dc14dc00370987000dc1e6400370127000dc06fc0037066f000dc19f400370211000dc04dc03fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8bb0036c00a400db05c70036c204c00db06550036c12f400db05010036c12ac00db07770036c195c00db05290036c144c00db05170036c03d400db053f0036c0efc00db05390036c24cc00db065b0036c14c400db02a50036c0b6c00db036f0036c1ba400db02c50036c0e3c00db09410036c057400db06610036c25b400db05410036c178400db07d50036c0e4c00db02910036c196400db002f0036c0eb400db00950036c226c00db01d90036c03b400db07350036c0e2c00db05610036c0ee400db05e50036c18d400db04c30036c000400db03830036c06fc00db006d0051c246c014700450051c09540147025b0051c2444014708e50051c231c014708850051c108c014704790051c0ed40147004b0051c1e7c0dc9006d81d2801b60b8e006d8255801b60cae006d80368028e010a00a381bd8028e000600a384918249200db06550036c196400db00ed0036c204c00db07750036c144400db03830036c081c00db00a50036c036c00db06bb0036c080400db06110036c027c00db06fd0036c036400db04d10036c065400db000b0036c00ec0db500298325800a60c8e00298320800a60c760029831a800a60a020029832c800a609860029832d800a60a620029832b800a60a52002983bb800a60002002984b6800a60caa0029825e800a6077e00298499800a6102600298486800a60c660029831c800a60c7e0029829c800a6072200298423800a604ce002982c6800a6053e002982c4800a601ee) (ReplayFast.packedGroup 1 0xdb090d0036c18cc00db06390036c18fc00db004f0036c192c00db00170036c191c00db06410036c18ec00db))))
def a11 : List (Nat × Nat) := [(4,0xe80703), (13,0xd5e1c40be03f812607f03e81e40ec061), (20,0x1ab83880c105782a412607d03c81d806002d), (39,0x6af0e2030415809303e81e40ec030), (54,0x388178078830415809303e81e40ec030), (86,0x3a087102f00af04981f40f2067), (87,0x1abc38817c07e030415e0ac050824c0fa07a03681800b4056), (91,0xd5e0e004981e40b4059), (122,0x7101c80c105602a0126079), (123,0xe203fc1820b005782a412602e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2782618009e072a002784098009e0caa0027829e8009e0a22002782878009e07220027828c8009e003a002784668009e0b3a002781e88009e0a8a002782a38009e0a960027808b8009e075a002781398009e0b3e002781bd8009e06fa00278013801b60386006d80f4801b60026006d8390823a200ab0017002ac213400ab0395002ac196c00ab0531002ac195c00ab0529002ac1ddc00ab053d002ac145c00ab0513002ac144400ab07d5002ac0f0400ab0357002ac0b1400ab004f002ac146400ab076b002ac167400ab054b01454013e0eee004f832b8013e0a52004f82898013e0a2e004f81628013e071e004f80008013e002e004f80148013e10a2004f83208013e0c8e004f83258013e0886004f80118013e0a02004f832c8013e0986004f832a8013e097a004f84098013e0b8e004f82d48013e00a6004f80ad8013e0e16004f81d78013e071a004f847e8013e0106004f80f781c82005303950014c196c005305310014c195c005305290014c1ddc0053096d0014c0efc005309330014c204c005308810014c09e4005305870014c0a64005302db0014c0de40053084d04714008e072a0023832d8008e0a620023832b8008e0a52002383bb8008e12da002381df8008e1266002384098008e0bd2002382238008e11020023813c8008e0b0e0023814c8008e05b6002381bc8008e109a08e2800bc195c002f0529000bc1ddc002f0001000bc25b4002f03bf000bc24cc002f0813000bc196c002f00170011c00a4004705e90011c008c009f058d0027c0a7c009f05890027c03dc06f10023829b8008e0a760023829c8008e0a7a002384b68008e0052002382418008e0ca20023832f8008e0012002383e98008e0c96002383238008e0c820023831d8008e0c6a002384998008e0bd20023823f8008e086e0023800b8008e0cb6002382988008e0cae002382948008e0eee0023832a8008e097a002381df8008e10260023832c8008e121a002383198008e0c720023831f8008e0c8a002382448008e0ed2002383278008e0a2e002382898008e0b8e0023807a8008e0956002380118013e0a7e004f82a08013e075a004f82f28013e0bce004f80278015600aa006d8476801b600e6006d83e4801b60e56006d84a0801b60116006d80d4801b60396006d825c801b60a0a006d80de801b60cd6006d8036801fe083a007f803f80276090e009d8374802760bc2009d8076802760302009d8162802760faa009d83c880276051e009d81d48232a00ff05c5003fc16d400ff0473003fc11ec00ff0183003fc041c0b21006d81d2801b60b8e006d8255801b60a7a006d8241801b60ca2006d832f801b60012006d832c801b6097e006d832b801b60a52006d83ba801b60caa006d829d801b60a72006d8075801b60e5a006d826a801b60066006d833d801b607f6006d8336801b60bde006d82d1801b604a6006d8026801b607c2006d81c5801b60816006d80058160a00ab0933002ac25b400ab05e9002ac171c00ab0023002ac12ac00ab0659002ac12fc00ab047f002ac195400ab04bd002ac0efc00ab0813002ac23dc00ab0163002ac06ac00ab00a5002ac073400ab056d002ac01fc00ab01bd002ac0e8c00ab00f1002ac0dec00ab03a5002ac0b8c08c5004f82558013e0cb2004f825f8013e0caa004f825e8013e0cae004f806a8013e0362004f80418013e0cee004f8052823da005300170014c196c005305310014c195c005305290014c1ddc005309330014c204c005306590014c1954005305010014c00a4009f04fd0027c0ef4009f00d50027c06cc009f01af0027c06c4009f08470027c171c009f00f50027c0eb4009f05e50027c179c009f004f002ac0a9400ab02db002ac0dbc00ab089b002ac10e400ab04ab00174013e0b8e004f82808013e1026004f832c8013e0a6e004f829d8013e0a72004f84868013e0c66004f831c8013e0c7e004f83228013e0912004f83b48013e009e00558453801560866005583e6801560956002e8027c171c009f05010027c1964009f04c30027c0004009f06550027c12f4009f03bf0027c204c009f015b0027c013c00ab01bb002ac015400db04ab0036c05bc00db002f0036c020c00db01a90036c029400db060b0036c069c00db07b103ad40156074a005582e3801560cb2005582618015610260055845d801560c7600558320801560c8e0055832580156114a005580b0801560e42005580fd8015603de005582b6801560dee005581d18015601e2005581bd8015605c6042c8027c171c009f06590027c130c009f08130027c072c009f01fd0027c020c009f07210027c12ac009f08fd0027c22ec009f064b0027c18ec009f06470320400a60a020029832c800a609860029800b800a612da0029832a800a6097a002981df800a610260029832d800a60a6e0029829d800a60a7200298486800a60c660029831c800a60c7e00298322800a60912002983b4800a6009e00298325800a60c8e00298320800a60c760029845d800a60052005582e38015601ea0055825580156075a0055801780156012a005583e68015600aa006d8453801b60046006d80b7801b60382006d80e6801b603fa006d804e801b601ca01e6802ac195400ab0813002ac005c00ab004f002ac192c00ab0647002ac190400ab063b002ac22ec00ab0029002ac171c00ab04ab002ac025400ab0659002ac140400ab002f002ac03d400ab03ad002ac150400ab053f002ac130c00ab065b002ac14c400ab0657002ac14a400ab0777002ac000400ab096d002ac12f400ab03bf002ac24cc00ab0775002ac14e400ab0517002ac144c00ab0511002ac0e0c00ab03b9002ac0a9400ab02db002ac0dbc00ab06e9002ac178400ab089b002ac0b1400ab07d5002ac03b400ab01d9002ac0e3c00ab0291002ac0e4c00ab006d002ac084400ab01cb002ac073400ab01d1002ac07f400ab06c3002ac080400ab0611002ac021400ab009f002ac036400ab078d002ac065400ab048f002ac0154014700390051c134c0db5) (ReplayFast.packedGroup 3 0x15b0036c196c00db05310036c24cc00db07770036c195c00db05290036c0b7400db038b0036c214400db06410036c191c00db064b0036c008c00db05010036c196400db04c30036c0e5400db096d0036c195400db04bd0036c0efc00db08130036c144400db059d0036c014c00db05d70036c152c00db03bd0036c0eb400db02870036c208400db037d0036c071c00db01cb0036c07f400db07210036c23f400db00730036c025400db06f70036c12d400db05950036c100c00db02550036c094c00db03d10036c000c07d90027832d8009e0a62002784998009e0eee0027832b8009e0a520027816e8009e07160027800b8009e109a002780008009e0052002782218009e0046002782808009e0cb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2780118009e0a020027832b8009e0a520027832a8009e097a002781df8009e10260027832d8009e0cb20027802a8009e004e006d82e3801b602b6006d8036801fe071a007f828e801fe108a007f81a7801fe10aa007f8027801fe071e007f80ee801fe0106007f805b801fe039601ba8036c000400db00170036c00a400db04430036c171c00db) (ReplayFast.packedGroup 1 0x9e00020027800b8009e0052002782208009e10a2002783208009e0c8e002783258009e0886))))
def a12 : List (Nat × Nat) := [(11,0x3880c1056024c0f2030), (17,0x7101820ad04981f00f202e), (19,0x38810107f83c01c00c1058024c0f2030), (20,0xe203c01820af056824c0f202e), (39,0x1c407b03c01820a804981e80f2030)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef002ac1aec00ab0099002ac24fc03c10053800b8014e1266005382158014e12da0053822c8014e0a020053832c8014e09860053832a8014e097a005384098014e0eea005380e68014e03fa005383618014e01320053849f80782009f00170027c0004009f09330027c10ec009f096d0027c0efc009f092d0027c171c009f05370027c14ec009f05390027c2434009f06330027c18e4009f06910027c191c009f064b0027c1f4c009f04590027c1404009f06590027c130c009f053d0027c1154009f065d0027c1954009f04bd0027c204c009f07b50027c116c009f00270027c013c00a7029d0029c10ac00a704ab0029c025400a7075d0029c055c00a707af0029c07f41069004f84b68013e002e004f80008013e1266004f821d8013e08b2004f82808013e077e004f84968013e0b8e004f80138013e08b6004f832c8013e0f6a004f829b8013e0a76004f829c8013e121a004f83198013e0c72004f83488013e0c8e004f83258013e0fa6004f80048013e0986004f84098013e0cb6004f832a8013e009e0053847e8014e015a0053804a8014e03fa005381c68014e0956005380f38014e0856005381da8014e0a660053813c80a2a009f06550027c06bc009f00170027c0004009f09330027c10ec009f096d0027c0efc009f092d0027c171c009f04590027c1404009f06590027c130c009f065b0027c195c009f02d10027c12f4009f08130027c14f4009f050f0027c0eb4009f070f0027c055c009f08270027c0e3c009f08350027c23cc009f02930027c0734009f042b0027c0e4c12e5002784998009e08b2002784098009e0cb2002781d98009e0bc2002784408009e085600278255800ba002f0001000bc25b4002f0655000bc12f4002f0933000bc204c002f065b000bc1964002f0657000bc1ddc002f0529000bc14c4002f00170013c008c004f04c30013c1404004f00270027c1cd4009f08410027c0abc009f038b0027c1584009f004f0029c171c00a7002b0029c220400a703c10029c178400a705410029c150c00a703b30029c0cb400a703350029c20dc00a7085b0029c0e3400a7038f0029c025400a70053002ac079c00ab01e5002ac0e9c00ab00fb002ac015400d701af0035c11f400d7046d0035c04b400d708d10206401560b8e005581dc80156077e00558486801560c660055831c801560c7e005584a0801560e1e005581d88015602ba0055847e80156068e0055832580156118a0055817f8198200a706550029c204c00a700010029c005c00a700230029c196c00a705310029c009c00a706570029c14a400a708410029c0abc00a707770029c24cc00a707350029c0e2c00a705610029c013c00a705c70029c25b400a7002b0029c220400a705e10029c20dc00a7038d0029c025400a705410029c150c00a7085b0029c0e3c00a703350029c0cb400a703b30029c0f0400a703b90029c12f400a706590029c243400a706330029c18e400a7063f0029c191400a704890029c084c00a701ef0029c020c00a706f10029c234c00a703b10029c23f400a7089b0029c0d1c00a7064b0029c03b400a701af0029c184400a706610029c0be40cf1002b8280800ae0caa002b825e800ae077e002b8409800ae0cb2002b8428800ae0892002b8220800ae0c82002b8076800ae03b2002b80d7800ae0c8e002b8325800ae0036002b8109800ae03fa002b80158014e03fe0053809f806fa009f05010027c1954009f04bd0027c0efc009f08130027c196c009f06590027c195c009f053d0027c0e44009f05190027c25a4009f07cf0027c21c4009f08390027c2144009f04490027c1904009f00ed0027c0764009f01af0027c191c009f064b0027c006c009f02130027c07f4009f002b0027c07fc009f013f00df4009e002e0027832d8009e0a620027832b8009e0a52002783bb8009e12da002781df8009e1266002784098009e004e004f80278014e0bfe005381538014e06f202da8027c0004009f00170027c008c009f06590027c00a4009f00270027c1124009f01d90027c110c009f05010027c130c009f096d0027c1954009f04bd0027c0efc009f08130027c14e4009f05c70027c013c00a7015b0029c1ba400a708350029c0ebc00a701fd042b4009e00020027800b8009e0052002784288009e0c82002783238009e0c96002782218009e0046002782808009e0cb2002782618009e0cb6002782988009e0cae002782948009e0eee002784b68009e0caa0027825e8009e077e002784998009e1026002782888009e004e005382b08014e0bfe005381b88014e0b0a005381568014e00aa005382e38014e0fde005381f68014e07a2005382ce8014e00a6006b80ad801ae0716006b8001801ae0e7e006b82eb801ae077a006b80c4801ae0e42006b81d6801ae00e608fc8013c0004004f00170013c00a4004f08510013c1904004f06470013c192c004f04430013c008c004f05010013c1964004f04c30013c196c004f05310013c195c004f05290013c1ddc004f06550013c12f4004f09330013c204c004f04410013c009c00d707ef0035c0b6c00d707150035c0e2c00d702a70035c015400d703d10035c171c00d700530035c045c00d7015b0035c0ef400d708210035c075c00d701d50035c07f400d701a30035c068400d709870035c0edc00d7016d0035c16bc00d708250035c10fc00d703a70035c23440805002780008009e002e002780148009e0882002784288009e0c82002783238009e0c96002782218009e0cb2002780118009e09860027832d8009e0a62002783bb8009e12da0027832a8009e097a002784098009e004e006b8156801ae054e006b816b801ae07a2006b843f801ae0b8e006b843c801ae022e006b8209801ae02b6006b8201801ae00d6006d802a801b600a6006d81de801b61042006d80ea801b603fa006d84c38209200ab0017002ac0a9c00ab084d002ac196c00ab0531002ac195c00ab053d002ac143c00ab051d002ac09fc00ab0545002ac1f5400ab034f002ac0f04009d) (ReplayFast.packedGroup 3 0x5382808014e10260053832c8014e0caa005382158014e00a6006b8255801ae012a006b8017823f2009f05370027c14ec009f05390027c2434009f06330027c18e4009f09330027c005c009f06910027c191c009f064b0027c1f4c009f096d0027c1164009f05010027c14f4009f04550027c1974009f00010027c10ec009f03bf0027c204c009f06590027c1954009f092d0027c171c009f004f0035c015400d7042b0035c014c00d704ab0035c00bc00d7009503ae40156072a00558426824ba00a704af0029c25b400a709330029c005c00a704590029c140400a706590029c130c00a706550029c12f400a708130029c1dd400a706570029c10ac00a701750029c014c00ab092b002ac029400ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3910035c243400d706330035c18e400d706910035c191c00d7064b0035c25b400d704590035c140400d706590035c130c00d706550035c12f400d708130035c195c00d700950035c23f400d707210035c07bc00d701fd044e4014e0722005384868014e0c660053831c8014e12660053800b8014e0d22005383238014e0c96005384b68014e08b2) (ReplayFast.packedGroup 1 0xd7050d0035c142400d709330035c005c00d7050b0035c013c00d7056b0035c056c00d7))))
def a13 : List (Nat × Nat) := [(11,0x1c4060824c0f2030), (19,0x3880fe07e030015e09303a01ac060029), (21,0x1c407f038015c09303e81e405c020), (39,0x1c4078824c0f2030), (41,0x3880ac04981e4060029), (42,0x3880ff07882bc15a093), (53,0x71012607903200c0052024)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f822c8013e0a02004f83ba8013e0cb2004f82618013e0caa004f825e8013e0d82004f80f78013e0b8e004f81df8013e1026004f832b8013e1042004f80dd8013e01aa004f81d28013e0102004f82f78013e007a03ee8026c05d4009b016703ae4005e1266001782158005e0002001780058005e0b8e001780638005e07a6001782558005e01920017829b8005e0a760017829c8005e121a001783198005e0c72001783488005e0c8e001783258005e0fa6001784b68005e08b2001782808005e0cb2001782618005e0a7a0017822a8005e0cba0017832a8005e097a001781df8005e1026001783ba8005e039a001780fe8005e0d86001784508005e0cce001780068005e076a001780bb8005e02ea001782268005e0eba001783398005e075e001780398005e03620017800b80136029e0728800bc114c002f0301000bc14e4002f050b000bc0dec002f093d000bc0e74002f08eb000bc0b7c002f08e5000bc0b94002f033d02ae400360cb2000d84998003608b2000d8261800360856000d8409800360cb6000d80f38003603c2000d807280036127e009a8005c14f4001709330005c1154001705370005c14ec001705390005c2434001706330005c18e4001706910005c191c0017064b0005c1f4c001700090005c197c0017096d0005c1164001705010005c1964001704c30005c196c001706570005c0b44001703970005c0004001703990005c1954001704bd0005c0efc001708130005c14340017050b0005c14240017052b0005c24b4001708470005c099c0017056b0005c0ef4001700cb0005c0284001703d30005c224c001702170005c112c001701590005c1bcc001701fd0005c214c001701e10005c194c001703a70005c2334001709150005c23d4001705350005c0b1c0017032b0005c1014001702950005c1e4c001705410005c1ecc001705490005c04c4001702310005c1bb4001702e902264000612da0001832a80006097a000181df80006126600018409800060cb60001832c800060cae00018486800060c660001831c800060a7a0001829d800060a7200018286800060a1600018284800060a6e000180008002e002e000b83488002e08aa000b821d8002e08b2000b83238002e0cba000b82618002e0a02000b83258002e0fa6000b80278002e0ad6000b80268002e0b8e000b82958002e108e000b81338002e077a000b80298002e00d6000b80098002e0382000b806e8002e0de6000b80df8002e11fa000b81d88002e03e2000b82258002e0766000b80b08002e00da000b82158002e11ee000b80488002e071a000b83b28002e04ee000b813a8002e06fa000b81508002e0432000b81e98002e07de000b800580036001a007f8091801fe080a007f8226801fe08a2007f8188822ca00db06570036c14ac00db065b0036c0b4400db03950036c14cc00db08810036c09e400db02970036c238c0bc1006b8029801ae0cae006b8000801ae1266006b800b801ae0876006b8026801ae0b8e006b8133801ae108e006b8295801ae0a1a006b8284801ae0a16006b8027801ae0ad6006b829b801ae0a76006b829c801ae121a006b8319801ae0c72006b8348801ae0c8e006b8325801ae0fa6006b84b6801ae08b2006b8280801ae0cb2006b8261801ae0a7a006b822a801ae0cba006b81df801ae1026006b832d801ae03ae006b80e6801ae03fa006b8390801ae1036006b83ae801ae075e006b8374801ae00d6006d8215801b610fa006d8299801b6052e006d83d98212200d7050d0035c142400d709330035c142c00d7056b0035c196400d704590035c130c00d7065b0035c195c00d702d10035c204c00d7016f0035c22a400d7060b0035c069c00d701e10035c0df400d7044f0035c0edc00d703a70035c206400d703d30035c002c00d708b302024014e0002005384998014e002e0053821d8014e009a005382e38014e108e005381de8014e0a1a005382848014e0a16005380278014e0ad6005384b68014e08b2005382808014e0cb2005382618014e0caa0053825e8014e077e005384098014e0cb6005380b48014e0c12005380e68014e03fa005380f38014e0782005380728014e1102005384b9810aa009b050d0026c1424009b09330026c005c009b050b0026c013c009b056b0026c25b4009b04590026c1404009b06590026c130c009b00010026c10ec009b06550026c12f4009b08130026c195c009b00530026c2204009b03c10026c013400d7074f0035c07bc00d701fd0483401360002004d849980136002e004d821d8013600a6004d8440801360782004d832d8013604f2004d829980136072a004d8286801360a12004d828580136009e004d82b58013602b6004d81c8801360a6e004d829d801360a72004d8486801360c66004d831c801360d22004d8323801360c96004d83e9801360012004d84b68013608b2004d8280801360cb2004d8261801360a7a004d822a801360cba004d832a80136097a004d8409801360cae004d803580136071a004d8026801b60eba006d80d8801b6015a006d8039801b603fa006d80c4801b603ce006d80f2801b606f6006d81da801b602da006d81d3801b60516006d8226801b60536006d8468801b607a6006d8202801b60006006d8096801b607de006d82ed81142009b00010026c24cc009b00170026c10ec009b00530026c2204009b03c10026c1434009b05090026c142c009b004f0026c15ac009b015b0026c0e44009b05370026c14ec009b05390026c2434009b06330026c18e4009b06910026c191c009b064b0026c1f4c009b096d0026c1164009b05010026c1964009b04c30026c14f4009b04550026c1974009b06550026c12f4009b03bf0026c204c009b06570026c208c009b01610026c1c84009b00270026c1c7c009b01ef0026c07dc009b01fd0026c1d64009b04fb0026c0704009b01bb0026c113c009b00d10026c0354009b05c50026c17cc009b06f70026c1054009b004d0036c0dec00db066f0036c02dc00db09650036c176c07dd) (ReplayFast.packedGroup 3 0x5180fb801460d820051804d8014606fa00518027801460762005180ae801460896005180288014e037e005381d28014e0bde005381f78014e093e005380918014e080a005382288014e0a6a0053812b808f200a3037d0028c24cc00a304530028c14f400a304550028c14dc00a3053b0028c14e400a3090d0028c18cc00a306390028c1a4400a306470028c192c00a307d30028c002400a3065f0028c196400a3096d0028c116400a304c30028c196c00a306570028c0b4400a306550028c145c00a305130028c143c00a303bd0028c034400a301af0028c0b1400a305f30028c194c00a3026b0028c014400a7033b0029c151400a704050029c239400a705350029c0cbc1005004f84b68013e1266))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x518319801460c7200518348801460c8e00518325801460fa60051832a8014610260051825e801460016005182e380146002e0051846c80146009a0051800080146018e005181e980146095600518064801460a020051832c801460986005181df801460eea0051832d801460cae00518288801460a2a005180ed801461116005180488014603e2) (ReplayFast.packedGroup 1 0x14612da005184998014608b200518215801460a7a0051822a801460cba0051829b801460a760051829c80146121a))))
def a14 : List (Nat × Nat) := [(0,0xe2024c0f2030), (5,0x7101800af054824c0f202d), (6,0x7102f812c07e030015809303a01b0048015), (11,0x1c40bc83a81800b805782b0126079), (38,0xeac70303e81b40cc02d), (39,0x38817d0bc030015009304881e40d0024), (40,0x1c407503001700af056024c0f206b), (54,0xe203f01d40af05682a412602e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f8325801fe114e007f8323801fe06de007f8320801fe1136007f82f0801fe0dd2007f831d801fe10a6007f83d4801fe0faa007f8162801fe0c6a007f81da801fe0cc2007f8148801fe11ca091a803ec00f400fb0501003ec196400fb04c3003ec0e2c00fb0001003ec25b400fb0655003ec12f400fb03bf003ec204c00fb0775003ec14f400fb0823003ec14ec00fb0539003ec14dc00fb08bb003ec10c400fb063b003ec1e6c00fb0799003ec01ac00fb0641003ec19bc00fb03eb003ec191c00fb0123003ec192c00fb0901003ec19f400fb04a1035b400f60a02003d832c800f60986003d81c8800f601ea003d81d6800f60a82003d829f800f60716003d8000800f60caa003d825e800f60eea003d80f5800f60d82003d801e801f60862007d8035801f607d6007d80918240200d705370035c14ec00d705390035c22ec00d7063b0035c190400d706470035c192c00d707d30035c002400d704350035c0e2c00d708130035c196400d706570035c195400d7053d0035c096c00d702530035c092c00d703cf0035c100400d704110035c033400d704330035c1ccc00d7036f03bf400f603d6003d832a800f61026003d825e800f611b2003d8280800f60cb2003d8261800f60cb6003d8298800f60002003d84b6800f60a6e003d829d800f60a72003d8486800f60c66003d831c800f60c7e003d8322800f60912003d83b4800f60c9e003d8064800f6018e003d8006800f6007a006b833b801ae114e006b81b7801ae1136006b82f0801ae03b2006b83ea801ae07260052801ec1964007b04c3001ec076c007b00910029400360002000d832a80036097a000d81df800361026000d8006800f600fa003d801e806ea00a701f70029c084c00a708130029c196400a706550029c005c00a703dd0029c0f6c00a703c70029c0dbc00a7024b0029c0f8c00a703cb0029c03b400a701af0029c04ec03fd0017832c8005e0caa0017812a8005e049a0017812d8005e07ce001781f28005e01d600178024817ca001b038b0006c1954001b04bd0006c0efc001b08130006c195c001b049f0006c21b4001b01230006c101c001b025501ed4002e0002000b84b68002e0caa000b825e8002e077e000b84998002e1026000b83ba8002e0cb2000b832b8002e0a22000b828a8002e08b2000b82158002e0986000b82808002e0016000d82e380036018e000d82558003607a6000d800b800360a3e000d82968003607de000d80068014e1116005380b38014e0122005380f58014e03e2005380fe8014e0d820053804d8014e009e0053824f8014e06fa0053803e8014e080a0053811e8014e07160053812b8014e10da0053809181142001b065b0006c0004001b03990006c195c001b02d10006c24cc001b042b0006c002c001b05c70006c0324001b04530006c1954001b00170006c0af4001b00510006c14b4001b03ef0006c031c001b03d30006c12ac001b05370006c14ec001b05390006c2434001b06330006c18e4001b06910006c191c001b064b0006c1f4c001b096d0006c1164001b05010006c1964001b04c30006c14f4001b04550006c1974001b04bd0006c0efc001b08130006c208c001b06670006c014c001b053f0006c0ebc001b07f70006c19cc001b004d0006c003400d701bb0035c013c00d709650035c1ebc00d701dd03374003612da000d84998003608b2000d8280800360cb2000d8261800360caa000d825e800360eea000d80e68003603fa000d800681b0a00a7065b0029c000400a703990029c195c00a702d10029c24cc00a7042b0029c002c00a705c70029c032400a704530029c195400a700170029c0af400a700510029c14b400a703ef0029c148c00a705210029c12ac00a705370029c14ec00a705390029c243400a706330029c18e400a706910029c191c00a7064b0029c1f4c00a700090029c122c00a7096d0029c116400a705010029c196400a704c30029c0e5c00a704bd0029c0efc00a708130029c1dd400a7085b0029c19d400a703ad0029c06c400a700ad0029c053c00a700730029c1ca400a701cd0029c07f400a706c30029c001400a7000d0029c112c00a703b50029c05dc00a708eb0029c0c8c00a702df022640146072e005182a0801460a86085a800bc24cc002f042b000bc0004002f000b000bc171c002f00c7000bc0f4c002f00c9000bc114c002f04ab000bc14dc002f053b000bc14e4002f090d000bc18cc002f0639000bc1a44002f0647000bc192c002f07d3000bc25b4002f0459000bc1404002f0659000bc130c002f053d000bc1154002f065d000bc196c002f0657000bc0b44002f0397000bc0e64002f0655000bc12f4002f03bf000bc204c002f0775000bc208c002f0517000bc144c002f0511000bc005c00a305410028c150c00a303b30028c09ec00a303350028c175c00a307f70028c174400a3085b0028c242c00a307ad0028c149c00a3038f0028c113c00a302230028c14d400a304150028c101400a300eb0028c012400a300510029c072400a701cb0029c075400a701fd0029c1b0c00a700810029c16f400a7049f0029c128c00a7037b0029c19bc00a703ef0029c19f400a7023b0029c04f411190051832a801460cae00518161801460a7a005184998014608aa0051829b801460a760051829c80146121a00518319801460c7200518348801460c8e00518325801460fa600518004801460cbe005184b68014608b200518280801460cb20051826180146097a005181df8014610260051832d80146106a005180dd80146009e0051832980146130e005182e08014606da0450800bc24cc002f042b000bc002c002f05c7000bc14dc002f053b000bc14e4002f090d000bc18cc002f0639000bc1a44002f0647000bc192c002f07d3000bc122c002f096d000bc1164002f0501000bc14f4002f0455000bc1974002f0655000bc12f4002f0813000bc195c002f00170028c236400a300510029c199c00a708fd0029c19d400a701570029c09ac00a708550029c20d408b5) (ReplayFast.packedGroup 3 0x531001ec0004007b0399001ec0b6c007b0561001ec0b74007b0655001ec12f4007b03bf001ec204c007b003d003ec12ac00fb007b003ec10c400fb01bb003ec01ac00fb012301f5400f60caa003d8409800f6097a003d846c800f60a02003d832c800f60986003d832d800f60016003d8298800f60cae003d8294800f60722003d807a800f60bca003d81d6800f60a82003d829f800f605a2003d8499800f60002003d81cc800f605b6003d82b0800f605ba003d84b6800f6077e003d829b800f60a76003d829c800f6121a003d8319800f60c72003d831f800f60c8a003d8244800f60ed2003d8327800f60a2e003d8289800f6007a007d803e801fe0192007f8063801fe1142007f847e801fe0cee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53b0035c14e400d705370035c22ec00d704310035c18ec00d7006b003cc1e6400f30641003cc0fac00f3066f003cc191c00f30123003cc192c00f3003f003cc1b0c00f3049f003cc128400f30401003cc19f400f30255003cc221c079d003f825a800fe00f2003e801ec1404007b0657001ec002c007b0529001ec196c007b02d1001ec24cc007b) (ReplayFast.packedGroup 1 0xd701fd0035c071400d705010035c196400d704c30035c0e2c00d700010035c25b400d706550035c12f400d708130035c1dd400d7053d0035c208c00d7))))
def a15 : List (Nat × Nat) := [(5,0x3880c005782b0126079), (6,0x1c40bc04601c00c1050824c0f2074014806402a010), (11,0x38813a060828412609103d00f0054018), (30,0xe205e015e0ac04981f40f2029), (31,0x11804c01600700310148094040019), (40,0x7883ac17c0bb05802bc14c093), (41,0x38817d08083801820a104981e80f207001e00a8030010), (53,0xe205e42020e006082b014209303e81e4058029)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x781df8001e006e000781a38001e0762000780298001e035e0007822d8001e07c60007816e8001e0ac200078003801ae0716006b823e801ae0102006b8044801ae0396006b80f7801ae005a006b80dd801ae028201e4801bc1954006f0813001bc24cc006f096d001bc0004006f0397001bc002c006f0395001bc2204006f03c1001bc1964006f04c3001bc0ee4006f0055001bc1784006f03b3001bc0cb4006f0541001bc25a4006f0543001bc22bc006f065b001bc0e64006f0837001bc0e34006f0657001bc0b44006f0051001bc0e3c006f0083001bc1484006f0533001bc01ac006f00370045c0e2c011700530045c1cd4011701af022d4020e0a02008381cc8020e097a008381df8020e09c2008380d88020e11b2008380a78020e03fa008383948020e03ce008380f28020e000e0083807d8020e019e008380bd805e200d703a30035c002c00d703950035c196c00d705330035c09e400d700010035c0e6400d7096d0035c220400d700550035c178400d7032d0035c0a2400d7037d0035c195c00d702d10035c014400d7038f0035c20dc00d7038d0035c150c00d708af0035c150400d709690035c230400d7037f0035c195400d704bd0035c00dc00d700530035c06bc00d703e30035c001c00d7002d0035c022401010053832d8014e0002005381cc8014e0cae005381688014e12da005380058014e11020053802a8014e0bc2005380288014e071e0053841b8014e071a005382a18014e115e005382a08014e12d20053819a8014e0766005381dc8014e0a02005381e08014e072a005381cb8014e0caa0053825e8014e077e005384998014e10260053832c8014e0e52005380038014e07c600538076800f2006f065b001bc002c006f0001001bc0e64006f096d001bc2204006f0055001bc1784006f0837001bc1484006f0395001bc14cc006f0279001bc0cb4006f0289001bc1504006f0969001bc0cd4006f03b3001bc195c006f02d1001bc2304006f03b9001bc0efc006f0933001bc204c006f03b1001bc00dc00a703490029c1cd400a7030901bb400f60a02003d81cc800f6077e003d8410800f60e52003d8108800f6000e003d844b800f60c22003d8067800f603320194801bc0ee4006f0001001bc0e64006f096d001bc0efc006f0933001bc204c006f090d001bc18cc006f0639001bc18fc006f050d001bc142c006f0509001bc0ec4006f015d001bc055c006f0349001bc23f4006f0321001bc192c006f0377001bc1984006f02ff001bc0be4006f07ab001bc20cc0b91000b832d8002e0cae000b81688002e072e000b80008002e0732000b84b68002e0caa000b825e8002e077e000b84998002e1026000b832c8002e0a72000b8005800de0a5200378298800de05ba003782b0800de05b6003781c5800de006e003d82e3800f6108e003d8133800f601ee003d81de800f60dd2003d84a4800f606f2003d81d7800f6066e003d8192800f60772003d82f4800f610e6003d83dd800f60526003d82fd800f6068e003d83f0800f60986003d81c9800f606fe003d81d1800f6071a003d801e8014e1176005382188014e08720053831d8014e126a005380768014e03b2005383208014e12b2005383238014e0ade005382bb8014e0c96005381098261a007b03a3001ec24cc007b096d001ec204c007b03bf001ec195c007b0529001ec0004007b0399001ec196c007b0531001ec1584007b02db001ec0de4007b05e9001ec1404007b0659001ec130c007b03b9001ec0dec007b02dd001ec0e2c007b0775001ec1954007b050b001ec1424007b003d0029c0e1400a7021b0029c0bfc00a702f90029c1f2c00a708030029c1edc00a700530035c003c00d703d70035c1e2c07b1000f8007800b200a706590029c076400a706550029c03b400a704c30029c204c00a7090d0029c18cc00a706390029c18fc00a706450029c122400a702030029c07a400a706110029c1ebc00a708a1047d400f60a02003d832c800f60986003d81bd800f60cb6003d8298800f61266003d832b800f60a52003d8000800f60732003d816e800f60716003d816d800f60ac2003d84b6800f60caa003d825e800f61026003d829d800f60a72003d829b800f6007a005383258014e0fa6005380048014e00d60053847e8014e09ca005380ba8014e0336005384298014e03b2005380f48014e00a600838007800b200d706590035c130c00d7038b0035c000400d708130035c076c00d7088b0035c07a400d700530035c003c0059003d81bd800f6077e003d8486800f60c66003d831c800f60c7e003d8323800f60c82003d831d800f60c6a003d848d800f6124a003d8007800f60432003d8016800f60cc2003d80e181bca006f0001001bc25b4006f0933001bc00dc007b05e9001ec10dc007b00c9023f400de0016003781c8800de01ea003781d6800de0cae00378294800de0cb600378168800de126600378298800de0002003781cc800de05b6003782b0800de05ba003784b6800de0caa0037825e800de1026003783ba800de0cb20037829e800de10460037829d800de0a720037829b800de098600378280800de007a00378108800de03fa00378035800de019200378063800de095600378450800de0d860037803e800de006e0083803f8020e0c6a0083831d8020e0c82008383238020e0c96008383e88020e0fa60083847e8020e0012008382748020e0362008383998020e078a008380768020e03b2008383c68020e03fe0083800d8020e09b60682803fc246c00ff025b0492400de093e00378250800de00f20037801b801fe0c6a007f8325801fe0c76007f83238190200fb0659003ec130c00fb0813003ec14f400fb0823003ec14ec00fb066f003ec1e640d010079848d801e604aa08c6801bc1954006f04bd001bc0efc006f0813001bc1dd4006f0659001bc14f4006f053b001bc14e4006f0537001bc1f4c006f08fd001bc19f4006f0009001bc13a4006f01b1001bc053c006f0073001bc00dc00f30733003cc03b40e2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5e10003c1504000f05430003c0ecc000f032d0003c0cd4000f08370003c0144000f09690003c22bc000f02890003c1484000f038d0003c0e3c000f00830003c001c006f022d001bc08bc006f0735001bc0d1c006f045b001bc0ec4006f00ed001bc06bc00790007832a8001e1026000784998001e12da000780008001e072e000780058001e072a000784408001e07820007832c8001e0986000781dc8001e00aa000782f08001e0766000781968001e0a82000784b48001e0a86000784578001e0cb6000781cc8001e106e000781c68001e0cae000781688001e00a2000781c78001e0106000782998001e04f2000781448001e06fa000782908001e066a000784608001e06fe000782808001e097a) (ReplayFast.packedGroup 2 0x37832c800de098600378409800de0e9e00378390823f2000f06590003c130c000f000b0003c2204000f03c10003c196c000f02790003c14cc000f03950003c195c000f02d10003c0e5c000f00010003c0e64000f096d0003c1954000f04bd0003c24cc000f08130003c0ee4000f00550003c2304000f))))
def a16 : List (Nat × Nat) := [(3,0x3880f1057824c0fa079), (5,0x1c405782b0126079), (7,0x110048014006202d010004401c008), (27,0x6af0e205f012607d03d01d00e2066), (60,0xba00c1050824c038010), (62,0x36d87102f80fc070024c0fa074), (63,0xba00c1050824c030010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bf000cc25b400330517000cc144400330527000cc175c00330547000cc09dc003302c1000cc002c003300c5000cc0eec00330813000cc008c003304bd000cc06ec00330159000cc0144003302dd000cc0e2c0033001d000cc15cc003301b3000cc035c003304fd000cc06740033004f000cc004c00330395000cc152c0033028b000cc0e4c00330273000cc0dec003303ad000cc1964003300e9000cc1dd400330383000cc0f1c003305b1000cc0104003301eb000c4014607a60051839c8112a00330001000cc067400330659000cc002c003300c5000cc013c003304c3000cc0e540033065b000cc14cc00330399000cc146400330517000cc144400330657000cc14ac00330527000cc0efc0033096d000cc175c0033054b000cc0a2c00330541000cc14fc003303bb000cc001c00330813000cc006400a301e10028c243c00a308c301e44010609820041824f801060082005180f5801460d6e00518252801460e42005180258014603c20051809781b92009f096d0027c24cc009f04590027c007407c1003d824f800f60982003d81c3800f600c6003d80248015a0047000b0011c0004004700b10011c0314004703950011c196c004705330011c0e64004705c70011c1464004705170011c1444004706570011c14ac004705270011c0efc0047096d0011c175c0047054b0011c0a2c004703930011c1954004705470011c09dc004702c10011c0e3c004702870011c09cc004706590011c03a4004700070011c12f4004709330011c0714004701cf0011c02a40047037f0011c008c007b0029001ec0074007b0739001ec08cc007b0215001ec0874007b044b001ec169c007b03ef001ec1014007b0125001ec10540063006303d1400a607a6002982b080f6a0047000b0011c0004004700c50011c195c004706550011c171c004705190011c0e640047052b0011c0efc0047096d0011c145c0047065b0011c14cc004705110011c149c004705d70011c151c004702770011c0b04004703950011c152c004702870011c09cc004709330011c0eac004700230014c0484005301230014c00a4006302330018c0f540063021901e3400a605ba002984a980fba004703ab0011c0e540047065b0011c14cc004700010011c0e64004705c70011c1464004705170011c1444004706570011c14ac004705270011c0efc0047096d0011c175c0047054b0011c0a2c004703930011c1964004706550011c002c004700e90011c001c004700b10011c151c004702770011c0e3c004701cf0011c02a40047037f0011c0714004700c50011c0b04004702870011c09cc004703ad0011c14fc004703bb0011c12f4004709330011c008c005302dd0014c254c005305a70014c21e4005303ef0014c1054005304050014c01a40f45002381d58008e03fa002380ea8008e0002002384b68008e0caa0023825e8008e077e002384098008e0eea0023832c8008e0a7a0023829d8008e0a720023829b8008e0716002381198008e07c20023848d8008e07be002382618008e0e420023803e8008e0c6a0023832e8008e0c76002383208008e0c8e002383258008e0fa60023847e8008e1036002380d88008e0d960023838b8008e09b20023844a8008e0cfa002380cf8008e024e01428005c196c001705330005c0e54001700070005c0004001703990005c25b4001709330005c204c001706590005c195c001706550005c14f4001705110005c143c001704470005c10ec001708510005c130c001707770005c14a4001702dd0005c1584001706410005c0e2c001704410005c191c0017002b0005c192c001708410005c2134001704430005c002c004705c70011c14640047001d0011c23340047059d0011c0f44004705450011c151c004700310011c0eb4004702730011c008c005301d50014c07f4005309870014c050c005308250014c04a4005304030014c1d2c087d002381bd8008e000e002384b68008e088e002382808008e0cb2002382618008e0caa0023825e8008e077e002384098008e0cae002380098008e1056002384748008e087a002383908008e0432002380f58008e07da00238091821b2001700070005c1954001709330005c10ec001706570005c14a40017096d0005c111c001707770005c0004001703990005c196c001705330005c1584001702dd0005c0e2c0017002b0005c2104001704430005c1104001705010005c12f4001703bf0005c204c001700870005c0334001703d10005c1c9c001702550005c0934001703ed0005c2544001701230005c07140375000784b68001e1266000781cb8001e0016000780038008e004604588003c013c000f05c70003c002c000f03970003c0004000f09330003c1434000f050b0003c1424000f00070014c00f4005300290028c0f4c00a300cd02b54013e0016004f832d8013e0cae004f81688013e072e004f84b68013e077e004f84238013e107e006c801ec1434007b0509001ec24cc007b0007001ec142c007b0397001ec002c007b0029001ec15ac007b0501001ec1964007b04c3001ec2204007b03c1001ec196c007b0279001ec14cc007b0395001ec195c007b02d1001ec0004007b0399001ec25b4007b0813001ec22f4007b05c7001ec021c007b0051001ec079c007b01fd001ec00f4009f004f0029c0e8c00a7038d0029c183400a7028d0029c0edc00a7022f03d640146072a005181da8014602da0051814480146043e044c801ec1434007b0509001ec24cc007b0007001ec142c007b0397001ec002c007b0029001ec15ac007b0001001ec0e64007b08bd001ec171c007b0087001ec1404007b065b001ec09e4007b0881001ec14cc007b0395001ec195c007b02d1001ec25b4007b0655001ec12f4007b03bf001ec204c007b053b001ec14dc007b01fd001ec20d4007b01bb001ec013c007b045b001ec0e94007b038d001ec0d54007b05ef001ec0a2c007b028d001ec238c007b03ef001ec0884007b02bd001ec048c007b0293001ec1144007b0359001ec1b9c0bf1) (ReplayFast.packedGroup 3 0x41828c8010607320041829580106077e004184b6801060a2e0041832d801060a6600418288801060a4e004182eb801060a8e0041813b8010605820041813980106126600418028801060ac20041800e8010607b6004181ea8010602460041810c80f1a00330023000cc002c00330001000cc0314003305c7000cc146400330399000cc195c0033052b000cc0efc0033096d000cc145c0033065b000cc14cc00330511000cc149c003305d7000cc151c00330273000cc0eec00330655000cc12f400330933000cc204c003301bb000cc056400330051000cc0074003303d5000cc08640033065b000cc14cc00330933000cc195c00330655000cc171c00330519000cc000400330399000cc14ac0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bf000cc25b400330517000cc196c00330533000cc144400330527000cc175c00330547000cc09dc003302c1000cc09cc003303bb000cc002c003304bd000cc24cc00330813000cc031400330023000cc00640083082b0020c20a4008300290020c00740083021501f74006600320041800580106000200418062801060cae0041832a801060b8e) (ReplayFast.packedGroup 0 0xcc195c00330655000cc171c00330519000cc000400330399000cc14ac0033))))
def a17 : List (Nat × Nat) := [(3,0xe202bc126079), (5,0x1c4056824c0f202e), (12,0x3880ad04981e40e2028), (20,0xbe05e02e01600930480180080010), (24,0x8c02600b003801b807c03a019), (30,0x23803b00f807403200c), (39,0x71015a0a904981f00f2010), (40,0xe506002e01600a90498120080010)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d801680146035e005181d18014608b6005181a380146068203428011c2434004706330011c18e4004709330011c1a44004706470011c192c0047050d0011c14240047050b0011c15ac004706590011c25b40047004f0011c130c004700010011c007c004703810011c0dec004706550011c03a4004700070011c0e64004704bd0011c0efc004708130011c195c0047095f0011c008c00a309870028c014400a700a90029c02d400a700b30029c073c00a7086d0029c00b400a703ef0029c044c00a702190225401461266005184b680146009e005181c0801460002005181cc801460caa0051825e80146077e0051840980146076e0051808a80146068e005180dd801460746005180e1800b2009f05e9023f400460cb6001182998004612660011832b800460caa001182e3800460a32001180008004607320011829580046077e001184b6800460a2e00118288800460a4e001182eb800460a8e0011813b8004605820011816e8004607160011816d800460ac20011800580046003a0011800f8004607020011800c80046072a001182a580046050e001181be800460cb20011814580046059a001181c98004604e6001181bd800460586001181c7800460a820011829f8004607760011807480046000e00118409800460022004f823b8013e06f2004f81e28013e009e005180f48014603e6005180168014601520051808480146021e0051808980146076e005182388014608d2005182308014606c20051818e801460e960051810c8098a009f03c50027c229c009f00090027c1964009f04c30027c0e2c009f00010027c007c009f03810027c1954009f00e90027c001c009f096d0027c204c009f05370027c14ec009f05390027c2434009f06330027c18e4009f063f0027c1914009f04890027c1da4009f064f0027c1e64009f066d0027c013c00a300a90028c0edc00a300410028c0d8400a306770028c0ea400a301910028c250c00a304710028c242400a30229020c4013e0702004f81bd8013e0caa004f825e8013e077e004f84098013e0cae004f84868013e0c66004f831c8013e0c7e004f83228013e0912004f829c8013e0a6e004f805a8013e0166004f80e78013e005a004f83cd8013e0226004f833d8013e08c2004f83358013e0432004f808e8013e10da03f68008c1964002304c30008c196c002305330008c24cc002306570008c1954002305c70008c1464002300010008c0e640023052b0008c0efc0023096d0008c145c002305110008c149c002305d70008c151c002302770008c0b04002302dd0008c0e2c002305610008c002c0023001d0008c007c002303810008c0064002303950008c152c002302870008c0df40023028b0008c0e4c002302730008c0dec0023038f0008c1534002303bb0008c03a4002300070008c204c0023050b0008c1424002308410008c008c002300110027c11f4009f08530027c1e34009f03a70027c03ec009f04670027c1d2c009f08090027c105c009f08610027c092c009f02f50027c086c009f03470027c0ba4009f02eb02ee400460002001181cc80046000e00118005800460cb20011832a8004601d2001181df8004612da0011828b800460cb600118299800460a220011832b800460b8e00118295800460a3200118293800460bae001182a3800460a960011813b80046071e001181398004606f6001181ca800460516001181c980046050e001181be8004600320011800e80046003e001184998004605820011816e8004607160011801180046108200118261800460702001181dd80046097a00118409800460022004f81db8013e068e004f81d18013e005a004f81018013e0386004f80208013e009e005180ec80146035e005182bc81e32009f00190027c0efc009f096d0027c145c009f065b0027c14cc009f05110027c195c009f05c70027c14ac009f05190027c149c009f05d70027c0eb4009f03bb0027c1954009f04bd0027c204c009f014b0027c255c009f01b100df4010609860041827b81dc2002300010008c0e64002300070008c002c002306590008c1954002300e90008c0efc0023096d0008c145c0023065b0008c14cc002305110008c195c002305c70008c14ac002305190008c149c002305d70008c151c0023054b0008c09dc0023038f0008c09cc0023037b0008c0e540023028b0008c0e4c002302870008c0df4002300190008c00740023001f0008c24cc002302c10008c0b740023038b0008c008c002308410008c0e04002303ad0008c0eec002300a90008c02d40023020b0008c02cc002301cf0008c00b4002301130008c0104002300d70008c06bc002301b10008c255c002304650008c086400210041832a80106097a004181df8010610260041832c80106037e0041844b82612004703810011c07a4004701f30011c00b4004700a90011c0e8c004703b701a3400760032001d832b800760caa001d82e3800760a32001d8000800760732001d829580076077e001d84b6800760a2e001d832d800760a66001d8288800760a4e001d82eb800760a8e001d813b800760582001d81d6800760016001d8499800760cb2001d802780076003a002381e98008e1236002380148008e07ba0023831a8008e10820023831d8008e07c6002383208008e03b2002380d78008e0c8e002383258008e12c6002381098006a003b05c7000ec013c003b0019000ec195c003b0655000ec1464003b0001000ec0e64003b052b000ec0efc003b096d000ec145c003b065b000ec14cc003b0511000ec149c003b05d7000ec151c003b0277000ec0b04003b0395000ec152c003b0287000ec09cc003b0933000ec204c003b053b000ec14e4003b050d000ec142c003b0509000ec14dc003b001d0011c1ce4004702330011c08ac004702150011c08d40047021d0011c087c0047056b0011c0144004705a70011c0fbc004703470011c0d0c004704050011c1134004707e70011c0494004703410011c0ddc004701310011c0ea40047030b0011c0c540f1d) (ReplayFast.packedGroup 3 0x2380118009608a20025802880096076e002580548009601ce002580818009603e6002580ef80096005a002580d7800960362002581c580096004a0053822d8014e11fa0053843f8014e0672005380ed8014e0ee20053827c8014e082a005382278014e0be60053802d803fa00a303470028c0c240691002d8286800b60a12002d8499800b60032002d8285800b612da002d8027800b60022002d82b5800b60016002d8000800b6003a002d800f800b60702002d81ca800b60cb6002d8299800b60b8e002d828c800b60732002d828b800b60a22002d832b800b60a56002d8293800b6077e002d82eb800b60a96002d8143800b606fa002d82a3800b604e6002d81bd800b60caa002d8059800b603be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11828b800460a1a00118285800460a2200118284800460b8e00118295800460a3200118293800460776001182eb800460a8e001181d6800460a960011813b8004604e60011814580046050e001181c7800460726001181be8004600320011800e8004607020011800f80046009e00118261800460022002383488008e0ad6002383238008e0c96) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1180058004601d20011832d800460a66001181ca80046000e00118000800460732001184b680046077e001184998004610260011832b80046121a00118319800460c72) (ReplayFast.packedGroup 0 0x11832c800460caa))))))
def a18 : List (Nat × Nat) := [(8,0x1c4056824c0f2028), (32,0x5f010007d03c81bc0d603b), (39,0xfc04981f00e0040), (40,0x3c41dc0ec0740384160070)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17829c8005e121a001783198005e0c720017831f8005e0c8a001782448005e0ed20017829e8005e014e0017800b800760052001d833f8007608f2001d823e8007607ea001d8126800760cba001d80d780076031e001d80c580076082e001d83ae800760066001d80ab81c5a002f0001000bc0e64002f000b000bc0044002f00c1000bc24cc002f096d000bc030c002f004f000bc0014002f0655000bc195c002f0529000bc2104002f0019000bc196c002f0533000bc1ddc002f02dd000bc0e2c002f0659000bc130c002f00e9000bc0034002f03e3000bc0ff4002f0255000bc0934002f040d000bc107c002f012d000bc01240b6d000d8000800360732000d8005800360022000d8060800361266000d84b6800360186000d802780036000a000d832a800360cae000d8294800361082000d800c800360cb6000d829980036077e000d8003800360722000d8069800360bc2000d83ea800360726000d83bb8003605ba000d81c58003605b6000d82b0800360a02000d832c800360986000d807480036097a000d8409800360eea000d829d800360a22000d829b8003603b2000d80d780036003a000d812a80036049a000d83778003600ea000d80af800360b3a000d82b780036071a000d810280036041e000d8108800360d72000d80068005a003b0655000ec06bc003b0001000ec0e64003b000b000ec0044003b00c1000ec24cc003b096d000ec030c003b004f000ec0014003b0657000ec14a4003b0841000ec0064003b0501000ec12f4003b03bf000ec204c003b091b000ec0f1c003b0635000ec048c003b063b000ec06fc003b0641000ec07f4003b0647000ec006c0c950019832d800660a6600198499800660eee0019832b800660a520019816e80066071600198409800660cb20019832a800660e4e00198129800660496001980148006607c6001981e4800660efe03ca8002c24cc000b096d0002c0004000b000b0002c0044000b00c30002c013c000b05010002c1964000b04c30002c1954000b00710002c0e44000b00e90002c12f4000b03bf0002c204c000b07750002c195c000b090d0002c18cc000b06390002c14f4000b053b0002c14e4000b05370002c1a44000b04550002c191c000b065d0002c192c000b07d30002c00140033045b000cc0064003b01af000ec063c003b018b000ec1d74003b0157000ec12bc003b0835000ec1c5c003b0729000ec1b0c003b01fd000ec0dec003b0039000ec006c003b03ef000ec176c08a10005849980016001600058000800160022000580608001607a6000584b680016018600058027800160a020005832a8001600e2000581c8800160cb60005829980016097a000581df800160cae0005829c800160a6e0005842680016003a000581d88001611d60005822580016003e00058228800160bda0005809080016038a000580e580016061e000582f78001607de000580028008e01020023801f8008e0716002380378008e10f20404800fc24cc003f084d000fc0074003f08eb000fc112c003f0657000fc196c003f02d5000fc0f14003f000b000fc0004003f0011000fc0304003f03d3000fc030c003f0533000fc0e54003f0399000fc1964003f0655000fc14f4003f050f000fc0c1c003f036d000fc007c004703450011c17dc0047051d0011c1794004705cb0011c0a1c0047052d0011c0afc004702cd0011c0874004703650011c1014004703a90011c0c6c0fcd001f81b68007e1266001f80058007e0002001f80088007e0182001f81e98007e060e001f84268007e003a001f84758007e0896001f832b8007e0cb6001f816a8007e0186001f81c88007e0a66001f81cc8007e12da001f81df8007e0a7a001f82878007e0666001f81988007e101e001f83ff8007e105a001f82028007e0a5a001f81d48007e063607e6800ec24cc003b000b000ec0004003b0011000ec0304003b03d3000ec030c003b001d000fc0cc4003f001f0011c0db41001001f84098007e1266001f84b68007e0002001f80058007e0022001f80618007e009e001f82808007e0cb2001f82618007e003a001f81da8007e0666001f82268007e0cb6001f82998007e0182001f81e98007e101e001f82028007e0262001f80f08007e03fa001f80fc8007e109a001f829e8007e0a1e001f81988007e0a8a001f83f88007e0caa001f825e8007e077e001f832b8007e08a2001f82f68007e0f36001f82258007e115a001f81828007e0c9a001f849d8007e0c92001f82a98007e05c2001f83498007e10aa001f82278007e0c76001f82968007e020a001f831a8007e07de001f84888007e00de0142800ec24cc003b000b000ec0004003b0011000ec0304003b03d3000ec25b4003b00c3000ec013c003b0501000ec196c003b0533000ec0e64003b0655000ec12f4003b03bf000ec204c003b0657000ec14e4003b0537000ec0074003f0347000fc0144003f0093000fc0e8c003f0301000fc1144003f044b000fc203c003f044d000fc17b4003f0121000fc1014003f012b000fc0754003f030f000fc050c003f05ef000fc01bc07dd001d832b800760cb6001d816a800761266001d8005800760002001d8008800760182001d81e98007612da001d806180076009e001d8280800760a66001d81ca800760732001d832a80076097a001d8409800760a7a001d8287800760682001d82fb800760686001d828e800760746001d818380076060a001d818080076050e001d8228800760896001d840780076089a001d811b80076045e001d82f6800760242001d8202800760256001d82d38007603aa001d80a18007600ca0414800cc24cc0033000b000cc000400330011000cc0304003303d3000cc25b4003300c3000cc013c00330501000cc1964003304c3000cc195400330071000cc03a4003304bd000cc0efc00330813000cc1dd400330657000cc1ed40033045b000cc06bc00330719000cc225c00330211000cc06fc003301c1000cc0e940033007b000cc17bc003306b9000cc00ec07dd) (ReplayFast.packedGroup 3 0x1000ec0e64003b000b000ec0044003b00c1000ec24cc003b096d000ec030c003b004f000ec0014003b0655000ec195c003b0529000ec2104003b0019000ec1ddc003b065b000ec14cc003b0561000ec0b74003b0071000ec1964003b00e9000ec12f4003b0813000ec1dd4003b0029000ec11f4003b03f5000ec0934003b01d9000ec06bc003b0719000ec00cc082d001780008005e0732001780058005e0022001780608005e1266001784b68005e0186001780278005e000a0017832a8005e0cae001782948005e10820017800c8005e0eee0017832d8005e0a66001782b08005e05ba001782808005e00e20017832c8005e01d20017825e8005e077e001784098005e0eea0017829b8005e0a76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x580058001600220005806180016009e000582618001601820005832d800160a66000581cc800160cae0005832a80016000a000d83bb800360a52000d816e800361082000d81c5800360032000d800b80036001a001d81f18007607fa001d812a80076049a001d820680076083e001d84a780076025a001d824f8007600b2060e800bc005c003b) (ReplayFast.packedGroup 0 0x5832c800161266000584b6800160002))))
def a19 : List (Nat × Nat) := [(2,0x1c407882b4126079)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b800d800ae0426002b80fe800ae03fe002b84b7800ae026600b68012c1964004b06550012c0064004b00e90012c24cc004b096d0012c0034004b05e90012c130c004b03b90012c0014004b00070012c0004004b03990012c12f4004b03bf0012c204c004b065b0012c195c004b05390012c145c004b05130012c1444004b07770012c14a4004b05310012c0b6c004b07350012c0dbc004b001f0012c20ec004b038b0012c1fb4004b059d0012c1504004b05430012c1f8c004b07db0012c1744004b06e90012c0b14004b02710012c0d1c004b03a30012c00ac004b08bb0012c10c4004b04390012c18ec004b00250016c0764005b01af0016c1904005b09370016c2564005b06470016c15bc005b05770016c192c005b021304c3400ae001a002b81dc800ae0002002b81cc800ae0cb6002b8298800ae0eee002b8002800ae000e002b84b6800ae0cae002b8294800ae1266002b816d800ae06de002b83f6800ae0fb6002b83f1800ae0a22002b841d800ae0b3a002b82a0800ae0ba2002b8289800ae0a2e002b81df800ae0a72002b82a1800ae0dd2002b8162800ae04e2002b81a3800ae0e6a002b81c5800ae003e002b832c800ae0caa002b800c800ae01d2002b82f4800ae017a002b8015800b604aa002d8126800b605fa002d8016800ee004a003b823e800ee080e003b837d811ba004b002d0012c195c004b05290012c1ddc004b09330012c196c004b05310012c0004004b03990012c0b6c004b000d0012c0dbc004b03b90012c0014004b00070012c25b4004b07ed0012c1f6c004b07e30012c1444004b083b0012c1674004b05410012c1744004b05130012c145c004b03bf0012c14e4004b05430012c1ba4004b02c50012c09c4004b03470012c00ac004b00f30012c1cd4004b02550012c0094007703a3001dc0e2c00770659001dc195400770019001dc03a4007705e9001dc12f400770813001dc048400770039001dc0ff40077000b0206400e603b2003980d7800e6027605768016c1ddc005b09330016c195c005b05290016c0034005b065b0016c14c4005b07350016c00ac005b024d0016c0004005b03990016c0b6c005b036f0016c1964005b096d0016c17a4005b04c30016c0014005b00070016c1954005b005f0016c06bc083d002b8012800ae001a002b81dc800ae0002002b81cc800ae0cb6002b8298800ae0eee002b8002800ae000e002b84b6800ae0cae002b8294800ae1266002b816d800ae06de002b83f6800ae0fb6002b83f1800ae0a22002b841d800ae0b3a002b82a0800ae0ba2002b8289800ae0a2e002b81df800ae0a72002b82a1800ae0dd2002b8162800ae04e2002b81a3800ae0746002b832c800ae0bd2002b8261800ae0caa002b8014800ae07c6002b81e3800ae035e002b84aa8017a004b07770012c24cc004b06570012c14a4004b000d0012c196c004b05310012c1cd4004b038b0012c0004004b03990012c0b6c004b036f0012c25b4004b05e90012c204c004b06590012c1954004b02530012c092c004b025b0012c00a4004b03e30012c0f24004b03cb0012c06bc0f71001984998006612da00198006800660bd200198003800660002001981cc800660cb60019832b800660876001983bb800660a52001982988006605b60019839a8006606de0019800f800660716002a8006c0014001b00070006c0004001b03990006c24cc001b065b0006c195c001b00190006c0034004b052d0012c0094005b043b0016c10a4005b04430016c1ddc005b05310016c0b74005b00cb0016c096c07a10025832b80096003200258006800960a5a00258002800960002002581cc8009612660025832d80096003a002583bb800960a620025816e8009604b6002580118009608660025805e80f72004700c50011c02fc079d001d8286800760a16001d8284800760856001d805f815aa00330005000cc000400330399000cc24cc0033050d000cc142c00330509000cc0064003b001d0011c007c0047042b0011c02fc0ad5001f832d8007e0cae001f83bb8007e0a52001f829881582003b0431000ec02fc08ed00198003800660002001981cc8006612660019832d800660cae0019821d800660882001983bb800660a520019829881582001b00010006c001c001b00050006c007c001b001d0006c0eac001b001900064007e07da001f81f58007e017e03f6800ec0014003b0001000ec0e64003b0933000ec196c003b0657000ec0074003f001f0011c10cc004704530011c1064004700bd0011c1ddc004705290011c14c4004702dd0011c093407b9001f80028007e0002001f81cc8007e1266001f832d8007e0cae001f80628007e0186001f805f8007e079e001f82e38007e0856001f82088007e049a001f82958007e0eee001f829880b72003b0005000ec001c003b0001000ec0e64003b0933000ec196c003b0657000ec10ec003b0429000ec110c003b0413000ec1ddc003b0529000ec14c4003b02dd000ec032c003b024d01e840066000a00198003800660002001984b68006612660019832d800660a6a0019843c80066002e0019821d800660852001982218006604aa0019806580f42002f0017000cc10cc00330453000cc02f40033025501ee4005e018a0017805f8005e079e0017812a810aa001b00690006c048c001b096d0006c0004001b00070006c0014001b00110006c1954001b04bd0006c002c00190011821b80046088e0011805f811fa001b04030006c1004001b00bf02044002e0cb2000b82618002e0caa000b80968002e093e000b80188002e00b2060e8002c0004000b03990002c25b4000b06550002c12f4000b09330002c1dd4000b065b0002c1964000b06570002c14cc000b000b0002c0044000b00c30002c0304000b004f0002c130c000b05010002c0014001b04530006c0f74001b07770006c14a4001b02dd0006c1584001b07270006c0954001b024d0006c0e2c001b04770006c0fdc001b04090006c1064001b012d0006c127c001b00330006c1c940c1d) (ReplayFast.packedGroup 3 0x455000dc108400370655000dc03a40037096d000dc0034003705e9000dc1404003704c3000dc001c003704bd000dc0efc00370813000dc144c00370511000dc0e0c00370515000dc0764003701af000dc006c005704510015c16fc005705710015c093c0057044f0015c0dfc005705650015c1844005701930015c1e1c005703ef0015c082c005702110015c084c005707130015c1814005708770015c02a4005707af0015c2284005704dd0015c01dc0dc9001b832a8006e035e001b84998006e12da001b80068006e0bd2001b832c8006e03b2001b81e28006e121a001b83198006e0c72001b80128006e0d22001b83238006e0c96001b800c8006e01d2001b80028006e000e001b84098006e0756))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6590016c130c005b08130016c196c005b01d50016c07f4005b05a50016c1134005b08910016c1014005b006f03d2400ae0a26002b828a800ae0ae2002b818d816aa00370657000dc196c00370933000dc009400370415000dc0b4c00370019000dc000400370005000dc10ac003700bb000dc171c003700bd000dc0f4c00370659000dc023c0037) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3bf0016c195c005b00190016c0004005b00050016c10ac005b00bb0016c171c005b052b0016c254c005b03ef0016c048c005b096d0016c0034005b05e90016c1404005b) (ReplayFast.packedGroup 0 0x16c24cc005b00250016c1144005b))))))
def a20 : List (Nat × Nat) := [(2,0xe202b4126079), (5,0x71013809803e81840b0038010007c03a019), (6,0xe203c0126079), (8,0x3f01e00ae056024c0f8031), (11,0x7802b014209d049810006202f), (12,0xe2024c0f202e), (13,0x1c404981fc0f201e), (14,0x3c01800ac049810006202f), (15,0x1c40708304160040), (17,0x15809304801c406202f), (18,0xe20304126079), (21,0x3fc1c20be04f824c12201e), (22,0x7102f20e0050024c0f205e), (28,0x4001fc0fa07903081600a003e01d80dc04001f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5000cc038400330097000cc0244003307f3000cc10ec0033075d000cc23bc0033000d000cc116c003301b5000cc212c00330611000cc242c089d000d832b800360a5e000d8000800360cb6000d829e800360a1e000d81a68003606d6000d81aa8003606a6000d82f281512000f06590003c24cc000f04590003c130c000f03a70003c195c000f00010003c115c000f052f0003c204c000f065b0003c1d7c000f01e30003c0eec000f03c10003c0764000f045b0003c0b54000f034d0003c1f04000f036b0003c0c7c06a1000581ca800160002000584998001608ae0005800e8001601760005842f8171a000309330000c196c000300010002c0014000f00190003c0094000f042b0003c02f4000f03d30003c001c001b04510006c00ec001b04050006c0034003702570448400360cb6000d849980036004a000d801d80036080a000d829a800360032000d800080036000a000d821580036017a000d81e9800360b86000d81d380036005a000d832a800360036000d80298003607de000d8019800360176000d82e3800360cb2000d80478003601d2000d84b680036001a004382f48010e0a02004382618010e07320043825e8010e1026004383ba8010e0cae004384018010e089a004381be8010e02ee004380f08010e03e2004380fa8010e03fa0043804d8010e01b2004381c68227a0077002d001dc19540077001b001dc009400770933001dc014c007703ef001dc00cc0077090d001dc18cc00770639001dc1a4400770647001dc192c00770019001dc196400770005001dc10ac0077008f001dc03a40077096d001dc0034007705e9001dc1404007704c3001dc12f4007703bf001dc204c0077053d001dc208c0077053b001dc012c0077049f001dc018c0077066f001dc25940f05002d8499800b6004a002d8003800b608a2002d800c800b60002002d8002800b60856002d805d800b60b8e002d8006800b60772002d832d800b60cb2002d832b800b60caa002d829e800b60a1e002d81de800b6035e002d822d800b605aa002d81b6800b6005a003b8292800ee0a6a003b8164800ee06ce003b83f2800ee064e05f68016c24cc005b00250016c001c005b04510016c0034005b06550016c06bc005b045b0016c0db4005b03bd0016c0064005b00010016c0014005b042b0016c02f4005b03d30016c0c1c005b06570016c02ec005b05c70016c14ac005b03b90016c0e64005b05170016c1444005b07dd0016c146c005b03270016c149c005b054b01a14001e004a000784998001e00a6000781f78001e00360007832b8001e0032000780008001e000a000782158001e0176000782e38001e0a5600078003800b6077e002d81d5800b60086002d8091800b600aa002d801d800b60092002d8016825ba00ab0025002ac24cc00ab0053002ac0fbc00ab0123002ac0efc00ab0019002ac000400ab0005002ac10ac00ab00bb002ac171c00ab0657002ac14ac00ab001b002ac010c00ab0655002ac00cc00ab0537002ac14ec00ab0539002ac243400ab0633002ac18e400ab0691002ac191c00ab064b002ac1f4c00ab053d002ac115400ab065d002ac25b400ab000d002ac17a400ab0501002ac196400ab04c3002ac12f400ab0813002ac208c00ab0135002ac04e400ab066f002ac19f400ab04a1002ac1e0c00ab07c5002ac06c400ab01eb002ac013411290053832b8014e0032005380008014e000a005384998014e004a005382158014e0176005382e38014e0a560053805e8014e07a6005380068014e0732005381df8014e10d20053810a8014e0a4a005382ef8014e065202728024c24cc009303bf0024c0094009300190024c0004009300050024c10ac009300bb0024c171c009306570024c14ac0093001b0024c010c0093003b0024c0eac009303890024c02f4009303d30024c25b40093000d0024c17a4009305010024c1954009304bd0024c204c0093065b0024c0fbc009302610024c048c009305350024c170c009303a703c24010e0756004381c58010e00d2004384a980fba00770657001dc24cc00770025001dc006400770001001dc00140077042b001dc02f4007703d3001dc1954007701b3001dc22b40077064d001dc192400770693001dc18ec00770635001dc244400770659001dc25b40077000d001dc17a4007704c3001dc243400770633001dc18e400770691001dc191c0077064b001dc14f400770455001dc197400770537001dc14ec00770539001dc1f4c007701b1001dc013400770895001dc07e4007701ed001dc035c007703ab001dc006c007700e9001dc204c00770823001dc16b400770147001dc19bc00770127033e4006e1266001b80128006e0032001b80008006e000a001b82158006e017a001b81e98006e12da001b80068006e0bd2001b82808006e0caa001b825e8006e1026001b832d8006e0cae001b820a8006e05a6001b800d800ee08b6003b8015800ee08a2003b801d8010e0b4e0043842c8010e0716004381248010e048a004381d48010e07de004382028010e0246004380968010e093e004383d28010e0f0a004380a48010e01ae0042801dc24cc00770025001dc006400770001001dc00140077042b001dc02f4007703d3001dc105400770657001dc196c007702d3001dc006c0077045b001dc00ac00770451001dc02ec007705c7001dc14ac00770537001dc14ec00770539001dc243400770633001dc18e400770691001dc191c0077064b001dc1f4c00770659001dc023c0077053d001dc11540077065d001dc1954007700e9001dc25b40077000d001dc17a400770501001dc130c00770007001dc0e64007704bd001dc0efc00770813001dc0dfc00770227001dc0894007705ab001dc254c0077044f001dc0ea4007703ef001dc048c0077002d001dc1e6c0077096f001dc06ec007700d5001dc06c40077004d001dc2254007701f1001dc07cc007700a9001dc0634007708a5001dc13cc00770155001dc026c0077044b001dc0df400770217001dc0c140471) (ReplayFast.packedGroup 3 0x1b82f08006e0fc6001b81668006e1266001b822c8006e08b6001b80ec8006e0caa001b80768006e1122001b81c38006e0a22001b828a8006e047a001b81ca8006e0f96001b82268006e02ee001b82618006e06fa001b832b8006e0002001b822b8006e0a5e001b821d8006e11f2001b81338006e0b8e001b82558006e0132001b81cc8006e0192001b83d68006e08a6001b811781fea00330395000cc1964003304c3000cc14dc0033053b000cc14e40033090d000cc18cc00330639000cc24cc00330691000cc191c0033064b000cc1f4c0033053d000cc11540033065d000cc000400330457000cc204c0033065b000cc1954003304b7000cc0eec00330507000cc026c00330099000cc0e4c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d832d800b60cae002d8168800b6072a002d8297800b60a7a002d828b800b60a22002d828a800b60a1e002d83f9800b6059e002d804d800b604f6002d81c6800b60a8a002d82ad8149a004b03870012c1444004b05150012c196c004b05350012c08f4004b037d0012c1964004b008f0012c00140ec9001b832d8006e0cb2001b81658006e0a6a) (ReplayFast.packedGroup 0 0x2d8000800b61266002d822b800b611de))))
def a21 : List (Nat × Nat) := [(0,0x710126079), (2,0xe2030014009d04980c405e02d), (3,0xe205f01f80e106e830012606c), (6,0x1c407f83ec1f20f40730384178093), (12,0x1c40bf04b01c20c005e024c12207d03a81b005a00c), (13,0x1c40bf04b01fc0fc07d830014009d04981d005c02d), (18,0x38812c060028013a09303600f005e02d), (22,0x7102580fa06002f015e09303600f005a00c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x7820a8001e00660007800a8001e00ce0007800c8001e000e001b80f68006e03d2001b80f98006e00c2001b83018006e01c6001b82298006e12d2001b84b38201200330659000cc195400330933000cc10ec003300e9000cc113400330537000cc14ec00330539000cc243400330633000cc18e400330691000cc191c0033064b000cc1f4c0033053d000cc11540033065d000cc195c00330001000cc115c0033052f000cc05b400330173000cc059400330453000cc19cc0033085d000cc199c0033084d04064000e1266000381e98000e0cae000380008000e08ae000382158000e11ae0003832c8000e08b2000382618000e0caa0003825d8000e06fa000381d38000e089a0003829b8000e0a760003829c8000e121a000383198000e0c72000383488000e0c8e000383258000e0fa60003829e8000e08aa0003832e8000e0a5e000384098000e0cb60003828b8000e0a22000381e08000e05960003800c8000e076a000380b68000e02e6000380b28000e08a6000383398000e0eba0003842e8000e12d2000384058000e0cce000380398000e0006001b84268006e0fc6001b822d8006e01da001b80da8006e0036002580f280096096e002581dd80096102200258293800960762002581428009601020025837a80096040e0025817d800960c22044e800dc195400370659000dc03b4003704bb000dc24cc00370813000dc1dd400370513000dc145400370213000dc07d40037056f000dc0364003703a9000dc00cc00370567020a400661266001981e9800660cae001980008006608ae001982158006611ae0019832d800660cb20019832a80066000e001980f6800660426001980f48006603f6001980f78006603e60019800c8006e072e001b80748006e10fe001b820a8006e0066001b800a8006e00ce001b80308006e0c06001b80718006e08a6001b84b48006e12ce0804800cc19640033065b000cc0b2c003302cd000cc0f0400330933000cc10ac00330655000cc12ec00330001000cc115c00330657000cc10ec00330883000cc0ecc0033084d000cc1f8c00330555000cc116c0033087d000cc171c00330003000cc006400370293000dc0a2c0037038f000dc0e3400370081000dc0214003703b1000dc021c003700510229400660caa0019832c8006601da0019829b800660a760019829c80066121a00198319800660c7200198499800660d2200198323800660c96001983e98006610260019829e800660a1a00198285800660a12001981cc80066053a001982b5800661096001980888006611fa001980a980682001b06590006c24cc001b065b0006c14d4001b05d30006c0c4c001b04590006c130c001b03870006c1444001b05150006c08f4001b037d0006c2244001b044d0006c0004001b04570006c14f4001b050f0006c0e54001b01770006c1f2c001b00070006c084c001b01f10006c0064001b00250006c10ec001b08ef0006c00b4001b001b0006c0d54001b000d001dc156c0a89) (ReplayFast.packedGroup 4 0x933000dc000c00370451000dc196c00370891000dc11340037010d000dc14dc0037053b000dc14e40037090d000dc18cc00370639000dc1a4400370647000dc192c003707d3000dc14f400370455000dc197400370813000dc0014103d0019832b800660a5e0019832d800660fbe001981c6800660ab2001981e18006600020019829c800660a2600198288800660a120019829b800660a1e001982be800660b9e00198132800660fb2001982b28006606a2001982c980066074a030c800ac195c002b052f000ac196c002b07df000ac1564002b03c3000ac218c002b0373000ac1744002b05cf02be400360002000d84998003608ae000d82ac800360786000d832d80036076a000d80b8800360afa000d81b98114a000f00010003c24cc000f04570003c195c000f052f0003c196c000f05350003c000c000f08790003c1f7c000f04510003c174c000f03a70003c2244000f044d0003c0e1c000f05110003c1454000f023d0003c204c000f021d0003c0a04000f08810003c0f4c000f095f0003c2414000f07d70003c043c000f045b0003c1054000f013b00a24000e070e000382888000e0a2a0003832d8000e0a6a0003811e8000e06fa000384998000e1122000382268000e0ba60003832b8000e00020003822b8000e0a5e0003832c8000e0caa000383fc8000e0626000381f78000e08b2000380068000e08560003846b8000e043a000381e98000e0006000784408001e08760007843f8001e01d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd832e800361026000d832c800360a1a000d8285800360a12000d828780036072a000d825f800360fe6000d83e580036001a0019804d8006603560019807e80066002a001982b580066021a0019807c800660032001b81b48006e08b6001b800d800960876002584778009611e2002582a2800960a36002583a6800960b8e00258064806920037) (ReplayFast.packedGroup 1 0xd8486800360c66000d831c800360d22000d8323800360c96000d83e9800360916000d829e8003608aa))))
def a22 : List (Nat × Nat) := [(1,0x3880e1060028013a093), (3,0xe205801f40c0056828013a093), (6,0x7101fa0fa07c83801b40d606a03301800bc052828013a09304681840b804d02000b404800c), (10,0xe203f41f40f907882f0158093)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1222 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 46, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1222 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<110) : outRef i%2≠0 → outRef i/2<1222 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<110 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<110 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<110 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<110 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<110 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<110 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<110 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<110 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<110 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<110 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<110 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<110 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<110 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<110 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<110 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<110 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<110 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<110 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<110 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 6, newAt (1216+i.val)<110 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1222) : newAt i<110 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7231 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 46, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7231 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<110) : outRef i%2=0 → outRef i/2<7231 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H1_R2_H1_R2.H2 := by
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
