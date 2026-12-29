import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2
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


namespace C6NextFresh
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xee852a14bc104040c52b040810114a0527040131d141409302500950ea0098025c3e201e03db0f603d701d408e023c118024809106400b3050c142067007101bc06e03f00fa03e418f062818901ac06a01a40f703d80f5055c14d052014703c40f003b80ec03a80c700100b6007805f else 0x4dd93552a9c3c90f283ce0f343e80fb82220b889660b742e00b7c965259137405d93854dcc13004b412e233810b233d2d14a70051020c08114102ce0b3461213f44fc0b2c50114002cc184060f0b3c4fb4dc53504c7d2e505ac16c0f1817105b81984d3d31e184c11c04783ac049c124) else (if page < 3 then 0x34a41ad06c8ca632941b44e3013905881613024c080580c06044811132080a503480d13000bff03412a2022808730a0041303403e301142650653784d5c70b1ce8a241cc0b6b1ce0a221bd09f71bb86f61bbcaa21bc89f52a986f327d86f52a853894ddd356146451a231851e1475388 else 0x34906fa34987011becd271bf4d231bfcd25367861d18686221870ceb1878d5f339c621186c6203630ce94e3c51f3600510145450f32285113570514143851335acc884e383cf4a94d4f0bb82e70bac2ea33942ed0bb02e63204c800ba4ce2338543850a138d4d6417b05f018005fc17e)) else (if page < 6 then (if page < 5 then 0x51054234f9d3954e053614cc4d752b14ac42b04aac2ab8ab02ab4aaf2ac54c251d94404e013302834a122838a002808d2b34b49ff2814d2e25c096f33c496e4aa8856324148e51ad3ff4aa549a51f1473517d43c50ad3904df935d4cb0d401c6c7231c8471f1c74d4b3534d9d36c06f9 else 0x3cc40a83c7cbd22f4cbd63788bd42f5cde32f68de53950bd52f60de42f6cde63954bdc379ce563a294eb53a94e553154af520944350c94254e5d3834d8cda72d88b5e2d70b5b53a54e45311478510943150913e84e593824d88d952d24b462d1cda138acb372ce4b362ce8d9338714c3) else (if page < 7 then 0x3f9511a27b49e5279d0e03eed0dc258495f257095d432cf8c3e40f8b3e388c9232d10f44190e91f907c91c94fdb4108fd141c4fd440f50833f5903f41ad0811b746df181860c18204ec13e44ee3cb8fd90b002c10b102c33c6cf743ee41830610fb73e98fa53ddc13a04f013d3df4f78 else 0x4744d163464d3434ccd3e3f28d3234f11fd336cf973e591af3e511d63cfcf3e46acf3c46ecc1d306cc194268bc42f38bc82f1cbc52f8cbdf2f80be44270bec2f890a42f9909e2fa1168450508f44d5088457908b44c5176423513345710522c90b212d0501b2a48a963f9d11d3f8912e))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3a14e8439b9164458d16549bce663940e4f3938e4d44ed20f44e9140484920e44f921049e9126449512b480912a4805278380d1e147791e0477d2693774ddc376d23836b8da936b4daa42510934830d9b3658d9741ed08041e91fc35ec001414504c476cff23fad1d53fb91ce48191d2 else 0x34711a12fdcbd045c8b284560a9c3af4eb53ab0e943a2ce7439ace3938b0e1237a0db83698d873558cad30f0b7628bc97623887fe1d10703188c5160bbc1b905a80da465d198466519c467919a467519f4680eb33ac4eb03abcea93aa0ea73a9924b3a40e8d45f117b45f527d3a1ce86) else (if page < 11 then 0x5ac4d595ab16ab5a9d6a65a896a15a5d6965a496915a3568c5a216875a0d68259f967d54cd53222b9523548874759bd66e59a966959956645985660597965d53d80e853c805953c4015228889d2264892223088321c8869217883d20b081d2034756192457711582312f454f053b9203 else 0x2ca850c2b2c50a2a805092a78e6c0f107da0ef4b540f00ace0efc7d52b20a370ef87d428d4a321f707d30ef00330edc3b503ec0f803bc0eb01c807001b0065018805e00983a739616d056e16cd38555b05b20df856acdea5afd6be566d6bb56696ba362959356496b65ad4d69563558c)) else (if page < 14 then (if page < 13 then 0x43410d243450b249ad004400d0024004c233b0918041d517445a90474569006434d17043390003fe0ff63fd4ffb3d64efd3b60d6339a4cab1ff0c3a37fc7fb37e474637f453e14ec53d363c53c3634ca7362c3f335b0c3635802f335b40e50154056186496c1854b51186096b2cb0617 else 0x258ce82048c11b0f1ca111c88bcc2f04bc32efc11d13ac4e304ac1223a707192d74ac33a74e9b2d687451c787202d7ca082fb51893a8c0ff4068b32392cc1f572000653b4bcd46547122a942e12d60ad02d54c7f53b122b5a7569b499d2664a3911947c511849ed27943a90ec43ad26a) else (if page < 15 then 0x222c83c145d00539f8aa920b489521e48411c68b7521d845711206ed11248ac3e70f261c24576141870421e00c40f216c405c0ffd14fc6141154e992f747052b44e983e7855421dcfff1c186e939f4f9d114cff73d14e510ea8e3539fc9f14658b452af51d001d10b042c4b2d3d1001d else 0x16d6141cdb115b84ff13f885015bc1462280578228472b05d41742a4483e0634647052c64821e8ab93fe4bde0b2883b2fb8896367c717211870221d4b34))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x1b4065037400b000c007026407d00ec00506641db0034085009c01100e407907bc025042c02300a400f00d41c300ac05107ac0150114083119427d048c013011c05f008415f00dc07105f404d00040ef025c033006402d0074069021c07f019c03d007c081006c00901740630184017 else 0x41010c03f0dd404f00bc03101ec055014c1bf09ec077036c153)
  (v >>> (14*(i%64))) &&& 16383
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x28038011c02e010804f013c016013c03f013c00c002403e00080010068003013c04f013c04601140240128014013c04f006c021013404e013000800dc02f005c0270040048012400e009402900c402c00a8019001c00d001400f0000022007003000a003300f000400e803600ec013 else 0x13c04f013c04f013c04f013c04f004804f013c04f013c04f013c04f013c03d010404f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c039004404f013c04f013c04f013c04f002c0320080006) else (if page < 3 then 0x13c015013c04f013c04f013c04f013c04f013c04f013c04f013c04f006004f013c04f013c04f010004f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f007404f013c04f013c04f013c04f013c04f013c04f00ac04f013c04f013c04f else 0x13c04f013c04f013c04f013c04f00b404f008c04f013c04f013c04f013c04f00d004f013c04f013c04f013c04f013c04f013c04f009804f011004f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c035013c04f013c04f013c04f013c04f013c04f013c04f)) else (if page < 6 then (if page < 5 then 0x13c01e010c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f) else (if page < 7 then 0x13c04f013c04f013c04b013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c01f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f) else (if page < 11 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f)) else (if page < 14 then (if page < 13 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f) else (if page < 15 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x4f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x2e8074036015f407601d00ddb01d807c0376c03e01b005f601f00d802ed80ec03a01bb601d00d802fb00e806c0176c03e01d00df601f00e806fe01d00d802e32111c205901080663005801c008003201600a00223009801c008003201600a00223009802c008003201600a00223009802c00e004001900b00523009802c00e004001900b00223009802c00e004001900a0022b80dc03e017dc03e017003d701b806402f5c03e01900bee01f00c805fe01900b801e20090018008002200e006002220090028008002200e00600222009002800c004001100700322009002800c004001100700222009002800c00400110060022880c402200fa201100780268804401e00dc402200f006cf017807c01f3c05e00f003cf00f803c00f7807c01e0079e02f007802e7807c01e00bbc03e00f005cf017804401f3c03e011007de01f008803e7804401e007bc02200f003fc02200f003cf008803c0177804401e00bf804401e00bba04d00e8036680b402200d9a01d0088036d00e804401b3403a00d005da01d006802e6804401a00be804401a00b85022809402a00d003801800bb204900c80261008802400a0020009003001248064022009c8044012005c8044012007,0xe0a0ddc0daf0d810d530d260cf80cca0c9d0c6f0c420c160c000bd20b6e0b0a0aa60a4209de097a094c091f08f108c30896086a080607a2073e06da06760648061a05ec05bf059105630535050804da04ac047f0451042303f603c8039b036f0341031402e802ba028c025e0231020301d601a8017c011800ea00860058002c0000) else (0x13708ecdc233fc0ee03f01bcd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e03200b4d816c07601f00e006e02600b5b80dc04e017b701f80dc02f3005801c008003101700a0021c4082031008f102080c405b0406202d008f101880bc0230406202f008f101880bc05b0406202f016cbc23b2e05700f806002f015009801d2d08fcb423b2c05601b007803001680a80192c05601b007802d01500900192c05601b00780300168090019880bc05a02bec05a02b005f602f01680ae4e10993840e4c0a603300b8050027011001b380dc04e007dc05e027003e1020808403384042019008c101080640238408202100ee101080740330404201d00cc201d00c80470808403e0198202100f8066100f80640238404201f00ec1010807c03b0807c03a0118403e01d00cc7c23b1f08cc7c2231f085c7813c03e010007c03401600747813c05e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e0160077e01f00d803e3a1198e84470817404201d8e027007802000e806802800c8e02700b802000e806802800c8e02700b803c01000740340148e02700b803c010007403400c8e02700b803c010007402800c,0xe790e630e4d0e1f0dbb0d570cf30c8f0c600c310bcd0b9f0b710b430b150ae70ab90a8b0a750a1109fb09e50981091d08b9088c085f0832081c080607a207740747071906eb06bd068f06610633060605d805aa057d054f052104f404c704b1049b0485046f040b03a7034302df027b024e0238022201f40190012c00c800640000)) else (if page < 3 then (0x33c0de05f027ef027811c01f9e04f025803f3c0de04f025e7817c09e04bde051027803e9a11fa603300d805c028013409400cba04d02280368813408a00dda0510268116e814409a0459a04b0228036e8134096045b604d025802e7813409600bc20590288126900c803401600a00490230022c812408a009a2049022802748144092045b205102481164811c08a009a3840eb813c08e0079e049023801eb813c092047c5026811400b8a065026811714092045002e28194092045a084ee82137a0847682119a0020008203e01e00e0060020c104081040438208102080c704082031010e0820408203fc102080fc0438204101f80c7f80fc06e01ffe03f01b80bff01b80bc03ffc07e03b00ffe03b017807ff80fc076037fc07603700ffe03b01b80bff810407e0378203f01b807e080fc06e02f8203f01d807e080fc0760379d847e7611d9d84667407a01f00f0076032015006a740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006a740ba03d00f807803b015006a6e11f,0xc4a0c1b0bed0bbe0b8f0b600b320b1c0ab80a8a0a5c0a2e0a0009d209a409760948091a08b60888085a082c07fe07d007ba078c075e0730070106d206a30674065e06480632061c05b80589055a052b04fc04cd049e04700442041503e703ba038c035f0332030402d602a8027a024c02360220020a01a6014200de007a00160000) else (0x1fc0be057027df02d813c03ffc0be05b027ff030817c03f840be04f00fff030817c09f840be05700fe102f815c09f840be05b00fe102f816c09f0207d0308177e817409a01dba0550268077e81840ba01dc205d0268077e81840ba04dc205d02a8077e81840ba055c205d02a8137e81740b601dba05b0268077081740b601dfa06102e816f081740b604dad847eb40da03d01780b805b025006a040f206102cf902c8124033e40c205900ce102c8124033e40c2059024e102c8154033e40c205902af902c815c033640ae04900ce102c815c033e40c205902be102c815c0935708fd581ac07602f01600ae04600b54c207020710308147881840a2011c205102480478814409a011c20510268047881840a204de205102780470814409e011a204f02480478814409e049c205102781268813c09a011e205102781370814409e04da785069e13ba7847e9e119a701b80bc050027812808c00ea703380bc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ea703380dc05e027812808c00e,0xc550c270bf90bcb0b9d0b6f0b410b130ae50ab70a890a5a0a2c09fe09d009a209740946091808ea08bc088e08600832080407ee078a075b072d06ff06d106a306750647061905eb05bd058f0561054b04e704d104a204740446041803ea03bc038e03600332030402d602a8027a024c02360220020a01f40190012c00c800640000))) else (if page < 6 then (if page < 5 then (0xbc8506f2137bc84b6f211fbc8476f2119bc8446f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40ec06802c00e3b819c0ae037fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037fe07903b80dee2161b88536e2141b88476e2111b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103601a00a0030fe06f02780bff81bc0ce02ffe06f033813ff81bc0d604fe206f02780bff81c40de02ffe071037813fe81b409a02de206d02680b7e81c40da04dda06b02680b6d2103b403a00f00690330190090028f20710348126c6153b1852ec6131b1840ec2157b0853ec214db08526c2141b084eec211fb08476c2119b08446c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280082040c2059028c081840ba05181030817c0bb0207f030817ef815c09e01f,0xbf00bda0bc40bae0b980b820b6c0b560af20a8e0a2a09c60998096a093c090e08e008b2089c08860870085a084407e0077c071806ea06bc068e06600632060405d605a8057a054c051e050804a404760460044a0434041e040803f203dc03c603b0039a0384036e0358034202de027a021601b2014e00ea00bb008c005d002e0000) else (0x1b20c904c8227201500900448218108008c904c8244113020710308106040f2061020c081e40e20418103c81c40c30207d0308106040fa071020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa0718103f81f40f37f0bedfc2f37f0b8dfc2c37f0addfc29f7f0a0dfc2777f09bdfc23f7f08edfc2337e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7d0bcdf42e37d0b0df429b7d0a0df42777d09bdf425b7d08fdf423b7d08cdf01f808003e81e80e806c02e5f01f808003e81e80e805c01e5f01f807d03d01d00d805c01e5f01f808003e81d00d805c01e7d03d81b40bb0207d03d81b7f81ec0b603bfe07b03580efe81ec0b603bfe07d03d80eff81f40f605bfe07d03d81aef2161,0xb650b360ae00ab10a820a530a2409f509c6099709680939090a08db08ac087d084e081f07f007c1079207630734070506ef06d906c306ad06970681066b0655063f0629061305fd0599053504d1046d040903f303dd03c703b1039b0385036f03590343032d031702b3024f01eb01870159012a00fc00ce00a00072004400160000)) else (if page < 7 then (0x6082c415e091c105882bc15bdc0be05802bc1540a60177702c015e0aa053023805ddc0be05802bc14c08e0177782c415e0a7b1057829c11f620af055829fb01780b005682a814802cec05e02c015a0aa04600b3b01780ad055029011802cec05e02c015a0a404600b3b41620ad052d882b414a08ded05682ac11b5a0ab0528236c415a0ab046f502b81580ab0510228055d40ba05702ac14408a0157582ec15e0abbb05782b4157ee0e705b829f9816c0a8053828810c026e405602a014a0a204200938014209e04e0260120020e10608284123c20c1050826704142099048f0830414209dc10508274123820a104e8267841820a104fe0828413e091c1050827c133820a104f82770417e0a104fef028013e09a04b023803dbc0be04f826812c08e00f5e028013a09a04a0230039b80bc050027413409400e6e02f013a09a04a0230039700a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c8284132089c10588284123a00a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c01400910470220021620910478226c412208f046ef833c13e08fce057024011e08a043003b3815c09e047822810c00ecf057827c11f9e09f048823ebc13e091047d0827412208dac04e024011a08a042003330158090046822810800ccc056027011a08a04200333415a091046d6827412208d,0x102b0ffc0fcd0f770f210ecb0e9c0e6d0e3e0de80d920d3c0ce60cb70c880c590c2a0bfb0ba50b4f0b200af10ac20a6c0a1609c0099109620933090408d508a608770848081907ea07bb0765070f06b90663060d05b70561050b04dc04ad0457040103ab0355032602f702c80272021c01ed01be018f0160010a00b4005e002f0000) else (0x3841a20cf064f7034019e0ca063023809ddc0de068033c19408e02777833c11e04fdf067823c09fde0df067813fbc19e0cb047e8833c11e04fdf068833c09ffa0ed06e8337b01a00cd065031011804ced066831411bba0cd0628237741a20cd062e6832c18a08df10748344193d20c90628227641920c5044f483641920c5c90638314113ce0cf064831f9419a0c5022f2832418a045cd064831408b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102000c105f02f01600a00204001820bc05c02c0140040808304142041c10588284083820b90508107041720b1020e082e41620a180830417e041c105f82840830106082fc143820bf05881070417e0b1050e082fc17204180830417e0b9c105f82e4163fe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bfd02f81780bb05902a8135f40be05e02ec16409a01d7d02f01760b20550268075f60bb05580efd817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c812c036f106082c4123e20c105882b7041620ad048f883041620af,0xe120de30d8d0d370d080cd90caa0c7b0c4c0c1d0bee0b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f109c209930964093508de0888083107da0783072c06fc06cd069e066f0640061005e105b105820553052404f404c5049604670438040903da03ab037c034d031e02ef0299024301ed01be0168011200bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x2000f907b03a01b00b803c4001f20f40740360170078fe07b83c81cc0d605b01dbfc1ee0e705bfc83dc1ce0b7ff07c83dc16ffe0f907b839ff01f00f507903901a80748003c41dc0ec07402c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec0740340160070ff077833c15ffe0ef073833fc41de0cf057ff83c41de0afff07883bc19fe20ef073833fc41de0eb057f883bc1d60cfff07883bc1d7fa0ed06682b7c41da0cd056fe83c41da0adfd07883b419bfa0ed07582b7f41da0eb066fe83c41da0ebf007483981c80c805401a3e41e20e9064fc83a41ca0c9f9074839c193e20e90738327e41e20e9073c001c20de06e03401400608003841bc0d806802800c10007083701b00d00500182020e106f8367f81c00df06d035819c05ee006f83681ac0ce04f017bf81c00df06d035813c05efe06f83681ac0ce04f017bfc1be0cf04ff0837c19e09fff070837c19ff80e006e83681a80cc02e7003741b40d406602700b9f80dd06d035019809c02e7e837419a09dfd070837413bc20dd0668277f41c20dd066fc03801b20d606a03200b1f20d90648267e41c20d904cf08364192099f90708364193e20e10688247841a20c9048f883841a20c9e10688334123c20d10668327c41c20d1067f8834419e0c9,0xed60e7f0e280dd20da30d740d450d160cc00c690c120bbb0b640b350b060ad70aa80a790a4a0a1b09ec09bd098e095f0930090108d208a30874081e07ef07c007910762073306dc0685062e05fe05a8055204fc04a604770448041903c3036d031702e802b9028a025b020501d601a701780149011a00eb00bc008d005e002f0000) else (0xe7813b8a0c4e2811382040dd82eb7603adb82db6e036808207fc0fffa07dfb03dfc81e7dc0efea075ef037f681b7a40d3c2061df02fee8177640b3a2051cb025e3811efc07f62031ad016d580ae9c04f420219f00fce807664033220118f007c68036240130107883841830107c83841830107e83841830107e83c41830107e83e41830107f83841830107f83c41830107f83e41830107f83f41830007f83e81ec0ee06f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fd0007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807c8003f41e80ec06e02f00f9fa0f50768377f81f80fb07903a81b407afe07d83c81d40da05d01ebfc1f60eb05dfe83ec1d60bbff07e83ec177fe0fd07d83ae000f907b03d01d00b803c4001f20f607a0360170078,0x9d409be09a80992097c09660950093a0924090e08f908e408cf08ba08a50890087b08660851083c0827081207fd07e807d307be07a90794077f076a07550740072b0716070106ec06d706c206ad067d064d061d05ed05bd058d055d052d04fd04a6044f03f803a1034a02f3029c0245021601c0016a013b010c00dd00ae00570000)) else (if page < 11 then (0x6c4358ca80d402a6b034eeae34de9c344e9a343e8833ae86339e5e325e5c324e4a31be4831ae36311e34310e22307e20306e0e2fde0c2fcdfa2f3df82f2de62e888a6f2173c4531402a0051740b76223b9c5b9111c440a20115ba2d3db82d2da62c9da42c8d922bfd902bed7e2b5d7c2b4d6a2abd682aad562a0882e0a045002aa014ac40f03021800d4a840b020210009fc0a804981f8051f80a804981f0051f00a804981e00515009303980a3c015009303800a38015009303000a33815009302700a33015009302600a32015009302400a2e815009301d00a2d815009301b00a2b815009301700a2b015009301600a2a0126028011d4027812602800f54027012602800e54026012602800c54024c12002800867831418204f0228107881c1dd06df9e0ce,0x92f091708f308db08c308ab0893087b0863084b0833081b080307eb07d307bb07a3078b0773075b0743071e06f906d506b0068b0667064f0637061f060705ef05d705bf05a7058f05770552052e050904e504cd04a9046d043103f503c6038a034e031202d6029a025e022201e601aa017b013f010300c7008b0042002c00160000) else (0x10407a03bf203900cf902080e6080e4033e4072037e406e0198203901bfa81d7a8057a8096500af501efa015ea039e402bc8097d01cf5019e6015cc04be80cfb01b80ce9404b9405a025aa01d00af402a005aa01900af4032015ac01e00bd803c017b006802fc01a00b8e00f003ce00f003dc01e0079c012007b802400fe009003c500480164c0273903c80e5d58e87d08e5a26be8472f9a81d406ae5c719133f2c38cccc0e60337183818996640720193821bc7811bbf781b6c4b7bc0dbbbb8db225bddc6db9681b405adb86c712beda362895f6d1b1f6c1b165606b015b631ac44abb10d5e255,0x739071806f706d606b5069406740653063e062a0616060305ef05dc05c805b505a2058f057b0568055505420522050d04ec04cb04ac048b046c044c042d040e03f003cf03af0390037003510333031202fd02d902c1029c02840260023b022301ff01da01b6019e0186016101490124010c00e800c3009e0086006e004a00250000))) else (if page < 14 then (if page < 13 then (0xe50628297b41ca0a5e90728297c81d40e6072028bac1cfe6093db049eb824f54127cc0d6064031c10c046e406a03301900c50427e830417b820bd04ee082f4177f20c105ce082e4133820b905bfa02f01700b20520253d414bea0b9b9052d9824e6c1272e09395049d1824e4c1172608793042f903a8157e81e40ebbc0d604bde067013ef033811fb81bc0cfa40ce027de069033d880e406a0330190045ac0cfec0b601bb604b00ddf02d806fd817c0b7740b601bf605d02ddd02d812ef81740b7dc0ae017ee05902bd902b811fa81740ab5203901680ac0540095b02bd2819406a02d013009600aa303180cc04e024011c00d4606301980ac048023801be80f403bf407a02df405a01dfa04101ec101e8076080f405bf407a03bf407601d,0x8f408d208b0088e0852083d0828081307fe07e907a007570735071306f106cf06ad068b0642062d0618060305ee05d905c405af059a05850570055b053a051904f804d704b6049504740453040903f503d403b3039203710350032f030e02ed02cc02ab028a0269021f020b01b4015d010600e500c400a400830062004100200000) else (0xb802000fe07d038814006002f016c001f20f607a03241700788003e81840bc05001e008003a0140065e01f00ec04001f00e805802800c8f017807c02000f806802d7004001c40dc06802800c2c008003081780b805001070830417c0bc05c02bc15a040db84001c20c104c8102000e106082f81780b804f8102000c105f02ec17009f04c81023803c01000740340140066082e013e09904b02501100188003f41f40f407003681780b804e026412c08803e00625803c01800b40540240064001840b805802800f004001d00a0032000fd07a03c41b80bc05681f2000fe07a03b01840bc05802800f80417e03f81e80ec071037817807d7803c81d80e807102c00e2000ff07e83d01b80bc05d81f2000fd07a037019a0bc05681f2fc07f03d01d80dc05e01f5880fe072037819009e022b001e40e206102f01600a0020b002000c205e02c01400417e04001fc0f407602f00fae008003881b80d804f02680c3760c1020edc1820bf8003f41f40f1070833417807cba04f00f807803b01900bc04001f00b002f7817c0a004f826812d820bb02080ee000fd07883b819e0cd05801c36e0c5022f57139c080440120050018009c40db70830417c0bc05c02c0081c20de06e03601a00c1fe07002000fe07d03701840bc05c02800ec06e020bf03f810007f03e81b80bc03b01bd0010007f03081040780370180046fc0fe04001fc0ec071030813c07dce03c80e79c07d01ef1409a049e7070036dfc0f807b83c81cc0d6ce865fce465dfd07a8397e41ea0e5fd07c83d7ec1d60abfb075832fbc1d60abfb07783afec1da0ebe7063829fbc1ce0a7e9073829fdc1d20e7,0x12d41263120c118f112010c91072101b0fb80f6e0f0a0ea60e4f0dec0d3a0ce30c660c020b850b210aca0a660a0209ab095408f00899084207de07bb0798073406aa0661063205ce05ab05930549053304dd049403f0037f030e029d027a02570234021101c801b00198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 15 then (0x2000ee074039019e0c505802a01260700147b030416e0a804980e80516107e027010007d03d017007802000e806aaa024e000f907b03d01820bc05c02c41500a704981e30416e04101bfb02f81700a804980d8051820be054024c0fe07903b80a2f81500a004981fc0c205f0147f03f017c0bc054024c0f403d0147f038010007f03d01d80e206102f017009e020db81fc07f700a8050024c0f206102c80a3241820a8050027412602800c6082bc1500a00498134050018e706082f815009302080fc05001fc105802a014009302680a0031c5068833c15009304880a30415e0a004f824c11d900a804c024c113c40dc06c03081780b005002080b4041b80bc054024c11802800e7e83e41b80cd05e02a012603901400676e14007e83e41b80cd05e02a01260380140082a012609103081740b6028e002a01260910308164050019004c780bc05b01f00ec04001f00b742382c7815009e049817807c028010005801dcc0ae054029c127bb03d806e000f407882f0150093030817405001db805402801260900140062000fd07c83d01ca0e006282f013809303e7a03c418a0c105e02c4150093020de02c41500a004982040c20410140083d018a0bc05602a01260398003fc1fa0f407002f017609c04981f3fc19e0a004f824c11d620a8050024c0c20410140080039fa0bc05c02a01480a004981840b2028db83fc1fa0bc055024ec00a8050024c11c08003081700a004f02680a00416004001840b804f026808003f0007f83e41e80e005b8260126078be050027c12608eb805402801260880140063601700a004c824fa81b40cc065822a000fd07883b81d00cf06681c230098024811c08a03801000640293509980fe071037c001f20f207883a01b00d005c02c0144078b802000e206c030813c06002fdb83fc1f40f906f0307801b605d80ef801b605b80df8a0cd064c6008e0380100064028007f207783a41c80ab0517903bc1c80cf057828afc0fe03f81f40ec05e02080f8077d40ba05602ac14408ac1008803c012005,0x174216b7166115d615be152614f714a1143e13db136b12d412b1124e11eb1188111810b5105e10150fd90f5d0f070e8a0df20d9c0d2b0cc70caf0c310bf50bd20b540afe0a730a030986093008b2086907f9077c0732068d062905b8057c052604ea04ae044a03d9039b031002ac02620232020201df0188013f00f60085003c0000) else (0x7c83801be0d905702b015009904982400c205c02c00f807603001780a004c02000fe082dc15009303e8170050019de06c504981fc0c205fc105b82a012607d02e00a0039bc0d5e1c008c026012606102f808003e019de06af0b0038012608003081700a002000f80670416e0a804981f4082028bc05682a012607d030817405001ce606282f01600af054024c08a02800e804401b820bf05b82a012607d0147e03801820bc054028012602800e70830416e0a804981f4051c20c105f02f016e0a80498104050021d8a11e07083041700b0054027812605e01f00ec0500200076c508f03841820b8054027812609002f00f8076028010003af81700b705702a0126036fe07e030417c0a804980e8051c20be054024c05e028008803f8417c0a8049823805001ee106082f015009301680a002200de105f02bc15009304880a003db1417c0a8050024c0fe05f01470830417c0b705800dffc1c20c105f027c127cc0c105f02ec1700af04981060008203e01e00e005a02000e8068028011be05e02a815009301d00a39e0c1020e082dc15009303b80a3781abc4ae09303e81840bbf80e004001f40f407403081700b005001e00836e0ff06082f81700af054029c1260810308100051bc0d8a09303f817c03fc5054024c0aa028e846af12b839c18a09303f81ec08a03b,0xf470e3b0dd80d8c0d290c9c0c020bac0b3c0aa50a4f09df0989090c084b078a073406d1066e061805a8054504df0496044d03ea0360030a02e7029e024501ae010900bd00800000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<995 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5846 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank) i else 0x200000182000000000051000209000000000002110000004801814180000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5847 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5847 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5847 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5847 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5847 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5847 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5847 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5847 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5847 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5847 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5847 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5847 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5847 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5847 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5847 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 35, refAt (960+i.val)<5847 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<995) : refAt i<5847 ∧ rawSeed i=rootMask (refAt i) := by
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
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h

theorem seedOk (f : Nat → Bool) (h : ∀ j<5847, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<995) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5847, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<995
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77829d801de0ce2007783bc801de0a720077829e801de0a82007782a2801de0a92007782a7801de0aaa007782ac801de0aba007782b0801de0aca007782b4801de0ada0077834c801de0ae2007782ba801de0af2007783c5801de0b0a007780f2801de0a1a00778329801de0cce00778327801de09ae00778198801de067600778287801de03e6007781a1801de0a16007780dc801de00a6007783db801de0a2600778306801de065e00778185801de0a1200778261801de096e007780f0801de0a3a007780f5801de0c9600778324801de0c8e00778144801de00ba00778001801de000a00778000801de0a5a0077828d801de0a6200778297801de0e1a00778299801de0d660077829b801de09e20077829a801de0bea007782ea801de00ee010b80668042e00be010b804b8042e0bd6010b806c8042e0222010b80698042e0522010a8144c143c051300a10144c0864051307470144c1b34051300290144c06ac051305150144c148c051303810144c129c0795006182858018605760061815f801860596006183a3801860d9a006180208017600c2005d82f18017202bf050f00afc142c02bf04eb00afc14ac02bf07a500afc0a1c02bf012500afc1b7402bf02b500afc067c02bf02bb00afc0afc02bf04ff00afc1d1c02bf069f00afc010402bf04f100afc17d400b9003f83d9800fe0f5e003f8290800fe09d6003f83c6800fe0cbe003f83df800fe0f86003f8174800fe007e015f80af80a260a56028983d280a2604fa0289828780a26015601c2813ec14ac04fb050b013ec148404fb0673013ec19c404fb0653013ec194404fb033d013ec1dbc04fb073f013ec1afc04fb0725013ec0c3c086501c381438070e0c1e01c3825f8070e09d601c380928070e03f201c380368070e056a01c3815e8070e05a201c380428070e0bde0296801fc0ba4007f07c3001fc142c007f07bf001fc183c007f04bf001fc1ee4007f04f9001fc1ecc007f07af001fc1484007f078d001fc197c007f0553001fc1934007f0511001fc1534007f0779001fc14e4007f053d001fc1504007f0545001fc1524007f054f001fc1554007f0559001fc1574007f0561001fc1594007f0569001fc15b4007f0699001fc15c4007f0575001fc15e4007f0525001fc149c007f0643001fc1194007f033d001fc0d24007f050f001fc1424007f04c3001fc070c007f0289001fc13fc007f069f001fc1a94007f04f1001fc140c007f026d001fc13d4007f0277001fc09e4007f0281001fc01b4007f011f001fc09f4007f020b001fc020c007f00f1001fc00fc01350289829380a260c860289830780a26097e0289829080a2609d60289832a80a260ca6028980fb80a26033e0289810880a260f120289810d80a2605020289827480a2604da028982f180a26010a0289803680a260a320289833280e4a0387046500e1c130c0387050900e1c143c0387052700e1c142c0387052100e1c154c0387064d00e1c14440387054d00e1c1de40387053900e1c14f40387054100e1c15140387054900e1c153c0387055500e1c15640387055d00e1c15840387056500e1c15a40387056d00e1c1a640387057100e1c15d40387057900e1c19d40387052500e1c16bc038706b700e1c16b40387074900e1c166c0387067300e1c19c40387066f00e1c19440387064f00e1c1354038701c30144c06fc051301b70144c0ca40513051b0144c15f4051305850144c12d4051305810144c162c051305970144c163c05130289014ec13c4053b06b3014ec1a7c053b070d014ec13fc053b051d014ec00ac053b019f014ec1ca4053b0017014ec085c0095028980f780a260c860289830780a2609d60289838780a260a060289827a80a26023e0289814480a7604fa029d814b80a7601e2029d814f81d2a04fb011f013ec01b404fb05f7013ec175404fb0643013ec183c04fb04bf013ec13ac04fb0675013ec16bc04fb06b7013ec16b404fb0749013ec166c04fb0673013ec19c404fb066f013ec16c404fb047f013ec15f404fb0581013ec09f4053b01b7014ec1614053b058b014ec165c053b058f014ec07bc053b0289014ec0a5c053b077b014ec0a740917029f0245c083c091700830245c00fc0129027d82fb809f608fe027d825f809f604da027d813b809f604fa048b81408122e010a048b80418122e01f2048b81088122e0b9a048b80068122e00ae048b802c8122e03de048b835a8122e035e0618823fc12fc08ff05cf023fc06fc08ff0085023fc09dc04d904658293811960a1604658290811960ce204658337811960ca204658327811960ece04658391811960e7e046581958119605f6041681bac0dd408cb068503a24057e09da015f81748057e0f86015f82858057e0f7e015f83dc8057e09f2015f83d98057e0f5e015f82908057e0cbe015f833a8057e0caa015f83288057e0c9a015f82738057e08ea015f82528057e0efa015f83b98057e071a015f83878057e0a06015f827b8057e0cca015f83758057e0792015f81e58057e0eee015f82878057e0986015f81a48057e0d2a015f80368057e023e015f82848057e02be0465826c8119603ee046583898119609360465828f81196091604658232819e202bf04e700afc148402bf078700afc084402bf020f00afc135402bf015f023fc06ac08ff047f03e2c146c0f8b0445029141e1e0a1e0787830781e1e097e0787827581e1e0caa0787832981e1e043a078783bd81e1e012a0787827481e1e0052078781ca81e1e06e205148174c1f0c05d3050b0174c1ee405d304f90174c1ecc05d307af0174c148405d3065f0174c195405d306510174c13bc05d302d70174c0ba40f0f02ed03c3c14ac0f0f052703c3c148c0f0f047503c3c1df40f0f077303c3c0e340f0f070f03c3c13140f0f050303c3c1e1c0f8b04f703e2c14540f8b074503e2c19940f8b06eb03e2c04740f8b068303e2c1a140f8b03c903e2c0f2c0f8b050f03e2c11fc0f8b049b03e2c130c0f8b034903e2c132c0f8b038503e2c13540f89) (ReplayFast.packedGroup 3 0x77819d801de0a1200778285801de0a1e00778029801de0372007780f9801de02be00778085801de0e1e00778281801de09ea0077808f801da021705210085c1954021706510085c13c4021703890085c1a7c021704750085c13fc021705270085c067c021706430085c17f40217026d0085c0a04041900778326801de0a22007782a6801de0aa600778337801de03ba007782be801de0cea00778292801de0b5e0077835b801de0b5a007783a4801de0b3600778339801de03a6007782c7801de0b2e007782c4801de0b06007782bd801de0aee007782b9801de0d36007782b7801de0ad6007782b3801de0ac6007782af801de0ab6007782ab801de0aa2007782a5801de0a8e007782a1801de0a7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f834c800fe0ae2003f82ba800fe0af2003f833a800fe0a4a003f82d7800fe0d6e003f82d6800fe0e92003f82cd800fe0ce2003f8329800fe0c9e003f83d7800fe0a42003f83d9800fe0f72003f827c800fe007e0077826b801de03d6007780f2801de0f1600778286801de0b0a00778333801de065e00778198801de061600778261801de0686) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f8288800fe0a9a003f83bc800fe0a72003f829e800fe0a82003f82a2800fe0a92003f82a7800fe0aaa003f82ac800fe0aba003f82b0800fe0aca003f82b4800fe0ada) (ReplayFast.packedGroup 0 0x3f83c6800fe0cbe003f82a9800fe0c9a))))))
def a0 : List (Nat × Nat) := [(31,0x1820b7054024c0fa028), (46,0x460130058010006402c008), (48,0x2fe0a804f026012608003081780b003e014008002c011), (225,0x3f810007f03e81d80c205c01d808003e01d), (318,0x1fc0e006082f81700a804f824c050018), (324,0x4641fe0c105f02f01700a804f024c10006102f016008003e014008002c011), (442,0xef05882a014e093), (562,0x7c03801700a8050024c050018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db81a28076e0a3201db80368143202bf00b100afc12f402bf04c100afc136c02bf003f00afc14a402bf066900afc197c02bf00a300afc087402bf021300afc057c03b7050900edc0e1c03b703cb00edc0f1403b7039700edc0d1403b7051900edc143403b705c900edc01b403b7060100424057e09f2015f826d8057e007e015f82948057e0cd2015f832f8057e0976015f80cf8057e034a015f827f8057e0a3a015f834f8057e083e015f83628057e069e03c88030c13bc00c304bd0030c136c00c3003f0030c14a400c301d30030c018402bd01d382938074e0d26072680afc0e8c02bf04ed00afc13bc02bf00b100afc12f402bf04c100afc136c02bf003f00afc14a402bf066900afc197c02bf064d00afc192c02bf02f700afc0bcc02bf04f900afc0f2402bf03cb00afc148c02bf04cb00afc0e1c02bf038100afc0e1402bf050900afc0d3c02bf051500afc1e9c02bf051300afc1c3c02bf012700afc140c02bf072d00afc13d402bf04f700afc131c02bf035d00afc0e3c02bf045700afc112402bf049d00afc125402bf04d900afc107c02bf074700afc147402bf009f00afc069402bf001900244010e01620043825e8010e09820043826d8010e007e004382948010e0cd20043832f8010e0ca6004383278010e09ae004380af8010e008601d382778074e040a01d381038074e02ea01d3817b8074e05e601d3816e8074e00c201d382918074e0a5601d383a38074e074601d3804f8074e079201d381e58074e099601d381c38074e0a1201d381a78074e009201d3825b8074e097e032e80bac13bc02eb04db00bac14a402eb065500bac193c02eb064d00bac191c02eb052700bac1a4c02eb072700bac197402eb049300bac14ac02eb05d300bac19f402eb02e100bac0d4402eb06df02914018609de0061801f801860a5200618334801860cbe0061817b8018605e60061816e801860a4600618295801860746006181e580186070e006181c0801860a120061801481452008704d70021c02c4008704bd0021c00fc008705290021c19a40087078d0021c154c0087064d0021c14440087054d0021c1de4008705390021c14f4008705410021c1514008705490021c153c008705550021c15640087055d0021c1584008705650021c15a40087056d0021c1a64008705710021c15d4008705790021c19d4008705250021c16bc008706b70021c16b4008707490021c166c008706730021c19c40087066f0021c010c00c306230030c07cc00c3058f0030c161400c305970030c162c00c305810030c15f400c307830030c186c00c301db0030c141400c306b30030c147400c307bd0030c13c400c3013b0030c09d400c305f50030c1d4403d50043826d8010e097a004380588010e09ae004380af8010e09820043801f8010e0a52004383348010e03a6004381cb8010e07460043828c8010e0a56004380ba8010e00c20043827c8010e0a12004382fc8010e051200438021807760b92005e80e9c136c03a704bd00e9c02c403a704d700e9c057c03a704c100e9c00fc03a7052900e9c19a403a7078d00e9c197c03a7065500e9c194403a701d300eec13e403bb077500eec17e403bb038900eec0e2c03bb07a700eec0d5403bb079500eec146403bb004300eec017c03bb05ef00eec172403bb028900eec142403bb01dd0148c0184052301eb0148c11d40a55004382ff8010e0982004380508010e02760043810c8010e0dee004383a38010e0272004383668010e00da0043802180a460512050880e9c136c03a704bd00e9c02c403a704d700e9c057c03a704c100e9c05d403a701d30148c1b1c0523078f0148c140c0d3d0175826d805d6097a01758058805d609ae017580af805d609820175801f805d60a5201758334805d60f1a01758295805d600c201758284805d602ea0291814480a460b92029180f180a4600be0291828e80a460bfa029183a98149a051306530144c193c0513050d0144c0d14066101758295805d6098201758050805d604320175815d805d60dee017583a3805d60d9a01758365805d60562017583a1805d602ea0289828180a2609fe069e8030c12f400c3003f0030c14a400c306690030c1e3400c300610144c1b2c051304e90144c07740513027b0144c149c051301eb0144c17f4051305ef0144c17c40513005f0144c125c051302190144c12b4051306cd0144c06ac0a45027b8334809ee0956027b83498125a03d7052700f5c17f404d901dd825e8077604ea01dd813c80776050201dd802e807760e8e01dd802081b3203a704bd00e9c136c03a7003f00e9c14a403a7066900e9c1e3403a7065f00e9c194c03a7064f00e9c128c03a703c900e9c0f2c03a7032500e9c0d3c03a704cb00e9c142403a704bf00e9c0cbc03a7028900e9c12dc03a7007700e9c1c3c03a705f500e9c140c03a7072d00e9c017c03a704f700e9c131c03a7035f00e9c179c03a705eb00e9c17bc03a706d700e9c144c03a7069300e9c1b8c03a7052700e9c09ec04d9015f801f8057e0a52015f83348057e0cbe015f82668057e022a015f827c8057e024a015f82518057e02be01d381e48074e064a03ca8092c1334024b065f0092c1944024b06550092c0454024b04f90092c042c024b03890092c0e2c024b03550092c1e9c024b003f0092c14a4024b06690092c19d4024b06710092c14ac024b012500e9c1a7403a7079100e9c12ac03a7037101e540456099a0115832f804560eea0115808a8074e0ec201d383d38074e0f2a051880afc128c02bf04cd00afc130402bf066900afc197c02bf065300afc193c02bf010b00afc13c402bf069f00afc1e3c02bf03c900afc0f2c02bf034f00afc01dc02bf04bf01974042e0e1e010b808f8042e09ea0502803bc12dc00ef04a3003bc19a400ef065f003bc19d400ef0655003bc194400ef064d003bc192c00ef0647003bc13c400ef0389003bc1e9c00ef06b3003bc11e400ef037d003bc13ec00ef04fd003bc0c1c00ef03d5003bc0fa400ef0679003bc12140929) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x17d829e805f60a82017d82a2805f60a92017d82a7805f60aaa017d82ac805f60aba017d82b0805f60aca017d82b4805f60ada017d834c805f60ae2017d82ba805f60af2017d833a805f60a4a017d82d7805f60d6e017d82d6805f60e92017d82cd805f60ce6017d8338805f60cde017d8273805f60bfa017d80af805f60422017d80f7805f603e6017d82c7805f60b0a017d82cb805f60b16017d82c0805f60afa017d82e5805f60c8a017d802f805f604ea01ea80afc17f402bf04e700afc12f402bf021900afc0a0402bf005f00afc17bc04d9015380308054e0086015380588054e097a015382608054e09b6015383c68054e0a22015382928054e0ce2015382d88054e09da015380fc8054e024a015381088054e04320153810e8054e0452015381658054e00ba0153837b8054e0e8e015383658054e0562015382da8054e0b8a015383a18054e0c62015382818054e0d660153827d8054e0f06015382d98054e0d6a015380a88054e035e0153830c8054e0362015382678054e02a6015f80be8057e0c7a06128030c010c00c300b10030c12f400c304c10030c00fc00c305290030c19a400c3065f0030c13bc00c3006100afc14ac02bf012500afc080c02bf02e100afc0b7402bf02e500afc148c02bf017500afc057c03b706f700edc1d1c03b701db00eec142403bb002900eec145403bb039f00eec0e04079501db801f8076e0a5201db83348076e0cbe01db81c38076e079601db81e28076e072e) (ReplayFast.packedGroup 1 0x5f60162017d825e805f609b6017d82a9805f60c9a017d8288805f60a9a017d83bc805f60a72))))
def a1 : List (Nat × Nat) := [(33,0x30416e0a804981840ba058014007c032016), (48,0x30416e0a804982040c2058014007c032016), (59,0xff07e83701820be05b82c415009304802340f8036), (133,0x1c005b80fc06e01f), (138,0x6082dc15009302080fc05001f), (146,0x7f030416e0a804980fc05001f), (169,0x30416e0a804981fc0c2058014007c032016), (175,0xb082000f207602c0080032016), (186,0x6e02f01700b7054026012608103e01e00c2028), (190,0x54024c10007903b01840b8058014007c032016), (233,0x2000ff07e838016e0a804c024c0f0028), (245,0x2f00f8054024c10007603a0160050019), (317,0x1fa0fa07c837018207c), (324,0x6e03041780a8049824405001c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54d00eec1de403bb053900eec14f403bb054100eec151403bb054900eec153c03bb055500eec156403bb055d00eec158403bb056500eec15a403bb056d00eec1a6403bb057100eec15d403bb057900eec194403bb064f00eec0ca403bb04b500eec0d2403bb064700eec192403bb02fd00eec06dc03bb015300eec165c03bb058f00eec01ec03bb04a300eec0e8c03bb034300eec143403bb006f00eec075403bb01ef00eec142403bb04c300eec19a403bb065500eec194c03bb039300eec1af403bb060100eec0f2c03bb04cb00eec06fc03bb052300eec06ac03bb06f300eec085c03bb004700eec011403bb002900eec005403bb051500eec0df40a2501bf8286806fe098201bf81c0806fe070a01bf828a806fe0a2601bf8014806fe002a01bf804a806fe0146008280dbc00fc036f052900dbc19a4036f065f00dbc149c036f04ab003b4054e0ce2015383378054e036e015380df8054e0b0a015382be8054e0b160580803dc049400f7052b003dc010c00f7050b003dc0d2400f70509003dc0d0c00f7050d003dc130c00f7003f003dc14a400f70669003dc1e3400f70655003dc194c00f701d5003dc01bc00f7007b00a9c13a402a7028d00a9c146402a7039701c9401ee0ce2007b826d801ee0982007b8339801ee0a56007b80fc801ee085e007b815a801ee057e007b8164801ee0596007b804a801ee039a007b8107801ee0972007b8014801ee0056007b8268801ee09a6007b80d5801ee0a2a007b828f801ee0a46007b823180fea00ef0529003bc19d400ef0655003bc193c00ef064d003bc191c00ef0527003bc1a4c00ef065d003bc120400ef047d003bc174c00ef0477003bc110c00ef03df003bc0d4400ef0679003bc13f400ef044d003bc1acc00ef0499003bc140c00ef0489027b4010e09820043826d8010e007e004382948010e0cd2004383c68010e0cbe004382a98010e0c9a004382888010e0a9a004383bc8010e0a720043829e8010e0a82004382a28010e0a92004382a78010e0aaa004382ac8010e0aba004382b08010e0aca004382b48010e0ada0043834c8010e0ae2004382ba8010e0af20043833a8010e0a4a004382d78010e0d6e004382d68010e0e92004382cd8010e0ce6004383388010e0cde0043832a8010e0c9e004383238010e097a004380588010e00860077826a801de0382007780e2801de038e007780dc801de0afa0077828d801de0a4e007782c2801de0b0200778255801de0d26007782c5801de03a60077832e801de09020077823e801de0b2e00778295801de024a007782e9801de08ee00778222801de0886007782c7801de03f2007781a8801de0cf200778291801de085e00778226801de05c20077824c801de092600778274801de0d1e00778244801de0d160077826b801de056a0077828c801de0ed60077815f801de05960077803d801de0a3e007783dd801de012a00778269801de097203fa8021c02c4008704bd0021c136c0087003f0021c14a4008706690021c1e340087065f0021c154c0087064d0021c14440087054d0021c1de4008705390021c14f4008705410021c1514008705490021c153c008705550021c15640087055d0021c1584008705650021c15a40087056d0021c1a64008705710021c15d4008705790021c19d4008705250021c16bc008706b70021c16b4008707490021c166c008706730021c19c40087066f0021c19540087064f0021c191c00870043003bc014400ef0053003bc13c400ef0585003bc1acc00ef04fd003bc1e0c00ef057d003bc160400ef058b003bc165c00ef058f003bc07bc00ef0153003bc13bc00ef007700eec076c03bb04f900eec1a7c03bb04ff00eec066403bb021300eec0b2c03bb01dd0114c08140453052b0114c0b84045302dd0114c148c045305270114c1a4c0453065d0114c174c0453067f0114c0d44045304510114c0e14045304990114c0f2c045304e90114c0e7c045306d30114c09340a290205801f808160a52020580ed8081609de0205826d808160cd20205832f808160746020580e9808160f4e020581e58081605e6020581c08148a03bb003f00eec14a403bb01db00eec13bc03bb04db00eec19a403bb065f00eec133403bb012500eec1e9c03bb03cb00eec074c03bb038100eec0bcc0a45019980cc80776032601dd828d807760e1a051c80edc13bc03b704db00edc0b9403b702f700edc074c0a55017d80d4805f6034a017d828d805f60e1a051c803bc13bc00ef003f003bc14a400ef0669003bc197c00ef04d7003bc075400ef074f003bc05d400ef0755003bc0bdc00ef02dd003bc14ac00ef03a3003bc01dc0795015383398054e0cea015382928054e0b5e0153835b8054e0b5a015383a48054e0b36015383388054e0086015380298054e0b0a015382a98054e0c9a015382888054e0a9a015383bc8054e0a720153829e8054e0a82015382a28054e0a92015382a78054e0aaa015382ac8054e0aba015382b08054e0aca015382b48054e0ada0153834c8054e0ae2015382ba8054e0af2015383378054e00a2015382788054e0d66015383c18054e0afa015382c08054e0b16015382cb8054e0b1e015380f78054e01620153826d8054e02a6017d8108805f60d9a017d80e8805f60e9e017d828e805f60a12017d8386805f60352051a80a9c00fc02a7052900a9c19a402a7078d00a9c195402a7065300a9c0a0402a702cb00a9c018402a7052b00a9c049402a702b500a9c13a402a7028d00a9c146402a7039701c94018609e2006183598018609fa0061825e80186007e00618294801860cd2006183c6801860cbe0061833a801860caa00618328801860c9e00618326801860c8e006181d1801860946006180e980186071200618273801860bfa006181368018608f2006182f6801860be20061832e801860cfe0061833c8018606a20061824280186089a04988021c12f4008704db0021c00fc008705290021c1e34008700430030c018402a7015300bec14ac02fb017d00edc128c03a5) (ReplayFast.packedGroup 4 0x571003dc15d400f70579003dc194400f7064f003dc0ca400f704b5003dc0d2400f70647003dc192400f702fd003dc06dc00f70153003dc165c00f7058f003dc01bc00f701d5003dc07bc00f70509003dc130c00f7003f003dc14a400f7007b0091c08a4024704870091c010c0247050b0091c197c024704d50091c1c84024704c30091c0d0c024706510091c193c024703290091c12d4024703490091c191c024706490091c0bf4024705090091c19cc024706750091c1494024705af0091c1adc024705ad0091c1d240247059b0091c154c0247064d0091c14440247054d0091c1de4024705390091c14f4024705410091c1514024705490091c153c024705550091c15640247055d0091c1584024705650091c15a40247056d0091c1a64024705710091c15d4024705790091c06dc024701530091c165c0247058f0091c07bc0247050d0091c07540247006f0091c08a40247003f0091c14a40247007b0091c128c024703a30091c19a4024706550091c194c024703950091c0e4c024701dd0091c048c052306bd0148c047c052305150148c0f2c0523037101c5408a60a1a0229827b808a60a3202298281808a60c0202298359808a60e1a022980be808a60a3a02298379808a6002e0229810d8020a03bb003f00eec14a403bb004300eec142c03bb065f00eec135403bb072100eec19cc03bb067500eec149403bb05af00eec1adc03bb05ad00eec1d2403bb059b00eec154c03bb064d00eec144403bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65f003dc135400f70721003dc0d0c00f7050d003dc19cc00f70675003dc149400f705af003dc1adc00f705ad003dc1d2400f7059b003dc154c00f7064d003dc144400f7054d003dc1de400f70539003dc14f400f70541003dc151400f70549003dc153c00f70555003dc156400f7055d003dc158400f70565003dc15a400f7056d003dc1a6400f7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x50b003dc197c00f70651003dc193c00f70649003dc191c00f704d5003dc1c8400f70329003dc0d2400f704b5003dc0bf400f701b7003dc072c00f70043003dc142c00f7) (ReplayFast.packedGroup 0 0x3dc010c00f7))))))
def a2 : List (Nat × Nat) := [(33,0x6082dc15009303080a003e019), (48,0xbc03fc1c00c105b82a012608002c00d8050019), (59,0x8003601920bc05c02dc15009304481f00f0028), (61,0x6082dc150093030816405001f), (169,0xdb46af04981e40c2059), (190,0x7141500930308144050011), (204,0x714150093030814409e028), (223,0x3c41820b1054027012605e02e00f8078028010007c034011), (237,0xfd05b82a01300930408184082028), (258,0x1fe0c105b82a0130093040818406c028)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c3004bc1304012f003f004bc14a4012f0669004bc197c012f0655004bc1944012f064b004bc1924012f0647004bc0254012f009700f9c16ec03e7002900f9c007403e7002b00f9c016403e7053100f9c145403e7053500f9c13fc03e7039f00f9c14dc03e7069f00f9c0e2403e7038b00f9c14cc03e704f900f9c0d5403e7052f00f9c0f0403e7052d00f9c1ed403e705cd0374407be0ce601ef8338807be03de01f380f980a760b1e029d82c280a760b2e058a803bc010c00ef050b003bc136c00ef0291003bc0d2400ef0509003bc0d0c00ef050d003bc130c00ef01b7003bc01ec00ef003f003bc14a400ef0669003bc1e3400ef065f003bc19d400ef0655003bc194c00ef064d003bc0e5c00ef0077014ec17c4053b0693014ec1a5c053b0527014ec0a74059304ed0164c121c059303950164c0e4c059306bd0164c01b4059304f90164c0f2c059307110164c13c40593010b0164c17dc0593026d0164c09e4059302810164c0b2405d304d90174c127c05d3049d0174c11e405d3068d033c40b26098202c9804a80b260d9a02c9801480b26035602c9828a80b2607020522814ec00fc053b0529014ec01dc053b0693014ec149c053b05f1014ec010c053b050b014ec136c053b0291014ec0d24053b0509014ec130c053b01b7014ec01ec053b078d014ec14ac053b0125014ec07e4053b029d0164c148c059301ab0164c1b3c059302810164c0b2c0593026d0164c1a9c059304ff035240a760a56029d80fc80a76024a029d801f80a760a52029d803b80a760d26029d829380a760be2029d81cb80a760086029d828580a7609b6029d814880a760692029d828480a760686029d828680a760986029d80db80a7600f6029d833480a760f1a029d832f80a76052e029d814080a7604da029d82fd80a760bee029d81e580a76070207a6814bc14a4052f0693014bc149c052f05f1014bc136c052f0211014bc1b34052f04d7014bc078c052f019f014bc1474052f04ff014bc113c052f06a5014bc1254052f026d014bc13a4052f02cf0365401de072e00778021801de0a160077826d801de0522007781a4801de0a12007781a1801de0a1a00778261801de036e0077803d801de007e00778294801de0cd2007783c6801de0cbe00778339801de0ca20077839a801de0a5600778092801de03f20077803b80a5e0dca0297827480a5e0d960297836e80a5e0596029780d580a5e0422029783a08148a00ef052b003bc07e400ef0125003bc010c00ef050b003bc136c00ef0291003bc0d2400ef003f003bc14a400ef0669003bc197c00ef0675003bc19c400ef0655003bc194400ef0327003bc06fc00ef0077014bc139c052f0297014ec0f2c053b0775014ec0e24053b038b014ec0d540d390297832f80a5e007e0297829480a5e0cd20297802180a5e0a160297826d80a5e0522029781a480a5e037e0297819380a5e00ee0297825a80a5e0a12029781a180a5e0a1a0297826180a5e036e0297803d80a5e0996029781e080a5e09f20297814b80a760702029d81be80a760a46029d828980a760356029d836780a76002a029d810b80112052f0509014bc1304052f04db014bc1454052f07a7014bc00a4052f070f014bc140c052f04f5014bc01b4052f0095014bc027c052f021d014bc011c052f0211014bc06ac052f0741029140a460a160291801f80a460a520291833480a460cbe0291839180a460e7e0291823280a4605f60291825580a460d26029180ee80a46072e029181e780a460792029181bf80a460eea07a680eec19a403bb065f00eec195403bb064f00eec197403bb05d300eec19bc03bb064d00eec192c03bb064700eec13dc03bb050300eec1acc03bb04fd00eec19fc03bb066b00eec0d4403bb06d500eec115403bb03e700eec132403bb038300eec126403bb036d00eec0f3c03bb04c700eec1a4403bb039f01ad406de008601b78285806de09b601b7801f806de0a5201b78334806de0cbe01b78337806de0caa01b78327806de0c8e01b78277806de036e01dd8391807760e7e01dd82328077605f601dd8273807760d2601dd832e80776045201dd836280776072e01dd83598077603ba0291827e80a4604f60291824c80a460cfe029181f6819aa045304ef0114c00fc045305290114c19a40453065f0114c0f3c045303c90114c04dc0e7101b78277806de00f601b78021806de0a1601b7826d806de007e01b78294806de0cd201b7832f806de0ce601b78328806de098601b781a1806de069201b78286806de0a1201b780db808a60a4e02298091808a60d260229828d808a60352022980df808a60dca022980ee808a6072e02298243808a60a56022980fc808a605c202298172808a60a46022981e5808a60e8202298265808a60702022981c2808a604260229828a808a60a260229810b808a600520229800a8012203bb003f00eec14a403bb066900eec197c03bb065500eec193c03bb052700eec1a4c03bb065d00eec174c03bb04ef00eec19d403bb066f00eec194403bb064d00eec191c03bb04f700eec140c03bb06b300eec13f403bb067f00eec19ac03bb035100eec1b5403bb045500eec0f9c03bb01dd0114c0e8c045304750114c12140453038d0114c120c04530683033c40776099201dd8274807760cea01dd8339807760a5601dd82468077605c201dd8348807760a4601dd81c280db2037f064900dfc191c037f04b5017e406de008601b78285806de069201b78284806de068601b78286806de098601b78277806de007e01b78294806de0cd201b7832f806de0c9a01b78325806de05ee01b78179806de05ba01b7827c806de0a4601b78295806de074601b781e5806de070201b781c2806de0a2a01b783d3806de0a2601b78387806de024e01b78305806de0a0601b78396806de09ea01b7827b806de098e01b781ae806de00da01b781c7806de08ae01b78224806de093a01b7824a806de09b201b7826b806fa0247050b0091c19440247064f0091c149c024704150091c01dc0651) (ReplayFast.packedGroup 4 0x779001ec14e4007b053d001ec1504007b0545001ec1524007b054f001ec1554007b0559001ec1574007b0561001ec1594007b0569001ec15b4007b0699001ec15c4007b0575001ec15e4007b0675001ec1494007b05af001ec1adc007b05ad001ec1d24007b059b001ec19cc007b066f001ec01dc007b04f7001ec1464007b0503001ec01b4007b0601001ec1acc007b0783001ec05f4007b057d001ec1604007b01ef001ec1b34007b0217001ec086c007b021d001ec0884007b01f3001ec0254007b0097001ec00ac007b0597001ec13fc007b058f001ec1a7c007b01d5001ec13e4007b0085001ec020c007b05e3001ec00f4027101f38284807ce007e01f38294807ce0cd201f3832f807ce099a01f3808a807ce023e01f3827c807ce079601f383d3807ce0d3e01f38265807ce06fa01f3827f807ce0a2601f38015807ce002a0048804bc1934012f0511004bc1534012f0553004bc19bc012f06b3004bc1e0c012f057d004bc1624012f0583004bc15ec012f0577004bc15cc012f069b004bc15bc012f056b004bc159c012f0563004bc157c012f055b004bc155c012f0551004bc152c012f0547004bc150c012f053f004bc14ec012f0671004bc1de4012f0539004bc14f4012f0541004bc1514012f0549004bc153c012f0555004bc1564012f055d004bc1584012f0565004bc15a4012f056d004bc1a64012f0571004bc15d4012f0579004bc1604012f058b004bc1614012f04fd004bc13ec012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43001ec142c007b04db001ec0a44007b0349001ec1424007b0343001ec1434007b04c3001ec06dc007b007b001ec1304007b0553001ec1934007b0511001ec1534007b) (ReplayFast.packedGroup 0 0x7b))))
def a3 : List (Nat × Nat) := [(30,0x80030416e0a8049818405001f), (145,0x4001920bc05c02dc15009303e01e0050018), (219,0x6082dc150093040818405001f), (223,0xc8054024c120089), (238,0x8003f41e80c806082e816e0a8050024c12207c), (247,0xde06c504981840be01f), (276,0xc105f02dc1500a004982040c2028), (328,0x70030416e0a8050024c050018), (331,0x5802000f507882f015009304001fc0f807603081780b003e014008003a011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51f0174c140c05d3072d0174c117c05d3042b0174c13d405d304f70174c0e3c093902c9825580b26095a02c9829380b260a4602c980e380b26035606ce814bc14a4052f0553014bc1934052f0511014bc1534052f0779014bc14e4052f053d014bc1504052f0545014bc1524052f054f014bc1554052f0559014bc1574052f0561014bc1594052f0569014bc15b4052f0699014bc15c4052f0575014bc15e4052f0675014bc1494052f05af014bc1adc052f05ad014bc1d24052f059b014bc19cc052f0671014bc19bc052f029d014bc0754052f01df014bc163c052f057d014bc165c052f0581014bc162c052f0585014bc06e4052f06cd014bc06ac052f0523014bc0a5c0e81029d826d80a760422029d810780a7609aa029d80e280a76038e029d80d580a760a36029d829380a760a46029d822280a760d26047c813fc064c04ff0077013fc142c04ff04db013fc00fc04ff0529013fc19a404ff0673013fc19c404ff051f013fc10cc04ff019f013fc128c04ff01d3013fc071c04ff06cf013fc1b3404ff0213013fc148c04ff01db013fc081404ff04d7013fc078c04ff04f9013fc1c3c04ff051d013fc140c04ff072d013fc113c04ff04f5013fc13dc04ff038f024a408a60522022980c9808a603f20229801e808a60a1e022981d0808a609b60229801f808a60a5202298334808a60cbe02298339808a60ce202298329808a60ca20229835f808a60e4a02298114809fe00f6027f818b809fe04fe029d821980a760946029d81e480a76079e029d830380a760996013880c9c00f40327050f00c9c0e84032704db00c9c00fc0327052900c9c19a40327065300c9c19440327064f00c9c14340327033b00c9c1afc0327072500c9c08a40327033100c9c0c5c032704d700c9c107c0327051f00c9c083c03270193028e40a46007a0291828780a4605020291803d80a460522029d819d814320523003d0148c143c052302810148c01ec0523033f0148c14240523021b0148c01dc0523050b0148c0e840523003f0148c14a4052306690148c197c052304bf0148c1724052301250148c0a44053b051d014ec078c053b0017014ec0204053b0607014ec01f4053b060b014ec13e4053b04f5014ec1464053b0791014ec144c053b0503014ec0d5c053b070f03d340a46024a0291801e80a460a1e0291814080a4600f60291819f80a460a120291816580a460432029180fc80a4600ee0291828580a4609b60291801f80a460a52029183c680a460cbe029180f980a4609aa029180e280a46038e0291828d80a460a4e0291838680a4609560291834980a4608fa0291835980a4603a60291822280a460a060291829580a460a46029183a180a460db606d280fcc01dc03f3050b00fcc00f403f3050f00fcc0e8403f3003f00fcc14a403f3066900fcc197c03f305f900fcc17d403f305fd00fcc13c403f307a700fcc149c03f306b300fcc12ac03f3069300fcc13f403f303cb00fcc0df40e6d01f38285807ce0b9201f3802d807ce036e005e803dc00f400f7050f003dc0e8400f704db003dc00fc00f70529003dc19a400f7065f003dc19cc00f70671003dc194c00f70651003dc1afc00f70725003dc01ec03e7031700f9c13c403e7043300f9c1dd403e704a301e4406de0c9201b782db806de0a6201b7833a806de0a4a01b782d7806de0d6e01b782d6806de0e9201b782cd806de0c9a01b78288806de0a9a01b782a9806de0ce601b78338806de0c9601b78323806de000601b78002806de0a5a01b7828d806de0a5e01b78386806de0a6601b78359806de09e201b78281806de00aa01b7827a806de0b0a01b7803a806de00e201b782c7806de0a6a01b782cb806de0a6e01b782c5806de0a7601b782bf806de0a7e01b782bd806de0a8601b782bb806de0a8e01b782b9806de0a9601b7834d806de0aa201b782b7806de0aae01b782b5806de0ab601b782b3806de0ac6055e8092c01dc024b050b0092c1724024b02810092c086c024b02190092c00f4024b050f0092c00fc024b05290092c19a4024b00430092c1acc024b007b0092c0cfc024b05090092c025c024b051d0092c1c34024b051b0092c0014024b012500dbc071400b5012582e480496097e012582ef804960bfa01258042804960a4e0125826b81d4a012f04bf004bc078c012f00170043401ee00ee007b8285801ee007a007b8287801ee0742007b826d801ee007e007b8294801ee0ce6007b8338801ee0ca6007b8328801ee0d7e007b8392801ee0452007b818b801ee0a02007b8219801ee0d3e007b8251801ee03a6007b827c801ee038e007b83ba8018200ef003d003bc143c00ef04db003bc12f400ef033d01484010e0a060043827a8010e0c02004382788010e097e004381108010e04360043810c8010e0aa6004383268010e0a22004382a68010e0ef20043829c8010e0a7a004382a08010e0a8a004382a48010e0a9e004382aa8010e0ab2004382ae8010e0ac2004382b28010e0ad2004382b68010e0d32004382b88010e0aea004382bc8010e0cea004382928010e0b5e0043835b8010e0b5a004383a48010e0b36004383398010e0ce2004383378010e0a16004382e48010e0bea004380428010e09ae004380ea8010e03be004380f18010e0b1e004382be8010e0a3a004382cb8010e0b02004383a88010e0b16004382938010e0b0a004380e38010e00aa005e801ec136c007b003f001ec14a4007b0669001ec1e34007b0655001ec194c007b0043001ec142c007b007b001ec06dc007b0291001ec130c007b0343001ec0d24007b050d001ec1424007b003d003bc128c00ef04ab003bc0ed400ef03c3003bc12b400ef052b003bc049400ef0527003bc13e400ef0523003bc07e400ef01ab003bc1b3c00ef06dd003bc086c00ef0281003bc0b2c00ef04e9003bc0ac400ef06a7003bc090c00ef04ff003bc145400ef069f003bc1a9400ef0503003bc09b400ef04f7003bc1d0c00ef05e9003bc17bc00ef0395003bc1ba400ef0357003bc00540a25) (ReplayFast.packedGroup 3 0xdb80cf8036e03b600db81e58036e099600db827c8036e03f200db826d8036e070200db81c28036e0a2a00db83d38036e0a2600db83878036e002a00db83058036e0a0600db827a8036e09ee00db80658036e01b600f1806e803c6042600f1826a803c6038a00f180e3803c60a3600f18293803c60d2600f18222811f201bb0529006ec135c01bb01e3006ec05d401bb051d006ec0b7401bb044f006ec14ac01bb0487024a4036e0b9200db825f8036e040e00db81048036e010200db80478036e01ba00db802d8036e00be00db80208036e01e200da80cfc142c033f04db00cfc14a4033f029700cfc14ac033f01d300cfc071c033f06cd00cfc05f4033f01ab00cfc067c05d306b30174c148c05d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x529006dc19a401b7078d006dc197c01b70291006dc064c01b70229006dc0cfc01b70509006dc0b2401b7019f006dc036c01e305230078c0b8401e302f30078c074c0a5500db801e8036e0a1e00db81d08036e007e00db82948036e0cd200db803b8036e0a1600db81488036e045200db819f8036e0a1200db81648036e0cbe00db83c68036e0326) (ReplayFast.packedGroup 0 0x6dc01dc01b7050b006dc00f401b7050f006dc0e8401b704db006dc00fc01b7))))
def a4 : List (Nat × Nat) := [(30,0x30416e0a8049818405001f), (33,0xdb85841fa0bc0540260126061014008003a01a), (59,0x30416e0a804c824c0c2028), (61,0x17806082dc1500a004981840bc028), (75,0x8e018409a02000e8068028011), (109,0xc105b82a012606102f00f8050020), (110,0x4001e20bc05d82e016e0a804c024c10207c030817405001d), (146,0x5841820b7054024c0c205e014008003a01a), (201,0x2c00c105b82a012606102f00a004001c), (219,0x19a0a804980a003a01b00c805c022009), (249,0x8c033415009804981600700280100074036011), (252,0x30416e0a80498184072028), (319,0xb0037c19c0c105b82a012606102f00a0040011), (334,0x2c010007e82e015009304001840bc05c0140080032011), (356,0xb004041fa0c1054024c0c205e0140080032011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49d006dc1a5c01b70479006dc1a340cf1007d803d801f609b2007d803b801f6007a007d8287801f60742007d826d801f6007e007d8294801f60cd2007d832f801f60c9a007d8325801f609de007d80ed801f60406007d827c801f60796007d8295801f603a6007d8102801f605e6007d8387801f60a46007d8281801f60e5a007d81c0801f6070a007d827a801f609ee007d8263801f6071e007d81ae801f60d1a049c803dc03c400f701f9003dc01dc00f7050b003dc00f400f7050f003dc136c00f7003f003dc14a400f70669003dc197c00f70673003dc19bc00f700db003dc064c00f704bf003dc172400f7007b003ec0cfc00fb0509003ec037400fb0219003ec049400fb011d003ec017c00fb01f3003ec01f401df00ef00bac147402eb020500bac078c02eb052b00bac108c02eb02dd00ba404760326011d825f8047601e2011d806d8047600ee011d82858047609b6011d801f804760a52011d8334804760cbe011d82a9804760c9a011d8288804760a9a011d83bc804760a72011d829e804760a82011d82a2804760a92011d82a7804760aaa011d82ac804760aba011d82b0804760aca011d82b4804760ada011d834c804760ae2011d82ba804760af2011d833a804760a4a011d82d7804760d6e011d82d6804760e92011d82cd804760ce6011d8338804760cde011d832a804760c9e011d83238047609aa011d80e080476038a011d80e3804760372011d82be804760a36011d8293804760b0a011d82c0804760956011d83498047608fa011d82c58047603a6011d832e804760882011d8221804760b2e011d8295804760ba6011d833c8047606a2011d82c7804760ed2011d82268047603aa011d8359804760926011d83868108a00fb00f1003ec064c00fb00dd003ec049400fb0281003ec086400fb003d003ec143c00fb007b003ec0cfc00fb0509003ec01dc00fb050b003ec172400fb04bf003ec036c00fb01f9003ec0e8400fb04db003ec00fc00fb0529003ec197c00fb0675003ec19cc00fb0671003ec19bc00fb0655003ec194400fb064d003ec016c00fb005f003ec07cc00fb0005003ec03bc00fb051d003ec146c00fb04f1003ec0e2400fb038b003ec018400fb01e3003ec069400fb0017003ec1acc00fb0355003ec1b8400fb0423003ec13ec00fb04fd003ec1a7400fb007d008ec0f4c023b027b008ec1464023b0489033c40376007a00dd82878037600f600dd819f803760a1200dd80c98037601e200dd806d8037603f200dd803b803760a1600dd826d80376007e00dd8294803760cd200dd83c6803760cbe00dd82a9803760c9a00dd8288803760a9a00dd83bc803760a7200dd829e803760a8200dd82a2803760a9200dd82a7803760aaa00dd82ac803760aba00dd82b0803760aca00dd82b4803760ada00dd834c803760ae200dd82ba803760af200dd833a803760a4a00dd82d7803760d6e00dd82d6803760e9200dd82cd803760ce600dd8338803760cde00dd816480376040e00dd809d8037604ea00dd806e80476053a011d826b8047603aa011d80ef8047603c6011d82c7804760afa011d828e804760b2e011d82c0804760b16011d82c2804760372011d81068047602fa011d80d5804760d66011d8291804760ea2011d83a0804760a4e011d8271809b201bb003d006ec143c01bb03a1006ec00fc01bb0529006ec19a401bb0077006ec142c01bb00f1006ec01ec01bb033f006ec142401bb02c9006ec197c01bb019f006ec0f2c01bb04f9006ec064c01bb00db006ec136c01bb0209006ec0374023b0213008ec06b4023b017d008ec148c023b06b3008ec0e04023b04f1008ec140c023b0515008ec047409e900dd803b80376007e00dd8294803760cd200dd832f8037609ae00dd80ba8037605ba00dd8179803760a5600dd829180376040a00dd806e808a60e1e0229827b8140a0413050b0104c136c041304d50104c0714041301c70104c146c041305270104c074c041306930104c11f40413052b0104c1114041302e102914081e0a16020782e48081e09b60207810380826041202298114809fe09aa027f80e2809fe038e027f828d809fe0a4e027f80e9809fe0d26027f823e809fe0a56027f8222809fe05c205228114c142c045305c90114c136c0453005b0114c017c045302130114c0014045300ef0114c078c0453051b0114c13c40453051d0114c1c340d6502098285808260412022980be808a600be02298359808a601de04f08103c142c040f05c90103c136c040f05530103c1934040f05110103c1534040f07790103c14e4040f053d0103c1504040f05450103c1524040f054f0103c1554040f05590103c1574040f05610103c1594040f05690103c15b4040f06990103c15c4040f05750103c15e4040f06750103c1494040f05af0103c1adc040f05ad0103c1d24040f059b0103c19cc040f06710103c19bc040f029d0103c0754040f01df0103c163c040f057d0103c165c040f05810103c162c040f05850103c06e4040f020d0103c017c040f017d0103c03bc040f04f103594067e007e019f82948067e00ee019f82858067e01e2019f801e8067e0a1e019f803d8067e067e019f82848067e0592019f80c98067e01b6019f832f8067e0d8e019f80988067e0a06019f814e8067e0d66019f80f18067e09f6019f827e8067e02fa019f828e8067e07a2019f83668067e038a051a803dc03c400f7003d003dc143c00f703a1003dc136c00f7003f003dc14a400f70669003dc197c00f70673003dc19c400f70653003dc194400f706bf003dc1c9400f7007b00cfc0c5c033f028100cfc10cc033f027f00cfc128c033f050900cfc0f24033f030d00cfc1dd40f4d019380788064e007a019382878064e0a1a019380c98067e0676019f8140801ea01e300770078c142c01e3003d0078c143c01e303a10078c00fc01e305290078c19a401e3065f0078c194c01e3064f0078c130c01e300bf0078c02dc01e300bd0078c1c9401e303cd0078c143401e305090078c0c640665) (ReplayFast.packedGroup 5 0x7b003f001ec14a4007b0669001ec154c007b064d001ec1444007b054d001ec1de4007b0539001ec14f4007b0541001ec1514007b0549001ec153c007b0555001ec1564007b055d001ec1584007b0565001ec15a4007b056d001ec1a64007b0571001ec15d4007b0579001ec19d4007b0525001ec16bc007b06b7001ec16b4007b0749001ec166c007b066f001ec194c007b0651001ec136c007b003d0021c143c008703a10021c01dc0087050b0021c07e4008700f10021c01ec008704d90021c1afc0087033b0021c0cfc0087050d0021c1424008705c90021c01f4008700610021c14ac008707c10021c16040087057d0021c077c008707830021c0704008706b30021c140c008704f50021c1804008700ef0021c147400870043008ec082c023b01ab008ec148c023b04ad008ec00f4023b050f008ec0e84023b0651008ec194c023b007b008ec1364023b06bf008ec0cfc023b0509008ec01f4023b033b008ec1434023b066f008ec154c023b064d008ec1444023b054d008ec1de4023b0539008ec14f4023b0541008ec1514023b0549008ec153c023b0555008ec1564023b055d008ec1584023b0565008ec15a4023b056d008ec1a64023b0571008ec15d4023b0579008ec19d4023b0525008ec16bc023b06b7008ec16b4023b0749008ec166c023b0061008ec14ac023b07c1008ec1604023b057d008ec077c023b0077008ec142c023b01c1008ec03c4023b04db008ec00fc023b0529008ec19a4023b01f9008ec1e0c023b06b3008ec1724023b0503008ec13d4023b0601008ec03bc023b051d008ec010c023b020b008ec06a4023b051b008ec06ac023b0523008ec134c023b065f008ec0cd4023b01f5008ec147c023b0311008ec1e9c023b0775008ec1e34023b064b008ec191c023b03cb008ec0e14023b0513008ec0054023b0081008ec0c24023b011d0092c09dc024b05270092c191404d9011d8227804760caa011d8327804760c9a011d8323804760d26011d832e804760ba6011d82228047606a2011d838e804760e7a011d81f980faa008702190021c07cc008500ef80d2803be002e06e08030c01f400c300770030c142c00c3003d0030c143c00c303a10030c194400c306530030c01ec00c304d90030c1afc00c3033b0030c143400c305c90030c0cfc00c305090030c0cd400c304b90030c03c400c301f90030c136c00c3003f0030c14a400c306690030c197c00c306550030c128c00c301d30030c071c00c300db0030c1acc00c304fb0030c13f400c3017d0030c037400c307a70030c0e2400c3038b0030c018401df04790077c0dcc01df02730077c09d401df02770077c0a0401df03cb0077c1ed401df004b0077c017c01df020b0077c181c01df06e90077c06dc01df01e3028e403760eea00dd827c81c3a01b704ed006dc19d401b7064d006dc140c01b7072d006dc13d401b704f7006dc0e3c01b70735006dc127c01b7))
def a5 : List (Nat × Nat) := [(30,0x1820b7054024c0c2028), (109,0xdb84001fe0fd070037817c0bc05b827012607c), (110,0xdb030416e037), (119,0x10006102e016009a03c0100074028011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12500bac142c02eb073f00bac0bec0e4501258036804960c02012582e480496010a0125805180496057a0125837b80496012a0125815a8049605620125802780496005e012581458049604960125835a80496045606348073c19d401cf05250073c16bc01cf06b70073c16b401cf07490073c166c01cf03a30073c14ac01cf03a10073c143c01cf05530073c193401cf05110073c153401cf07790073c14e401cf053d0073c150401cf05450073c152401cf054f0073c155401cf05590073c157401cf05610073c159401cf05690073c15b401cf06990073c15c401cf05750073c15e401cf066f0073c1b1401cf06b30073c1e0c01cf057d0073c160401cf07850073c143401cf03970073c146401cf006d0073c180401cf039f0073c145401cf04cd0073c00f401cf05210073c197c01cf034b0073c0d3401cf03b10073c142c01cf05090073c172401cf00290073c021401cf00a303d54035e0a1a00d7803d8035e0a3a00d780788035e007a00d782908035e007e00d782948035e0cd200d783c68035e0cbe00d7808e8035e068200d781a58035e069a00d782878035e0a1600d782e48035e01ce00d7827c8035e0d6200d7806b804960f4e012583878049600a2012582fa804960a060125802f8049609ea01258047804960c02012580368021201af04cb006bc143401af0509006bc005c01af05c9006bc144401af05b1006bc0e0401af037d006bc148c01af0513006bc069c01af023d006bc182c01af0081006bc023401af00d70092c095c024b02770092c0124024b00450092c0344024b024f0092c0944024b05b50092c0074024b07010092c0014024b05e10092c17b4024b05d10092c1374024b06370092c1ad4024b06d90092c08dc046900e782868039e007a00e782908039e023a00e781a68039e0a1200e7800b8039e069600e782858039e0b9200e781a08039e0a1e00e780788039e007e00e782948039e095e00e7832f8039e0cea00e7832a8039e0ca200e783268039e0d8e00e783ba8039e078200e783038039e022a00e782fc8039e0a0600e783d38039e071200e781c58039e010200e783598039e06aa00e7809e8039e09f600e7827e8039e0d4200e7809c8039e0a3600e780738049601d6012581e9804960a2601258291804960cf2012582288049608120125822d811b2023b00f1008ec00fc023b0529008ec00f4023b0521008ec12bc023b0669008ec197c023b0655008ec1944023b03c9008ec0f3c023b0775008ec181c023b07a7008ec0e2c023b0763008ec0dfc023b037d008ec0dcc023b0371008ec1724023b05f9008ec1424023b0513008ec1e84023b0791008ec01b4023b011503c9403c6007e00f18294803c6007a00f18290803c6095e00f18334803c60cbe00f18261803c601e2011d83d680f2201e304c30078c197c01e306c50078c0e8401e306b30078c143c01e306a10078c029c01e300a50078c146c01e305090078c142c01e302fb0391401ee0a1a007b801f801ee0a52007b801e801ee0a42007b8257801ee0cd2007b83c6801ee0cbe007b82a9801ee0c9a007b8288801ee0a9a007b83bc801ee0a72007b829e801ee0a82007b82a2801ee0a92007b82a7801ee0aaa007b82ac801ee0aba007b82b0801ee0aca007b82b4801ee0ada007b834c801ee0ae2007b82ba801ee0af2007b833a801ee0a4a007b82d7801ee0d6e007b82d6801ee0e92007b82cd801ee0cde007b820c801ee00ee007b82f8801ee0d26007b8293801ee00f600f18261803c600fa00f18266803c60d8a00f181d0803c6073e00f181d1803c60d6600f18287803c60a2a00f18295803c60f0600f18386803c6015200f18053803c60afa00f1828d803c609f200f181e2803c60a1200f182c0803c60d3e00f181c3803c60f0a00f1827f803c60a4600f18126803c6046600f18158803c6059e0270803dc00fc00f70529003dc197c00f70669003dc00f400f70521003dc12bc00f70419003dc01dc00f70693003dc149c00f705f1003dc143400f7078d003dc01ec01e305090078c0d3401e304070078c10ec01e304d90078c01f401e304cd0078c0e8401e303970078c0e7c01e3050f0078c146401e305150078c01b401e306010078c03c4023b0095008ec028c023b0279008ec0214023b05e30136403c60d8a00f1825c803c6007600f1827f803c60d3e00f18352803c609f200f18136803c6076600f1813b803c6063e00f1825b8020a00fb0669003ec197c00fb0061003ec0f2400fb06c70281401ee0a1a007b801e801ee0a42007b832f801ee0976007b803d801f60b92007d8285801f60696073e803dc12ec00f7050d003dc00f400f70521003dc197c00f70553003dc193400f70511003dc153400f70779003dc14e400f7053d003dc150400f70545003dc152400f7054f003dc155400f70559003dc157400f70561003dc159400f70569003dc15b400f70699003dc15c400f70575003dc15e400f70675003dc149400f705af003dc1adc00f705ad003dc1d2400f7059b003dc19bc00f70043003dc133400f706c5003dc0e8400f70397003dc0e7c00f703a3003dc1acc00f7050f003dc146400f70515003dc14ac00f70783003dc01b400f70029003dc15f400f70581003dc1e1400f707a9003dc180400f700a300424010e0cbe0043801f8010e0a52004383348010e007a004382908010e095e0043820c8010e00ee004380218018200ef0655003bc193c00ef064d003bc191c00ef065d003bc124c00ef06d5003bc174c00ef067d01a8401860cd20061832f801860cea00618338801860caa00618328801860c9a006183598018601ba0061827d8018609fa006181c4801860716006181ea8018606aa0061833c8018608960061824a80186092600618242801860d26069c8021c00fc008705290021c1a4c008705270021c17c40087003d0021c1484008704af0021c19a40087078d0021c197c008704f10021c1dd4008705f70021c1bb4008706ef0021c09b40087050f0021c142c008702750021c014400bd) (ReplayFast.packedGroup 4 0x1af0675006bc149401af05af006bc1adc01af05ad006bc1d2401af059b006bc0e8c01af052b006bc0e8401af050f006bc154c01af064d006bc144401af054d006bc1de401af0539006bc14f401af0541006bc151401af0549006bc153c01af0555006bc156401af055d006bc158401af0565006bc15a401af056d006bc1a6401af0571006bc15d401af0579006bc19bc01af06c5006bc1acc01af0783006bc15f401af0581006bc1e1401af04fb006bc0e5c01af0519006bc133401af0673006bc19c401af01d7006bc05bc01af06a1006bc163c01af051b006bc165c01af058b006bc161401af00d70073c172401cf0053037c4035e007a00d782908035e0cbe00d783288035e0c9e00d782858035e069600d7820880caa00f7050d003dc1e3400f7065f003dc154c00f7064d003dc144400f7054d003dc1de400f70539003dc14f400f70541003dc151400f70549003dc153c00f70555003dc156400f7055d003dc158400f70565003dc15a400f7056d003dc1a6400f70571003dc15d400f70579003dc19d400f70525003dc16bc00f706b7003dc16b400f70749003dc166c00f7066f003dc16c400f7007b006bc147401af00f1006bc035c01cf04cd0073c1b1401cf03a10073c0e5c01cf039f0073c0e8c01cf06b30073c143c01cf05190073c145401cf052b0073c13ec01cf04fd0073c1e0c01cf06a10073c051c01cf01490073c15f401cf051b0073c160401cf07850073c039c02eb))
def a6 : List (Nat × Nat) := [(33,0x3341820be05b82a012608002c00a0040014), (48,0x36c10007e837019a0c105f02dc12607c), (59,0x2000fd07a037019a0bc05c02a012607c), (61,0xc105b82a013809304001700b0028), (62,0x2000fd06e03341820be05b828012607c), (107,0x1820bf05b82a012605d02680a004001d), (120,0x6082dc15009302680a004201d), (142,0x1820be05b82a0140093040013405001d), (146,0x7f027813808003f81d80e406402f017007c03b017808804001f00e8064024004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c90030c00fc00c305290030c00f400c305210030c12bc00c306690030c197c00c300f10030c147400c304190030c01dc00c3007d0030c0184022b070d008ac1014022b065b008ac130c022b0341008ac0d34022b04f1008ac140c022b0505008ac1abc022b050f008ac1424022b010b008ac0144022b04f5008ac13dc022b04d9008ac1be4022b04b7008ac1e7c022b0513008ac1154022b036b008ac0e3c092900f182e4803c6097a00f1801e803c60a4200f1801f803c60a5200f18334803c60f1a00f1832f803c60a2200f182d8803c601e20115808e8045602ea011581a080456069a01158300804560a1e011582848045600da0115800b804560dd2011580478045601460115807f8045604ae0115808a804960a0a012583598049609e2012583ba804960f32012580858049600a2012582fa804960baa012582658049600c60125804d8049601f201258001804960002012583d180496003a0125802080496098a0125828a804960d6a0125837880496070201258063804960a260125829180496018a0125811e804960c7e0250808ac05d4022b0601008ac00f4022b0521008ac0474022b0341008ac143c022b006d008ac1724022b00f1008ac0d34022b0509008ac005c022b06e9008ac04f4022b008d008ac00fc022b0529008ac12bc022b065f008ac19d4022b0655008ac1944022b064d008ac13ec022b04fd008ac1ae4022b03d3008ac0374022b07a7008ac0e24022b038b008ac0d54022b0679008ac039c022b03c1008ac0454024b05f90092c04e4024b07930092c03ac024b05130092c148c024b04510092c1024024b045b02364039e0cbe00e7806e8039e0f4e00e782848039e007a00e782908039e007e00e782948039e0cd200e7827c8039e0d6200e7834f8039e099600e781c08039e09fe00e782918039e005600e780d08012201af003b006bc135401af0043006bc143401af003f006bc14a401af003d006bc148401af04af006bc19a401af078d006bc197c01af0553006bc193401af0511006bc153401af0779006bc14e401af053d006bc150401af0545006bc152401af054f006bc155401af0559006bc157401af0561006bc159401af0569006bc15b401af0699006bc15c401af0575006bc15e401af0675006bc149401af05af006bc1adc01af05ad006bc1d2401af059b006bc19bc01af05b1006bc133401af06c5006bc0e8401af0397006bc0e7c01af03a3006bc1acc01af050f006bc146401af0515006bc14ac01af04fb006bc13f401af0783006bc15f401af0581006bc1e1401af00a5006bc01ec01af051b006bc1c3401af051d006bc035c01cf01470073c05240249007b8294801ee0392007b8350801ee0a4e007b828e801ee0d26007b820c801da0087003d0021c14840087065f0021c19440087064f0021c142c0087034b0195400ee0a1a003b801f800ee0a52003b801e800ee0a42003b8257800ee0cd2003b83c6800ee0cbe003b82a9800ee0c9a003b8288800ee0a9a003b83bc800ee0a72003b829e800ee0a82003b82a2800ee0a92003b82a7800ee0aaa003b82ac800ee0aba003b82b0800ee0aca003b82b4800ee0ada003b834c800ee0ae2003b82ba800ee0af2003b833a800ee0a4a003b82d7800ee0d6e003b82d6800ee0e92003b82cd800ee0cde003b803d800ee09ae003b801d8010e0986004380788010e0a3a0043803b8010e00fa004383498010e099a004383628010e0742004381cf8010e0746004382938010e0d66004382878010e0a2a004382958010e0f06004383868010e0152004380538010e0afa0043828d8010e09f2004381e28010e0a12004382c08010e0d3e004382658010e070e004383c28010e09fe004382918010e01ce004381268010e0336004381198010e059a06f4801dc01ec007704d7001dc14340077003d001dc14840077003f001dc14a400770669001dc1e340077065f001dc154c0077064d001dc14440077054d001dc1de400770539001dc14f400770541001dc151400770549001dc153c00770555001dc15640077055d001dc158400770565001dc15a40077056d001dc1a6400770571001dc15d400770579001dc19d400770525001dc16bc007706b7001dc16b400770749001dc166c00770673001dc19c40077066f001dc00ec0087004300c9c1474032701d700c9c006c032701e700c9c04740327058f00c9c15f40327034100c9c0d2c0327059700c9c16040327050f00c9c142c0327058b00c9c17240327058500c9c014c0327017500c9c18040327006d00c9c02240327008f00c9c09dc0327005f00c9c1794032705f900c9c17d4032701eb00c9c1ac4032704f100c9c1e9c0327069300c9c0df4032706b300c9c1cdc09f90175801f805d60a5201758334805d60cbe0175833a805d60caa01758329805d60ca201758326805d609ea0175828c805d60efa01758281805d6072601758359805d601ba01758244805d609f60175827e805d60d42017581c5805d60a36017581aa805d607a606788021c00fc008705290021c00f4008705210021c12bc0087007d0021c010c02eb034b00bac17240a15003b826b800ee007e003b8294800ee007a003b8290800ee095e003b8334800ee0f1a003b832f800ee0aa6003b8326800ee0a22003b82a6800ee0ef2003b829c800ee0a7a003b82a0800ee0a8a003b82a4800ee0a9e003b82aa800ee0ab2003b82ae800ee0ac2003b82b2800ee0ad2003b82b6800ee0d32003b82b8800ee0aea003b82bc800ee0cea003b8292800ee0b5e003b835b800ee0b5a003b83a4800ee0b36003b8337800ee099a003b8362800ee0742003b81cb800ee073e003b81d1800ee0d66003b8287800ee0a32003b828a800ee0a56003b83c1800ee00da003b82be800ee0b02003b83c2800ee01ae003b828e800ee00ee003b82f8800ee0d26003b8293800ee01ce003b815f800ee059e003b804a800ee04da003b801d805d609fe06a48073c14ac01cf05290073c0ad401cf02b10073c13a401cf02430073c1b0c0a45) (ReplayFast.packedGroup 3 0x6ef0021c142c008705c90021c1b140087065f0021c19a4008706ed0021c143c008700510021c13e40087010b0021c140c008704f50021c01b4008703c90021c1e64008703250021c1424008704c30021c18040087008f0021c0284008700890021c026c0087079f0021c1e8c008705130021c1bc40a29003b8286800ee007e003b8294800ee007a003b8290800ee095e003b8334800ee0cbe003b832a800ee0c9e003b8326800ee0c8e003b801d8010e09aa004380218018601ae00618030801ee0a36007b80e4801ee00f6007d8293801f60d66007d8349801f609e2007d832e801f608fa007d8240801f60f32007d82e9801f609ba007d8340801f60cf6007d81a8801f6070a04468030c010c00c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6183cc80186064a00618284801860986006183008018609ee00618264801860de20061828a801860f460061804d8018601460061804480186010a0061825b80186002e0061826b801860a3a0061836a8018608aa0061832d80186092a006181c780daa0087050d0021c00fc008705290021c00f4008705210021c12bc008704f10021c1dd40087) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6183ba801860dde00618285801860b9200618362801860cbe00618334801860dda006182878018600a20061827c801860216006182818018609ea00618036801860792) (ReplayFast.packedGroup 0 0x1860a1a0061801f801860a520061801e801860a42006182578018609e2))))))
def a7 : List (Nat × Nat) := [(29,0x30416e0a804e024c100028), (33,0xdb84641820b70540270126028), (48,0xdb830416e0ad0540270126028), (115,0x1b6088030417c0b7054024c120040014008003e00c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43834c8010e0ae2004382ba8010e0af2004383378010e0006004383598010e0f06004382be8010e0b02004380208010e0742004382878010e0746004382958010e0f0a004382868010e072e0043828c8010e00da004383008010e073e0043828a8010e099a0043801f8010e0a520043801e8010e0a42004382578010e0cd2004383398010e0976004380538010e00520043803e8010e012a004382e48010e0146004380448010e010a0043825b8010e0f3e0043800b8010e09ae004382898010e0a3a0043836a8010e08aa0043832d8010e092a004381b58010e09d20043834881232008306470020c000c008306b30020c01840083052d0020c14bc008305530020c1934008305110020c1534008307790020c14e40083053d0020c1504008305450020c15240083054f0020c1554008305590020c1574008305610020c1594008305690020c15b4008306990020c15c4008305750020c15e40083066f0020c1e0c0083057d0020c1604008304fd0020c13ec008300dd0020c00ec0083050d0020c00fc008305290020c00f4008305210020c12bc008306690020c197c008306750020c1494008305af0020c1adc008305ad0020c1d240083059b0020c1654008306730020c19c4008306550020c19440083064b0020c1924008307a70020c0e240083038b0020c0d540083007b0020c14240083007d0020c1724008300c70020c029c008300410021c1304008705130021c1bc40087037d0021c04c4008706070021c1e54008701350021c1ed4008705190021c01b4008706e90021c0234008700a30021c010c009b00530026c013c009b05850026c14c4009b058d0026c162c009b05330026c160c009b05970026c15ec009b058f0026c15dc009b05730026c1a6c009b056f0026c15ac009b05670026c158c009b055f0026c156c009b05570026c1544009b054b0026c151c009b05430026c14fc009b053b0026c14dc009b05350026c0074009b07ab0026c0134019b04d90066c1e14019b01fd0066c0014019b052b0066c147c019b051b0066c119c019b03d30066c1274019b0485033c4031e007e00c782948031e007a00c782908031e095e00c783348031e0cbe00c782878031e0f4200c781a08031e06e603ce803dc0d3400f7037f01e7401060a1a004183058010600760041801e801060a420041801f801060a5200418334801060976004183cf8010600fa004182e4801060082007b8098801ea00fb003d003ec148400fb065f003ec142c00fb034b039f401ee007a007b8290801ee007e007b8294801ee0cd2007b83cf801ee0976007b8286801ee0c16007b8001801ee01ba007b832f801ee0ca2007b832a801ee0712007b81c5801ee06aa007b83d3801ee0d66007b801d801ee0082007b83ca801ee0a32007b8036801ee0dd2007b8051801ee021e007b8021801ee00f6007d81c0801f60a46007d8171801f605ea007d8295801f608ea0526803dc146400f704c1003dc191c00f70061003dc14b400f7052f003dc154c00f7064d003dc144400f7054d003dc1de400f70539003dc14f400f70541003dc151400f70549003dc153c00f70555003dc156400f7055d003dc158400f70565003dc15a400f7056d003dc1a6400f70571003dc15d400f70579003dc19bc00f70783003dc15f400f70581003dc00fc00f70529003dc00f400f70521003dc12bc00f70669003dc197c00f70675003dc149400f705af003dc1adc00f705ad003dc1d2400f7059b003dc165400f70673003dc19c400f7064b003dc192400f703cf003dc0d2c00f7050b003dc014c00f7004f003dc161400f70531003dc163400f7058b003dc160c00f70597003dc15ec00f7058f003dc15dc00f70573003dc1a6c00f7056f003dc15ac00f70567003dc158c00f7055f003dc156c00f70557003dc154400f7054b003dc151c00f70543003dc14fc00f7053b003dc14cc00f70537003dc14d400f7001d003dc033400f707ab003dc18ac02050061827e8018609f6006180a28018602920061828d801860e1a051c8021c14340087065f0021c000c008700dd0021c1e9c008706510021c1954008703890021c0e2c008703550021c1e54008705190021c01b4008704c10021c154c0087064d0021c14440087054d0021c1de4008705390021c14f4008705410021c1514008705490021c153c008705550021c15640087055d0021c1584008705650021c15a40087056d0021c1a64008705710021c15d4008705790021c19bc008706b30021c1e0c0087057d0021c16040087003b0021c00fc008705290021c00f4008705210021c12bc008706750021c1494008705af0021c1adc008705ad0021c1d240087059b0021c19cc0087064b0021c1be4008704d90021c1e140087052b0021c026c008704750021c12e40087002b0021c149c0087051f0021c0bd4008704670021c148c0087049d0021c0e04008704030021c1214008706bb0021c1c7c07f500418328801060caa0041832f8010600060041806e801060716004183d3801060a1a0041801e801060a420041801f801060a5200418334801060d62004180738010606e200418046801060f2200418036802220007050d0001c00fc000705290001c00f4000705210001c12bc000706690001c1e340007065f0001c1444000705b10001c13c4000705030001c1b14000707750001c1e64000704f50001c13e4000703c90001c1bb4000706ef0001c132c000703250001c1804000705d50001c130c0007050f0001c142c000705090001c01b40007010b0001c0144000705c90001c17d4000700430001c018c0007005f0001c000c008300050020c0004008304d50020c146c008300610020c144c0083079f0020c1ba4008306f90020c028c008300ff0020c095c008304d90020c026c008300f90020c1e8c0083001d0020c00ac00830041003dc131400f70515003dc1ad400f7051f003dc0e0400f700c7003dc0ffc00f70523003dc031400f706af003dc18e400f7063f003dc106400f70253003dc08f40a39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f0029c197400a706930029c149c00a702db0029c0b7c00a705230029c0e1c0789004f83268013e0c8e004f82e98013e0cfe03508026c00f4009b05210026c010c009b05090026c0d34009b00410026c0e8c009b052b0026c0e5c009b003b0026c00fc009b05290026c12bc009b06690026c197c009b03830026c0f14009b02df0026c0b8c009b05270026c148c009b06930026c1034009b04510026c11a4009b044500ee4010e0cea004382928010e0b5e0043835b8010e0b5a004383a48010e0b36004382a98010e0c9a004382888010e0a9a004383bc8010e0a720043829e8010e0a82004382a28010e0a92004382a78010e0aaa004382ac8010e0aba004382b08010e0aca004382b48010e0ada) (ReplayFast.packedGroup 2 0x383298000e0c9e0003801f8000e0a52000383348000e007a000382908000e0006003b825f800ee068e003b820e80cc20007003f0001c14a40007003d0001c1484000704af0001c19a40007065f0001c19540007064f0001c00ec000700030020c1acc008304fd0020c0104008703a30021c14ac008700430026c1424009b034d0026c013400a7))))
def a8 : List (Nat × Nat) := [(1,0xc105b82a0126028), (39,0xc505602a014a093), (48,0x1c5054024c050005), (61,0x8003841820be05e02e015e091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b82b6800ee0d32003b82b8800ee0aea003b82bc800ee0cde003b8001800ee09e6003b8359800ee0f06003b82be800ee0b02003b828b800ee0f4a003b83cd800ee0c06003b8090800ee050e003b8149800ee05a206ca8003c14a4000f051d0003c12dc000f05530003c1934000f05110003c1534000f07790003c14e4000f053d0003c1504000f05450003c1524000f054f0003c1554000f05590003c1574000f05610003c1594000f05690003c15b4000f06990003c15c4000f05750003c15e4000f066f0003c000c000f04f30003c1acc000f07830003c15f4000f05810003c13f4000f05170003c1954000f064f0003c192c000f06470003c144c000f004f0003c0c1c000f060d0003c08fc000f003b0003c1974000f06630003c149c000f06430003c00f4000f00070020c13bc008304a90020c0eb4008302930020c14ac008307a50020c0b44008307710020c04840083079b0020c0a1c0d95003d8294800f60cc6003d8293800f60c86003d8001800f609e6003d8265800f6077a003d81c3800f606fe003d827c800f60a46003d828a800f60d3e003d8173800f609fe003d8149800f6032a003d8122800f6055a02508003c198c000f05270003c000c000f04f30003c1acc000f051d0003c1a84000f051b0003c102c000f05290003c144c000f023f0003c13f4000f04fb0003c051c000f04db0003c0104000f05230003c001c007b02d3001ec0bac007b052b001ec13e4007b069f001ec1404007b045f001ec109c007b046b001ec0f6c0871000782918001e0a52000783318001e0a4e000783218001e0a36000782058001e0a26000783068001e0006000782798001e0cea000783398001e0caa000783298001e05260007814d8001e0542000781518001e054a000781538001e055e000781688001e000e003d806a800f6098e003d801e8010e09f2004381e38010e0d3e0043827f8010e0a0200438021801360a2a004d8065801360a32004d81c880136073a004d827480136091e004d8344801360d16046c8021c1334008700030021c145c008703a70021c0e64008700430026c14ac009b05190026c05fc009b025f0026c0a1c0d95000782918001e0cc6000782938001e0a36000782058001e0976000782898001e0c1a000780018001e0a2e000782fa8001e097a000782798001e0d66000780308001e0a22000780268001e075e000780968001e02660007806f8001e0a2a000783ce8001e00a2000780298001e098e000780698001e0bb2000782f58001e01ea0007807b8001e00c6000781308001e098a0007825a8001e0b72000780628001e019200068029c145400a705170029c1e4400a705d50029c03d400a700f70029c097c00a704c50029c14ac00a7046101bd401360a46004d8293801360c86004d8289801360c1a004d80018013609e6004d8288801360a4a004d827c80136078e004d834f8013609fe004d828080136009a005380678014e0a2a005380768014e074e005380218014e045a00538368814aa009b04cd0026c149c009b05130026c000c009b05170026c17d4009b04db0026c034c009b05d90026c013400a700f50029c07ac00a700510029c135400a7050f0029c10a40871004d8266801360006004d828b8013609ca004d812f801360a56004d81ce80136084e004d822f801360942004d828c8013609d201068021c1334008705530021c1934008705110021c1534008707790021c14e40087053d0021c1504008705450021c15240087054f0021c1554008705590021c1574008705610021c1594008705690021c15b4008706990021c15c4008705750021c15e40087066f0021c000c008704f30021c1acc008707830021c15f4008705810021c19d4008705250021c16bc008706b70021c16b4008707490021c166c008703a50021c0e9c008703990021c143c0087052b0021c1464008707850021c0a1c056500418294801060cc600418293801060c860041828e801060a260041811f801060c1a004182a9801060c9a00418288801060a9a004183bc801060a720041829e801060a82004182a2801060a92004182a7801060aaa004182ac801060aba004182b0801060aca004182b4801060ada0041834c801060ae2004182ba801060af20041833780106000600418279801060d66004183c1801060afa004182c0801060a2e0041833a801060a4a004182d7801060d6e004182d6801060e92004182cd8010605ce0041814980106054200418153801060552004181568010605a2004180208010e01d2004380708010e09f2004381e38010e0a2a0043834f8010e074a004381d38010e07320043827f8010e0a1e004382958010e0a32004381208010e0f0a06aa8020c144c0083051d0020c000c008304f30020c03540083003d0020c13e40083069f0020c13fc008305010020c0654008306c90020c05e402e1003d8263800f60006003d828b800f60bea003d81d7800f60f22003d8089800f60196003d809c800f60a2a003d805781e7200770003001dc13cc007706b3001dc1a840077051b001dc102c00770529001dc144c0077023f001dc1834007704fd001dc13ec007703d3001dc12dc007704db001dc19d40077066f001dc17c400770659001dc11c4007704b1001dc103c00770439001dc00ec007b03c5001ec0f3c007b003f001ec148c007b00e9001ec0bbc007b0293001ec0a84007b02a7001e400fe09ce003f833a800fe0c9a003f822281c5a007b04cd001ec144c007b0003001ec145c007b05f5001ec0354007b0139001ec02bc007b050f001ec0e6c007b03a5001ec1464007b00cb028a400ee0a52003b811f800ee0c1a003b8001800ee0a2e003b82fa800ee09e6003b8265800ee070e003b81bf800ee0632003b8291800ee0a2a003b801d800f60d3e003d827c800f60766003d808b800f605de003d83d0800f60526003d8057800f6054e0138801dc14a40077023f001dc1834007704ff001dc140400770195001dc109c0077052b001dc0b54007706ff001dc0ab40525) (ReplayFast.packedGroup 4 0x8700030021c145c008705f50021c154c0087064d0021c14440087054d0021c1de4008705390021c14f4008705410021c1514008705490021c153c008705550021c15640087055d0021c1584008705650021c15a40087056d0021c1a64008705710021c15d4008705790021c19bc008704f30021c1acc008707830021c15f4008705810021c19d4008705250021c16bc008706b70021c16b4008707490021c166c008705d70021c1824008706030021c1a8c008703c70021c1464008704ff0021c13340087039d0021c0e640087039b0021c14ac008705150021c143c0087025f0021c0934008700510021c1e14008700f50021c0b040561004183378010609ce0041833a80106000600418279801060d660041827e8010609f60041828e801060d420041828d8010607a600418294801060c860041823880106096e0041828b801060caa00418329801060c9e0041827780106095200418259801060a56004182918010604be0041811d80106034e0041801d80106099a004181d68010607720041832e8010609f2004181b0801060d3e0041827f801060a020041812080106007a0041814c8010609d2004181438010607220518801ec0aa4007b02d1001ec05c4007b01770158400ee0a56003b8294800ee0aa6003b8326800ee0a22003b82a6800ee0ef2003b829c800ee0a7a003b82a0800ee0a8a003b82a4800ee0a9e003b82aa800ee0ab2003b82ae800ee0ac2003b82b2800ee0ad2))
def a9 : List (Nat × Nat) := [(3,0xfc07083301820bc05602a01400930468170050019), (29,0xfe07e030417c0a8050024c10007603a01b00b8028), (30,0x5f41fc0cf06602000fe07603701b00b8050027813407c00c), (31,0x10007c83c41b00d006482e0160093), (32,0x4041f80e106603041780ad054028012608d03c8170050011), (33,0x10006082f01600a8050024c10007d03c80f4050019), (41,0x4d81e20be05e02d81600aa054024c0f203e01c00b8050016)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d0029c05c400a7072b0029c05dc00a70067010a400b60006002d8279800b60d66002d8386800b60082002d8294800b60a3a002d8003800b60a42002d80d1800b60996002d825f800b60ca6002d8327800b60c96002d8323800b60976002d8029800b60666002d83b2800b6096e002d805e800b6060e002d8398800b606fa002d81b2800b609f2002d828a800b60d3e002d827f800b6005a007d8024801f6042e007d8105801f6038e007d8397801f60cc605268029c12ec00a704cb0029c148400a705530029c193400a705110029c153400a707790029c14e400a7053d0029c150400a705450029c152400a7054f0029c155400a705590029c157400a705610029c159400a705690029c15b400a706990029c15c400a705750029c15e400a7066f0029c000c00a704f30029c1acc00a707830029c15f400a705810029c145c00a706750029c149400a705af0029c1adc00a705ad0029c1d2400a7059b0029c130c00a703430029c0cec00a703c10029c142c00a7050f0029c13e400a707bb0029c014400a701ef0029c1a7c00a702170029c087400a704ff0029c00ac00a700490029c024c00a700190029c049c00a705130029c0df40a290041828e80106000e004182908010603460041826580106097e004180018010609e6004182a9801060c9a00418288801060a9a004183bc801060a720041829e801060a82004182a2801060a92004182a7801060aaa004182ac801060aba004182b0801060aca004182b4801060ada0041834c801060ae2004182ba801060af20041833a801060a4a004182d7801060d6e004182d6801060e92004182cd801060ce6004183378010609d6004180f08010605da004183d880106084a004182618010606860041819d80106068a004181e0801060eaa00418285801060a1e004182848010609f20041825b801060f760041834f80106042e0041827f80106005600488003c12fc000f00030003c13cc000f06b30003c13f4000f04fb0003c145c000f06750003c19bc000f06550003c194c000f064f0003c0d1c000f03310003c0ccc000f04d70003c106c000f041d0003c12dc000f051d0003c14a4000f06a10003c146c000f07650003c0f4c000f00070020c0c04008305090020c010400a704cb0029c0df400a703850029c0d9400a7035f0029c145400a705230029c08ec00a701a70029c014c00fb0527003ec190c00fb02e7003ec11c400fb004d003ec197400fb04f9003ec0eac00fb069f003ec1e4400fb04ff003ec180c00fb0245003ec0a4c00fb02ad01284014e0a46005382948014e09b6005380018014e09e60053832a8014e0c9e005383318014e0962005382078014e0cba005382f88014e00a6007d8177801f605aa007d827c801f60a56007d834f801f60a02007d81ff801f6084e04388029c148c00a705090029c14a400a704db0029c145c00a704f30029c013400a704f90029c1a7c00a704ff0029c140400a702450029c00b400a703ff0029c094400a704390029c095400a704290029c012400a700ad0287401360bea004d8304801360176004d808b801360272004d815380a4a008300030020c145c008305f50020c13cc008306b30020c1474008306a10020c146c008305290020c0104009b05270026c198c009b04b10026c103c009b03c50026c0f3c009b06090026c02ec009b04cd0026c010c009b05230026c08ec009b01a70026c0bbc009b00eb0026c04e4009b02590026c0a9c009b024f0026c0a4c009b04dd0026c17c408f9004382078010e0812003e8020c001c008300030020c13cc008306b30020c13f4008304fb0020c1474008306a10020c146c008303d30020c14a4008304db0020c0104008700430026c0b4c009b02eb0026c0b9c009b052b0026c13e4009b05230026c1a7c009b04090026c1404009b04270026c117c009b077f0026c0f6c0871004382948010e0c86004382738010e0992004380018010e09e6004383598010e09fa0043827d8010e028e004383508010e0a36004381e98010e0b3a0043828b8010e0bea0043826d8010e0cea004383268010e0086004d826f801360476004d8291801360812004d82348013608da004d826e80136087e004d81ed8013609c2004d8384801360cf2004d821c8013606de004d822b8013608b6004d826c801360cae004d8295801360a2a004d81e28013604be004d808b8013604de004d816780ac2008705290021c010c009b06430026c000c009b05170026c17d4009b04f30026c1acc009b04fd0026c13ec009b03d30026c0a4c009b029f0026c0a8c009b02a70026c0abc009b02d10026c013400a7007d0029c0f1c00a707970029c02ec00a7050f0029c014400a701190029c04e400a700e30029c03ac00a705150029c148c00a704610029c102400a700530053c0d8c08d9007d8001801f60a2e007d82fa801f609e6007d8359801f600c2007d83c1801f60a22007d8292801f60b62007d8266801f6073a007d81d4801f6074e007d828c801f60a1e007d828a801f60baa007d8028801f6015a007d8014801f601ea007d807b801f60d82007d83a3801f60136007d8131801f60182007d8316801f60d6a007d80d781862009b05290026c190c009b04e70026c000c009b05170026c17d4009b05530026c1934009b05110026c1534009b07790026c14e4009b053d0026c1504009b05450026c1524009b054f0026c1554009b05590026c1574009b05610026c1594009b05690026c15b4009b06990026c15c4009b05750026c15e4009b066f0026c13cc009b06b30026c1e0c009b057d0026c1604009b04fd0026c19d4009b05250026c16bc009b06b70026c16b4009b07490026c166c009b05a90026c19cc009b06710026c14ac009b025f0026c00ec009b026d0026c09bc009b04cd0026c06f4009b04dd0026c1614009b058b0026c1644009b05970026c1664009b058f0026c167c009b02850026c168c009b05a50026c1b2c009b02b70026c16ac009b01fb0026c1384009b07190026c1dfc0a3d) (ReplayFast.packedGroup 3 0x4d7003ec05bc00fb01d1003ec1d5400fb0289003ec0cc400fb0307003ec163c00fb0509003ec130c00fb03bb003ec0d0c00fb033b003ec0df400fb0365003ec165c00fb065d003ec142c00fb050f003ec145400fb058b003ec1a4c00fb01ef003ec00a400fb0585003ec149c00fb0049003ec06e400fb02170367400b60006002d8279800b60d66002d8386800b60a3a002d8265800b6000e002d8290800b6097e002d8329800b60c9e002d8016801f60a12007d8192801f60706007d81bf801f60666007d83b2801f60a26007d828a801f6096e007d818c801f6047a007d8029801f60d3e007d827c801f6017e07308029c147400a705210029c068c00a704ff0029c140400a707150029c096c00a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x559003ec157400fb0561003ec159400fb0569003ec15b400fb0699003ec15c400fb0575003ec15e400fb066f003ec000c00fb04f3003ec1acc00fb0783003ec15f400fb0581003ec13ec00fb0675003ec149400fb05af003ec1adc00fb05ad003ec1d2400fb059b003ec19cc00fb0671003ec195400fb0653003ec193c00fb064b003ec191c00fb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x521003ec068c00fb04cb003ec12fc00fb0553003ec193400fb0511003ec153400fb0779003ec14e400fb053d003ec150400fb0545003ec152400fb054f003ec155400fb) (ReplayFast.packedGroup 0 0xfb0041003ec14a400fb051d003ec001c00fb))))))
def a10 : List (Nat × Nat) := [(3,0x3841820bc0540274126028), (22,0x3241820bc05882a013a09304001c40b8028), (32,0x1980c105e02c415009d04981f40e2028), (33,0x8003e41e20e106482e0160093), (38,0x7e02000fa074036017008203701800bc032011), (41,0xe783801980a8050024c11c08003881b00b803001780a003200c), (62,0x1980c105e02c415009d04981c40ba028)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1981558006600be00198049800660bce001982f780066099a0019808f80066025600198093800660a32001983c8800660a560019828a800660726001981ab8006606b20019827480066090e00198289800660b4e0019829480066047202948007c191c001f00030007c13cc001f06b30007c0184001f052d0007c14bc001f064d0007c1444001f054d0007c154c001f066f0007c1e0c001f057d0007c19d4001f05250007c16bc001f06b70007c16b4001f07490007c166c001f00410007c160c001f057b0007c15dc001f05730007c1a6c001f056f0007c15ac001f05670007c158c001f055f0007c156c001f05570007c1544001f054b0007c151c001f05430007c14fc001f053b0007c0cec001f050f0007c0d14001f05090007c0074001f002b0007c146c001f070d0007c1474001f00070007c1484001f017d0007c1de4001f05390007c14f4001f05410007c1514001f05490007c153c001f05550007c1564001f055d0007c1584001f05650007c15a4001f056d0007c1a64001f05710007c15d4001f05790007c1604001f01ef0007c0d0c001f050b0007c145c001f00510007c130c001f064b0007c1924001f01d10007c003c00330535000cc14dc00330533000cc14c400330001000cc0064004702130011c086400b9001981a1800660a16001981a2800660a1200198324800660c8e001980018006609e6001983598006600c200198296800660a5e00198326800660a22001982a6800660aa600198337800660f06001982be800660cea00198292800660b5e0019835b800660b5a001983a4800660b3600198020800660b06001982bd800660aee001982b9800660d36001982b7800660ad6001982b3800660ac6001982af800660ab6001982ab800660aa2001982a5800660a8e001982a1800660a7e0019829d800660c96001980038006609860019819d800660a2e001982878006600a2001983bc800660a720019829e800660a82001982a2800660a92001982a7800660aaa001982ac800660aba001982b0800660aca001982b4800660ada0019834c800660ae2001982ba800660af2001982c0800660a42001980f78006602fa00198015800660a360019838680066003a00198007800660a6a0019829b800660a66001982988006600020019828e8006603a20019827e8006609f6001981e98006600520019825f800660ce6001983388006609aa001980e3800660a4e001983318006600460019802580066096e0019800c801160eaa0045828980116084a0045827580116095600458349801160dfa0045823e8011609ca00458340801160cf20045823d80116089a00458242812620047009f0011c085c004700930011c1eec004704cd0011c04c4004704ef01e54003e0a42000f828e8003e03a2000f82878003e0aa6000f83268003e0a22000f82a68003e0ef2000f829c8003e0a7a000f82a08003e0a8a000f82a48003e0a9e000f82aa8003e0ab2000f82ae8003e0ac2000f82b28003e0ad2000f82b68003e0d32000f82b88003e0aea000f82bc8003e0cea000f82928003e0b5e000f835b8003e0b5a000f83a48003e0b36000f83398003e00f2000f80078008e02c60023804c8008e02e6002380e78008e043a002380b88008e039a002381098008e0f760023826f8008e09d2002381478008e0396002382778008e0a52002382938008e0d260498800ec192c003b0649000ec008c003b001d0022c14c4008b05350022c14dc0a65004182ca801060ce600418338801060b12004182c6801060b2e004182c2801060c2e058e8015c000c005704f30015c1acc005700070015c1484005703450015c14240057017d0015c19d4005705250015c16bc005706b70015c16b4005707490015c166c005705530015c1934005705110015c1534005707790015c14e40057053d0015c1504005705450015c15240057054f0015c1554005705590015c1574005705610015c1594005705690015c15b4005706990015c15c4005705750015c15e40057066f0015c1e0c0057057d0015c16040057033b0015c143c005701ef0015c0d0c0057050b0015c145c005700510015c130c005704bf0015c0714005700050015c0174005700690015c0864005702130015c1b34005704d70015c1d54005704b70015c01140057004b0015c04d40057002b0020c13e4008304ff034f400a6000e00298290800a6000600298279800a60d660029828b800a6099600298014801060a3600418350801060a3a00418016801060986004181a1801060676004181a280106078200418285801060a1e004182848010609f2004180e280106000a004180288010602fa0041834f8010600ba0041827f8010600d2004180158011a005b00070016c12fc005b06530016c193c005b07b10016c107c066100298265800a6000e00298290800a6097e002982a9800a60c9a00298288800a60a9a002983bc800a60a720029829e800a60a82002982a2800a60a92002982a7800a60aaa002982ac800a60aba002982b0800a60aca002982b4800a60ada0029834c800a60ae2002982ba800a60af200298337800a6000600298279800a60d66002983c1800a60afa002982c0800a60a2e0029833a800a60a4a002982d7800a60d6e002982d6800a60e92002982cd800a60ca600298327800a60c9600298323800a60e1a0029828e800a6005a00298291800a6070e002981c0800a6070a00298284800a60a2a00298289800a6034a0029800c800a6060e00298199800a60986002981a1800a6067600298285800a60a1e00298028800a603de0029801480106024e0041802480106013e00928016c000c005b04f30016c1acc005b04fd0016c13ec005b03d30016c1c34005b00070016c1484005b06750016c1954005b064f0016c1934005b06470016c0104005b05290016c01f4005b002d0053c13bc014f02e10053c0bcc014f052b0053c149c014f06630053c1a4c014f065d0053c1bf4014f05d30053c0d44014f04730053c0d9c014f06790053c12140931) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf83c18003e0afa000f833a8003e0a4a000f82d78003e0d6e000f82d68003e0e92000f82cd8003e0082000f82c18003e0af6000f82bb8003e0ae6000f834d8003e0ade000f82b58003e0ace000f82b18003e0abe000f82ad8003e0aae000f82a88003e0a96000f82a38003e0a86000f829f8003e0a76000f83bc8003e0a72000f829e8003e0a82000f82a28003e0a92000f82a78003e0aaa000f82ac8003e0aba000f82b08003e0aca000f82b48003e0ada000f834c8003e0ae2000f82ba8003e0af2000f82c08003e0b0e000f83238003e00c2000f82968003e0a5e000f827e8003e09f6000f828b8003e0b52000f83398003e0ce2000f82618003e0686000f819d8003e068a000f82858003e0a1e000f82848003e0bea000f80288003e03de000f80be8003e0056000f828d8003e0e1a000f81e98003e0a3a000f80a38003e0b3a000f800e8003e001e001982c7800660b2e001982c9800660b16001982cc800660b0a001982cf800660372001982d1800660b4a001982d5800660032004580f0801160a5200458011801160126004580508011602020045810e8011600be00458164801160bb60045807a8011609ca004581318011604d200458293801160b4200458331801160882004583498120a004706550011c194c004704cd0011c047c0047012b0011c14640047052b0011c121c072500198285800660a1e00198028800660bea00198290800660caa001983298006604260019810c80066043a) (ReplayFast.packedGroup 1 0xf80038003e0a42000f83268003e0a22000f82a68003e0aa6000f83378003e0006000f82798003e0d66))))
def a11 : List (Nat × Nat) := [(7,0x3041780a80508274126028), (14,0xaac52b049807c02200f), (17,0x7e82f015009301f80dc05001f), (20,0x3041780b10540274126028), (22,0x6683041780a80500274126028), (32,0x1bc0d8e093)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d82d6801f60e92007d82cd801f60ca6007d8328801f609b2007d83e0801f60d7e007d81d4814aa008b00190022c011400fb0003003ec13cc00fb06b3003ec003c00fb002d003ec147400fb06a1003ec146c00fb04bf003ec194c00fb064f003ec0ccc00fb04b7003ec0cc400fb04d7003ec001c00fb07b1003ec00a400fb0521003ec194400fb064b003ec192400fb007d0053c0c04014f05090053c029c015b00ad005dc14ac017704a3005dc0ea4017703cf005dc1c94017706bf005dc195c0177042b005dc00ac01770315005dc084c01770217005dc0124017700eb005dc148c01770451005dc118401770099005dc0f8408dd00ad8284802b60a4200ad8339802b60ce200ad8329802b60ca200ad8276802b605ca00ad8379802b6042e00ad8024802b601c600ad828a802b6074a00ad83ad802b60d7e00ad8188810ca014f04bf0053c194c014f064f0053c003c014f03330053c0064014f007d0053c0c04014f05090053c0114014f04b70053c0cc4014f04d70053c001c014f07b10053c00a4014f05210053c000c014f04f30053c13e4014f069f0053c1404014f00ad0053c02bc014f052b0053c029c01770515005dc0c440eb500af8251802be075203c68056c000c015b04f30056c13e4015b069f0056c1404015b04c90056c1acc015b04fd0056c13ec015b000f0056c00b4015b051d0056c1a84015b051b0056c0f4c015b04bf0056c001c015b07b10056c00a4015b06750056c1934015b05230056c12b4015b04510056c1004015b03c50056c11b4015b04690056c195c015b070901b74029e01ca00a781708029e009200a7810b81bca01330523004cc12b4013304510236401f6008a007d8001801f60a2e007d8014801f6001e007d8016801f60a3a007d83af801f60bea007d825e801f6097e007d8329801f60c9e007d8199801f6096e007d8198801f609ae007d8003801f60a42007d82a9801f60c9a007d8288801f60a9a007d83bc801f60a72007d829e801f60a82007d82a2801f60a92007d82a7801f60aaa007d82ac801f60aba007d82b0801f60aca007d82b4801f60ada007d834c801f60ae2007d82ba801f60af2007d8337801f609e6007d8359801f60f06007d82be801f60b02007d827e801f60cea007d8292801f60b5e007d835b801f60b5a007d83a4801f60b36007d8339801f60ce2007d8325801f60c8e007d8289801f6009e007d8183801f60056007d825d801f60426007d810c801f6043e007d803e8026609f20099834f802660a02009983ae80266061e0099818e802660e6600998392802660eb60099825a802660a56009982668026607360099828a8026600ba0099802d802660a320099802a802660bb6009982f380266019600998083802660b0a00998146802660b16009982cb8163a00fb04bf003ec194c00fb064f003ec003c00fb0331003ec135c00fb0045003ec001c00fb0521003ec000c00fb04f3003ec1acc00fb04fd003ec013c00fb002b003ec084c00fb0221003ec0ccc00fb04b7003ec191c00fb064b003ec00b400fb0307003ec144c00fb0517003ec00a400fb051d003ec1d7c00fb05f5003ec1ec400fb0673003ec19c400fb0651003ec181400fb0079003ec01f401330725004cc1afc0133030d004cc10cc01330515004cc128c013300df004cc045c013303cf004cc04e401330663004cc0bdc0a4d007d8302801f6099a007d81d4801f6074a007d8295801f60a2a007d8172801f601be0138803cc181400f3030f003cc1ccc00f30725003cc1d6c00f3052b003cc133400f30515003cc0b9400f300df009c40116000600458279801160d660045800780116005a0045828e801160d420045828d80116097e00458329801160c9e0045819980116066200458003801160f6200458014801160a420045827e801160caa004582698011602fa004580cc801160346004582848011609fe0045828f801160a460045818080116061e0045834f80116095a0045802780116063a004583928011609f2004581ef80116075e00458234801160922065c800cc000c00330517000cc00a40033000f000cc00b40033051d000cc1d7c003305f5000cc12f4003304bf000cc194c0033064f000cc0ccc003304b7000cc0cc4003304d7000cc001c003307b1000cc148400330553000cc193400330511000cc153400330779000cc14e40033053d000cc150400330545000cc15240033054f000cc155400330559000cc157400330561000cc159400330569000cc15b400330699000cc15c400330575000cc15e40033066f000cc13cc003306b3000cc1e0c0033057d000cc1604003304fd000cc13ec00330675000cc1494003305af000cc1adc003305ad000cc1d240033059b000cc143c003300b1000cc0144003301ef000cc008c00330093000cc0284003300d9000cc0874003300190022c1424008b03010022c144c008b004f0022c00ac008b02130022c017c008b02110022c0664008b016b0022c179c008b05eb0022c13fc008b00d10022c1a7c008b0135027c400ae0052002b8007800ae005a002b828e800ae0ebe002b825f800ae000e002b83d8800ae0a42002b80e3800ae0e5e002b83318149a00330007000cc148400330029000cc003c0033002d000cc14740033075f000cc143c003300b1000cc19d400330525000cc16bc003306b7000cc16b400330749000cc166c00330553000cc193400330511000cc153400330779000cc14e40033053d000cc150400330545000cc15240033054f000cc155400330559000cc157400330561000cc159400330569000cc15b400330699000cc15c400330575000cc15e40033066f000cc000c003304f3000cc1acc00330783000cc15f400330581000cc07bc00330517000cc0144003304bf000cc1ec400330023000cc024c0033021d000cc027c00330653000cc193c00330333000cc12dc00330331000cc135c003304bb000cc05f4003302c9000cc012400330213000cc1eec003301c7000cc04d400330527000cc198c0789) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x198328800660032004582608011600fa004580228014e017e0053805e8014e09f2005380578014e0a120053834f8014e0a56005381808014e09fe005382808014e0a26005383ae8014e061e0053818e8014e066e005383ad8014e07be005381fa8014e0a2a005380538014e047a005381708014e01c200528053c148c014f04ad0235401f60aa6007d8326801f60a22007d82a6801f60ef2007d829c801f60a7a007d82a0801f60a8a007d82a4801f60a9e007d82aa801f60ab2007d82ae801f60ac2007d82b2801f60ad2007d82b6801f60d32007d82b8801f60aea007d82bc801f60cde007d8001801f609e6007d8359801f60f06007d82be801f60b02007d833a801f60a4a007d82d7801f60d6e) (ReplayFast.packedGroup 2 0x67064b0019c192400670033001cc00e4008b05350022c14c4008b0537029940066000600198279800660d660019800780066005a0019828e800660d420019828d800660052001983af80066097e00198329800660c9e0019819980066096e001981988006609ae00198003800660f62001982908006609fa))))
def a12 : List (Nat × Nat) := [(12,0x3041780a804e824c05000e), (21,0x6082f01500a404e824c0b2028), (25,0xaac52b049813c05e00f), (60,0x2800cf06082a014009f04982440c204101c00b4050020), (62,0x6082a014009f04981840be028), (76,0x1fa0ee06803041600ad054024c0e0028), (83,0x1fa0ee07403401820b0054024c0e0028)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1982ad800660aae001982a8800660a96001982a3800660a860019829f800660a76001983238006600c200198296800660a5e00198325800660c9200198016800660a2a001981bf800660032002f828f800be0062002f801b800be0a6a002f8298800be0a6e05328016c192c005b06490016c00d4005b002f0016c14c4005b05350016c14dc0a650019800f800660a12001980018006609e600198359800660eba0019825c800660c9a00198288800660a9a001982a9800660cde001983c1800660afa0019833a800660a4a001982d7800660d6e001982d6800660e92001982cd800660082001982c1800660af6001982bb800660ae60019834d800660ade001982b5800660ace001982b1800660abe001982ad800660aae001982a8800660a96001982a3800660a860019829f800660a76001983238006600c200198296800660a5e0019827e8006609f600198338800660c960019832480066063e0019800c800b60a3a002d8386800b607aa002d81f1800b60606002d8015800b60a6a002d829b800b60a66002d8298800b6006e002d801a800b60b7e002d828a800b60e0e002d81fe800b60cda002d833b800b60d0e002d81bb800b606f2002d81cc81c0a005704b90015c19d4005706710015c19340057064b0015c19240057002f0015c00c4005705150015c1c1c005703fd0015c133c0057066d0015c19dc005706870015c0ddc005703790015c0e640e050029825c800a600060029828b800a609e60029833a800a60ce200298326800a60c920029801b800a6006a0029802b800a60b7e0029827f800a60a2a0029834f800a60e0e0029827c800a607fa0029808c800a60cda0029837c800a60d0e0029828c800a607320376800cc007c00330509000cc12e40033031d000cc12d40033031f000cc12dc0033050d000cc193400330511000cc153400330553000cc19bc00330003000cc13cc003306b3000cc1e0c0033057d000cc19d400330525000cc16bc003306b7000cc16b400330749000cc166c00330041000cc160c0033057b000cc15dc00330573000cc1a6c0033056f000cc15ac00330567000cc158c0033055f000cc156c00330557000cc15440033054b000cc151c00330543000cc14fc0033053b000cc191c00330061000cc14b40033052f000cc13f400330517000cc192c00330649000cc1a840033075f000cc146c003304bd000cc1724003305f5000cc0144003300a5000cc0f7400330063000cc023c003300fd000cc003c00330087000cc020400330091000cc01ac003305d7000cc14d4003300f7000cc14dc003305bd000cc14cc0a61000f826b8003e03c6000f80f48003e0a42000f82948003e095e04368003c1934000f05110003c1534000f05530003c19bc000f00030003c13cc000f06b30003c1e0c000f057d0003c19d4000f05250003c16bc000f06b70003c16b4000f07490003c166c000f00410003c160c000f057b0003c15dc000f05730003c1a6c000f056f0003c15ac000f05670003c158c000f055f0003c156c000f05570003c1544000f054b0003c151c000f05430003c14fc000f053b0003c191c000f00610003c14b4000f052f0003c1de4000f05390003c14f4000f05410003c1514000f05490003c153c000f05550003c1564000f055d0003c1584000f05650003c15a4000f056d0003c1a64000f05710003c15d4000f05790003c1604000f04fd0003c194c000f064f0003c192c000f06490003c12fc000f00070007c1484001f00290007c003c003307b1000cc0cc400330333000cc00b4003304d7000cc12dc003300190015c12e40057001f0015c1424005703010015c144c0057004f0015c01140057002b001cc014c0073050f001cc07bc007300390053c147c014f00310053c00dc014f05350053c14c4014f053702994014e0ca6005383288014e09820336800fc12e4003f064d000fc1444003f054d000fc154c003f066f000fc000c003f04f3000fc1acc003f0783000fc15f4003f0675000fc1494003f05af000fc1adc003f05ad000fc1d24003f059b000fc0104003f0583000fc15ec003f0577000fc15cc003f069b000fc15bc003f056b000fc159c003f0563000fc157c003f055b000fc155c003f0551000fc152c003f0547000fc150c003f053f000fc14ec003f0647000fc0184003f052d000fc14bc003f064b000fc1924003f001d000fc143c003f075b000fc1454003f001f0029c009400a705350029c14c400a70537029940116000e004580078011600320045825c80116008a0053826c8014e097e005383298014e0c9e005381998014e096e005381988014e09ae005380168014e0f62005380148014e0006005382798014e0d660053827e8014e0c96005383238014e0992005380278014e060e00538015800e2008b04d90022c19cc008b06710022c10c4008b04330022c0ea40e490039825d800e6097200398001800e609e600398359800e609fa0039827d800e60a3a00398350800e60a36003981e9800e60ebe0039833a800e60c9a003983ae800e6063a003981ef800e607b20039801c801160a46004580538011608ba0045822c819e2007304b9001cc147400730521001cc000c007304f3001cc068c0073023d001cc0114007304ff001cc00e400a7069f0029c138400a704f90029c02fc0ead0045825c801160a3a00458290801160c9a00458288801160a9a004582a9801160cde004580018011609e600458359801160f06004582be801160cea00458292801160b5e0045835b801160b5a004583a4801160b3600458020801160b06004582bd801160aee004582b9801160d36004582b7801160ad6004582b3801160ac6004582af801160ab6004582ab801160aa2004582a5801160a8e004582a1801160a7e0045829d801160c8e00458030801160a5a004582978011602f6004580198011602e20045828a80116044a004583ad801160426004580588143a007304ff001cc0ff40073069f001cc1344007304f9001cc05c4007300bf001cc08940425) (ReplayFast.packedGroup 3 0x53b0017c12e4005f075b0017c1454005f00330017c147c005f075d0017c1c94005f04ff0017c1a7c005f04f90017c0ecc005f031d0017c12d4005f031f0017c02e4005f05170017c17cc005f039b0017c1464005f05d50017c1334005f05bb0017c16f4005f00f70017c03f4005f013f0017c01e4005f05130017c0c0c005f051d0017c1d7c005f04bd0017c172400c50019800f800660a1200198326800660a22001982a6800660aa60019833780066000600198279800660d66001983c1800660afa0019833a800660a4a001982d7800660d6e001982d6800660e92001982cd800660082001982c1800660af6001982bb800660ae60019834d800660ade001982b5800660ace001982b1800660abe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64d0017c1444005f054d0017c154c005f066f0017c1e0c005f057d0017c19d4005f05250017c16bc005f06b70017c16b4005f07490017c166c005f00410017c160c005f057b0017c15dc005f05730017c1a6c005f056f0017c15ac005f05670017c158c005f055f0017c156c005f05570017c1544005f054b0017c151c005f05430017c14fc005f) (ReplayFast.packedGroup 1 0x17c007c005f05090017c000c005f04f30017c1acc005f06470017c0184005f052d0017c14bc005f))))
def a13 : List (Nat × Nat) := [(3,0x1820bc0540274126028), (7,0x1b00d006082a014009302e813405001d), (12,0x6082a014009c04980a003e00f), (15,0x3041500a004980a002200f), (20,0x1c80d006783281900c105802a012605e014008003e01d00a003c018007), (21,0x1c80d006783281900c105802b0150093014007c01e00b), (22,0xaac52b04980bc03e00f), (23,0x1820a8050027c126061014007401e007), (41,0xde050027c12608e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2582ba800960af200258337800960d66002583c1800960afa002582c0800960cea00258292800960b5e0025835b800960b5a002583a4800960b3600258328800960c9e0025825e800960696002581a4800960a42002582848009603de002580cc80096001a002580258009600920025825a80096026a002581948009609aa020c8010c1304004300030010c145c004300950010c026c004301f70010c0144004305210010c0d2c0a15001f82868007e0dd2001f80418007e0b92001f80f18007e0a16001f81a5814820033064d000cc14440033054d000cc154c0033066f000cc000c003304f3000cc1acc00330783000cc15f400330675000cc1494003305af000cc1adc003305ad000cc1d240033059b000cc010400330583000cc15ec00330577000cc15cc0033069b000cc15bc0033056b000cc159c00330563000cc157c0033055b000cc155c00330551000cc152c00330547000cc150c0033053f000cc14ec00330647000cc01840033052d000cc14bc0033064b000cc19240033001f000cc143c003300190010c147c004300310010c00dc004305350010c14c400430537029940066003e001982878006600060019828b800660032002183238008609e6002183598008600c200218296800860a5e00218326800860a22002182a6800860aa600218337800860f06002182be800860cea00218292800860b5e0021835b800860b5a002183a4800860b3600218020800860b06002182bd800860aee002182b9800860d36002182b7800860ad6002182b3800860ac6002182af800860ab6002182ab800860aa2002182a5800860a8e002182a1800860a7e0021829d80086003a00218284800860692002182858008600a200218286800860b92002183bc800860a720021829e800860a82002182a2800860a92002182a7800860aaa002182ac800860aba002182b0800860aca002182b4800860ada0021834c800860ae2002182ba800860af2002182c080086069a002182908008603de0021819280086005a0021828a80086098600218325800860c92002183ae8008600420025828e800960d42002580f1800960a36002580128009e0a62002782998009e0a6e0027829a8009e00d6002782e08009e0062002780438009e09fe002780518009e0d3e0027837b8009e023204f88012c19d4004b064d0012c13cc004b06b30012c13f4004b04fb0012c0f4c004b07070012c12e4004b06730012c192c004b06490012c00dc004b05bd0012c13fc004b069f0012c13e4004b03b70012c0ddc004b03530012c19dc004b03d70012c1c7c07f90021832380086000600218279800860d6600218030800860a5a00218297800860c9a00218288800860a9a002182a9800860cde002183c1800860afa0021833a800860a4a002182d7800860d6e002182d6800860e92002182cd800860082002182c1800860af6002182bb800860ae60021834d800860ade002182b5800860ace002182b1800860abe002182ad800860aae002182a8800860a96002182a3800860a860021829f800860a760021800e800860a12002183ae800860a16002182e48008609720021827e8008609f600218325800860c92002183868008607aa002183ac8008606420021825b800860606002181f180086005600218014800860a6a00218298800860a6e0532800fc0064003f04c3000fc12e4003f050d000fc1934003f0511000fc1534003f0553000fc19bc003f0003000fc13cc003f06b3000fc1e0c003f057d000fc19d4003f0525000fc16bc003f06b7000fc16b4003f0749000fc166c003f0041000fc160c003f057b000fc15dc003f0573000fc1a6c003f056f000fc15ac003f0567000fc158c003f055f000fc156c003f0557000fc1544003f054b000fc151c003f0543000fc14fc003f053b000fc191c003f0061000fc14b4003f052f000fc145c003f0653000fc1944003f064b000fc1924003f04c1000fc0d04003f033f000fc0cf4003f0339000fc1484003f0509000fc142c003f0335000fc05f4003f05c9000fc17d4003f04d9000fc007c004305350010c14dc004305330010c14c4004300250010c0004004300270010c16ec004305150010c13fc0043051f0010c018c0043069f0010c10ac0043013b0010c0864004304f90010c14ac004303c30010c181c004303c10010c0b94004306a90010c083c004300eb0010c078c004301e50010c148c0043051d0010c14a400430463035d4007e0ca6001f83288007e0972001f82608007e0032001f819c8007e066a001f826c8007e0a1a001f819e8007e0a16001f82e48007e0006001f82798007e0d66001f81a08007e0a42001f819f8007e0a12001f80be8007e0986001f82e28007e001a001f80108007e09fe001f828f8007e0d3e001f82158007e09f2001f82958007e0786001f83038007e077e001f81728007e0df6001f80448007e0a52001f810d8007e053a001f81068007e03c6001f80e28007e0a3a001f83868146a003304b9000cc14340033064d000cc14440033054d000cc154c0033066f000cc000c003304f3000cc1acc00330783000cc15f400330675000cc1494003305af000cc1adc003305ad000cc1d240033059b000cc010400330583000cc15ec00330577000cc15cc0033069b000cc15bc0033056b000cc159c00330563000cc157c0033055b000cc155c00330551000cc152c00330547000cc150c0033053f000cc14ec00330647000cc01840033052d000cc14bc00330517000cc194c00330651000cc192c00330649000cc007c00330509000cc0064005f050f0017c1c94005f03370017c1d6c005f04cd0017c0e6c005f05150017c1464005f00330017c1804005f05d50017c13fc005f051f0017c1a7c005f04290017c1d74005f04f90017c1484005f03b30017c17cc005f00b90017c0c7c005f04b70017c00bc006b0531001ac14cc006b0537001ac14d4006b0071001ac171c006b0109001ac043c006b0141001ac020c006b0079001ac078c006b0513001ac0c0c0a39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b0010c000c004305170010c13cc004305010010c1a7c004304f90010c0464004300a90010c17cc004306070010c147c004300190010c1acc004300210012c0284004b00a30012c0094004f050b0013c1724004f00510013c0224004f00630013c017c004f00130013c0024004f051d0013c1c340a350025800c800960a3e002580018009609e600258280800960d3e0025827c800960a1a00258054800960a2e0025808c8009600d60025801080096043a0025804f80096077e002582a9800960c9a00258288800960a9a002583bc800960a720025829e800960a82002582a2800960a92002582a7800960aaa002582ac800960aba002582b0800960aca002582b4800960ada0025834c800960ae2) (ReplayFast.packedGroup 2 0x260a1a00098035800260a2e0009808c80026015200098260800260be6000983038002609e600098359800260a16000982e48002600a20009804d800260142000980518002600c60009802f800260112000980048004e00260025828d800960e1a051c8010c14340043))))
def a14 : List (Nat × Nat) := [(4,0x16c0a804e0260126041014007c01c00b), (12,0x1820a804e024c05000f), (15,0x8e03041500a104e024c09a03c014008003400c), (16,0xce06082a014209c04980a003e00b)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53f000dc14ec0037064b000dc14d400370537000dc14cc00370531000dc147c00370671000dc1de400370539000dc14f400370541000dc151400370549000dc153c00370555000dc15640037055d000dc158400370565000dc15a40037056d000dc1a6400370571000dc15d400370579000dc160400370673000dc163c00370597000dc162c00370585000dc053c00370501000dc1a7c003704f9000dc00640037050d000dc13f4003704fb000dc006c005f05210017c0664005f01e30017c061c005f01830017c1474005f04d10017c1904005f070d0017c1854005f051b0017c08bc005f01430017c06d4005f06350017c18ec0361001b80018006e0a2e001b82f98006e0a1a001b800d800be0696002f81a6800be0a16002f8284800be0b92002f80008018a00370003000dc145c003705f3000dc143400370607000dc13cc003706b3000dc004400370089000dc006c005f051d0017c1c34005f051b0017c0084005f050b0017c06ec00bd00218001800860a2e00218338800860ca20021832780086097a002183308008606560021826a800860826002180d88008604c605268008c000c002305170008c19440023064f0008c176c002305c90008c03d40023050b0008c098c002306610008c0cac0023041302934002e0cea000b82928002e0b5e000b835b8002e0b5a000b83a48002e0b36000b82a98002e0c9a000b82888002e0a9a000b83bc8002e0a72000b829e8002e0a82000b82a28002e0a92000b82a78002e0aaa000b82ac8002e0aba000b82b08002e0aca000b82b48002e0ada000b834c8002e0ae2000b82ba8002e0af2000b83378002e0006000b82798002e0d66000b83c18002e0afa000b82c08002e0a3e000b80128002e0a2e000b82808002e0d3e000b827c8002e0232000b80038002e0a1a000b80548002e0982000b83038002e0032000b827e8002e0ce6000b83388002e0ca2000b83278002e00d6000b80108002e0012000b825e8002e0cc2000b81958002e0e46000b826a8002e07ba000b828d8002e0d42000b828e8002e012a000b80518002e0366000b80088002e0106000b80098002e0a42000b82098002e0a4e000b8005800be0b1e002f82cb800be0b16002f82c2800be0296002f802c800be04c601b08005c000c001700070005c0064001704f30005c14040017069f0005c13e4001700090005c1984001700210005c12f40017073f0005c1acc001704fd0005c19440017064f0005c0cac001707230005c0f740017051b0005c1a840017051d0005c1434001700a90005c13040017006b0005c145c001701190005c19d4001705250005c16bc001706b70005c16b4001707490005c166c001705530005c1934001705110005c1534001707790005c14e40017053d0005c1504001705450005c15240017054f0005c1554001705590005c1574001705610005c1594001705690005c15b4001706990005c15c4001705750005c15e40017066f0005c1e0c0017057d0005c16040017051f0005c0094001700950005c028c001706070005c0044001700830005c004c001705210005c101c001704d70005c1ba4001705db0005c04440017009d0005c19cc001706710005c1954001706530005c192c001706270005c1894001701d90005c002c005f05290017c131c005f04af0017c10ec005f042d0017c00ac005f039d0017c121c0729002b808281462004b06730012c19c4004b02010012c07f4004b05850012c163c004b059702c54004600060011800380046003200118279800460a020011834f8004609f200118004800460cc20011801080046097a0011839f800460a1a00118008800960a26002581c180096096e002583598009609fa00258328800960c9e00258195800960e46002581ee800960a3600258350800960a3a0025825d8009609aa0025803580096015200258260800960a2e002582f9800960c0e0025828f800960c960025832480096043a0025813c80096004a002b8042800ae0bde002b8014800ae0826002b8203800ae004e002b8293800ae063e002b8136800ae0db2002b8189800ae09de002b8175800ae05be002b8291800ae0a52002b8295800ae089e002b8230811b2005305530014c1934005305110014c1534005307790014c14e40053053d0014c1504005305450014c15240053054f0014c1554005305590014c1574005305610014c1594005305690014c15b4005306990014c15c4005305750014c15e40053066f0014c1e0c0053057d0014c1604005306750014c1494005305af0014c1adc005305ad0014c1d240053059b0014c1484005301ef0014c06640425002780018009e09e6002783598009e09fa0027825e8009e0ca2002783308009e0c9e002781958009e0e46002781ee8009e0a36002783508009e0a3a0027839f8009e0976002780038009e00320027828b8009e0c96002783248009e0826002782038009e0a4e0027818f8009e04be002781898009e0a56002782548009e074e03ce8012c1984004b04bd0012c1cfc004b05130012c0e0c004b00030012c13cc004b06b30012c13f4004b06510012c193c004b032b0012c1c8c004b03dd0012c146c004b06a10012c1474004b04d50012c145c004b05f30012c001c004b050d0012c154c004b064d0012c1444004b054d0012c1de4004b05390012c14f4004b05410012c1514004b05490012c153c004b05550012c1564004b055d0012c1584004b05650012c15a4004b056d0012c1a64004b05710012c15d4004b05790012c19bc004b07830012c15f4004b05810012c19d4004b05250012c16bc004b06b70012c16b4004b07490012c166c004b06730012c19c4004b04d70012c004c004b05210012c104c004b05270012c0094004f05290013c0764004f06430013c0bac004f058f0013c09b4004f05970013c098c004f058b02c24009609d6002582578009600ee0025822a800960cb603688009c135c002700070009c1434002704db0009c0794002704650009c14a4002704ab0009c1a4c00ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b83a48006e0b36001b82a98006e0c9a001b82888006e0a9a001b83bc8006e0a72001b829e8006e0a82001b82a28006e0a92001b82a78006e0aaa001b82ac8006e0aba001b82b08006e0aca001b82b48006e0ada001b834c8006e0ae2001b82ba8006e0af2001b83378006e0d66001b83c18006e0afa001b82c08006e0a3e001b80128006e0a2e001b808c8006e0982001b83248006e0c8e001b80308006e0a5a001b82978006e0082001b82c18006e0af6001b82bb8006e0ae6001b834d8006e0ade001b82b58006e0ace001b82b18006e0abe001b82ad8006e0aae001b82a88006e0a96001b82a38006e0a86001b829f8006e0a76001b83258006e0a6a001b829b8006e0a66001b82988006e00ae001b80498006e043a001b80d98006e031a001b80808006e0146001b80508006e0be6001b83038006e0ce6001b83388006e0b1e001b82cb8006e0b16001b82c28006e0036002f8042800be0bb6002f82e4800be01ea002f8285800be0c3e002f8014800be06960010800dc192400370647000dc000c003704f3000dc1acc00370061000dc14b40037052f000dc193400370511000dc153400370553000dc19bc00370783000dc15f400370675000dc1494003705af000dc1adc003705ad000dc1d240037059b000dc010400370583000dc15ec00370577000dc15cc0037069b000dc15bc0037056b000dc159c00370563000dc157c0037055b000dc155c00370551000dc152c00370547000dc150c0037) (ReplayFast.packedGroup 1 0x6e0006001b82798006e0a02001b834f8006e09f2001b82868006e0152001b800c8006e0cea001b82928006e0b5e001b835b8006e0b5a))))
def a15 : List (Nat × Nat) := [(5,0x6703041780a804980a003e00b), (8,0x13607083041500a0049815c07c038014007402c015), (9,0x3341820bc05c02a01400930308174050018), (13,0x19c0c1054027012605a014007c03400a), (16,0xab03841820a8050026412605e02b8118050016), (18,0xde06c5049817c09e01f), (19,0xe106703041780b0054028013c09904982300ee028), (20,0x7142c00e0054024c0b805802780a004001f), (21,0x2740ba054024c0f403e01e00c805001a)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f82b7800be0ad6002f82b3800be0ac6002f82af800be0ab6002f82ab800be0aa2002f82a5800be0a8e002f82a1800be0a7e002f829d800be0c96002f829a800be0a6e002f8299800be0a62002f828f800be0ce2002f83bc800be0a72002f829e800be0a82002f82a2800be0a92002f82a7800be0aaa002f82ac800be0aba002f82b0800be0aca002f82b4800be0ada002f834c800be0ae2002f82ba800be0af2002f82c0800be0ce6002f82c7800be0b2e002f82c5800be0b0a002f80a7800be0a2e002f8280800be0d3e002f827c800be0be6002f827e800be09f6002f80c3800be0306002f8268800be02ca002f8320800be0a3a002f830a800be0e1a002f8117800be0a36002f80a1800be0c6a002f831d800be018600f28013c1924004f06470013c0184004f052d0013c14bc004f064d0013c1444004f054d0013c154c004f066f0013c1e0c004f057d0013c19d4004f05250013c16bc004f06b70013c16b4004f07490013c166c004f00410013c160c004f057b0013c15dc004f05730013c1a6c004f056f0013c15ac004f05670013c158c004f055f0013c156c004f05570013c1544004f054b0013c151c004f05430013c14fc004f053b0013c192c004f05350013c14dc004f05330013c14c4004f051f0013c19c4004f07790013c14e4004f053d0013c1504004f05450013c1524004f054f0013c1554004f05590013c1574004f05610013c1594004f05690013c15b4004f06990013c15c4004f05750013c15e4004f05810013c19cc004f058f0013c165c004f058b0013c1614004f014f0013c0094004f050d0013c13f4004f04fb0013c1484004f01990013c061c004f01830013c1344004f06410013c009c005f01e30017c1474005f06150017c1c34005f022f0017c146c005f01430017c06d4005f06350017c18ec0361002782908009e03320027833a8009e0a4a002782d78009e0d6e002782d68009e0e92002782cd8009e0aa6002783268009e0a22002782a68009e0ef20027829c8009e0a7a002782a08009e0a8a002782a48009e0a9e002782aa8009e0ab2002782ae8009e0ac2002782b28009e0ad2002782b68009e0d32002782b88009e0aea002782bc8009e0cde002783c18009e0afa002782c08009e004a002782868009e0152002780148009e0de6002780a98009e09de002781788009e05ca002782938009e0a52002782958009e0d260734800dc000c003704f3000dc14040037069f000dc13e400370007000dc1434003700a9000dc006400370675000dc1494003705af000dc1adc003705ad000dc1d240037059b000dc154c0037064d000dc14440037054d000dc1de400370539000dc14f400370541000dc151400370549000dc153c00370555000dc15640037055d000dc158400370565000dc15a40037056d000dc1a6400370571000dc15d400370579000dc19bc003706b3000dc1e0c0037057d000dc16040037051f000dc009400370517000dc0464003704c1000dc192400370647000dc01840037052d000dc14bc00370041000dc160c0037057b000dc15dc00370573000dc1a6c0037056f000dc15ac00370567000dc158c0037055f000dc156c00370557000dc15440037054b000dc151c00370543000dc14fc0037053b000dc192c0037000b000dc14d400370537000dc14cc00370531000dc015c00370093000dc087400370101000dc028c003705f3000dc181c0037001b0013c009c005f05210017c0664005f01d50017c084c005f06f30017c0214005f04d50017c13bc005f02f10017c072c005f05db0017c14a4005f05270017c03d4005f06630017c1a4c005f04e502404009e000e002780058009e0036002780018009e09e6002782808009e0d3e0027827c8009e0a1a002780548009e00320027833a8009e0a4a002782d78009e0d6e002782d68009e0e92002782cd8009e0aa6002783268009e0a22002782a68009e0ef20027829c8009e0a7a002782a08009e0a8a002782a48009e0a9e002782aa8009e0ab2002782ae8009e0ac2002782b28009e0ad2002782b68009e0d32002782b88009e0aea002782bc8009e0cde002783598009e0f06002782be8009e0b020027828f8009e004a0027828b8009e0232002782608009e0c92002783238009e00c2002782968009e0a5e002780208009e0b06002782bd8009e0aee002782b98009e0d36002782b78009e0ad6002782b38009e0ac6002782af8009e0ab6002782ab8009e0aa2002782a58009e0a8e002782a18009e0a7e0027829d8009e0c960027829a8009e0a6e002782998009e0a620027802b8009e0126002780c68009e004e002f80eb800be0c4a002f80ec800be0a3a002f8294800be0e1a002f8257800be0a36002f80a6800be030e002f80c0800be09a6002f80ce800be0336002f8270800be0a12002f8291800be070e002f8227811b2004f00030013c13cc004f05010013c1a7c004f04f90013c001c004f050d0013c02a4004f00190013c19d4004f05250013c16bc004f06b70013c16b4004f07490013c166c004f05530013c1934004f05110013c1534004f07790013c14e4004f053d0013c1504004f05450013c1524004f054f0013c1554004f05590013c1574004f05610013c1594004f05690013c15b4004f06990013c15c4004f05750013c15e4004f066f0013c1acc004f07830013c15f4004f05810013c147c004f00250013c145c004f01190013c1304004f06490013c191c004f00610013c14b4004f052f0013c0104004f05830013c15ec004f05770013c15cc004f069b0013c15bc004f056b0013c159c004f05630013c157c004f055b0013c155c004f05510013c152c004f05470013c150c004f053f0013c14ec004f064b0013c002c004f05350013c14dc004f05330013c14c4004f00570013c024c004f01010013c028c004f05f30013c181c004f00830013c0214004f04b70013c176c004f05c90013c03dc004f00f50013c142c004f00c10013c1984004f034b0013c1454004f00270017c0dfc0e7d) (ReplayFast.packedGroup 4 0x18c1924006306470018c000c006304f30018c1acc006300610018c14b40063052f0018c1934006305110018c1534006305530018c19bc006307830018c15f4006306750018c1494006305af0018c1adc006305ad0018c1d240063059b0018c0104006305830018c15ec006305770018c15cc0063069b0018c15bc0063056b0018c159c006305630018c157c0063055b0018c155c006305510018c152c006305470018c150c0063053f0018c14ec0063064b0018c14d4006305370018c14cc006305310018c147c006306710018c1de4006305390018c14f4006305410018c1514006305490018c153c006305550018c15640063055d0018c1584006305650018c15a40063056d0018c1a64006305710018c15d4006305790018c1604006306730018c163c006305970018c162c006305850018c053c006305170018c14040063069f0018c13e4006305f30018c00640063050d0018c13ec0063007f0018c00bc006301690018c14740063070d0018c146c0063019d0018c0554006301590018c1424006300650018c0d34006300210285400be0c92002f8323800be09e6002f8359800be00c2002f8296800be0a5e002f8326800be0a22002f82a6800be0aa6002f8337800be0f06002f82be800be0cea002f8292800be0b5e002f835b800be0b5a002f83a4800be0b36002f8020800be0b06002f82bd800be0aee002f82b9800be0d36))
def a16 : List (Nat × Nat) := [(13,0x6703041780a804980a003e01a), (19,0x38a1600ab05381c00ce05e02ec15009c049816808202800f805801c00a), (23,0x53826c0ce05b02a012605e02e81680a003e014005801c00a), (24,0x55829c13608c038419c0c1054027012605e02e816807c028010006c02c00a)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x658328801960c9e006583928019600da006582858019600ca00758330801d60dce0075813e801d60e7e00758232801d606360075825280f3a00db000b0036c143c00db00070036c143400db00030036c13cc00db05010036c1a7c00db04f90036c181c00db05c90036c02d400db00830036c01c400db00750036c064400db02270036c0b1c00db007f0036c1e5c00d9008380058020e0a1e0083832a8020e0ca60083809e8020e04360083815e8020e00fe008383cb8020e0a56008380368020e09d2008381468020e07260518803fc002c00ff050f003fc194400ff0653003fc1afc00ff04d9003fc000c00ff04f3003fc140400ff069f003fc13e400ff051f003fc001c00ff050d003fc1acc00ff0521003fc066400ff01d5003fc083c00ff0213003fc13bc00ff01cb003fc1ce400ff03cf003fc198c0a4d00758001801d609e600758280801d60d3e0075827c801d6000e00758286801d6016a007582e4801d6001600758287801d60ca200758329801d60d7e0075826c801d60c0e0075828f801d60d660075801b801d602760075810c801d6057600758038801d600da007583cb801d60a42007580cc801d603aa00758107801d6042600758277801d603960075839c801d6079e007583318149a00db000b0036c143c00db06510036c194c00db06bf0036c136400db00030036c13cc00db05010036c1a7c00db04f90036c145c00db06730036c19c400db052b0036c10cc00db006d003ac046c00eb0039003ac0f3c00eb0663003ac149c00eb0771003ac0b7c056900718313801c60c6200848036c000c00db05170036c14ac00db011b0036c12c400db04af0036c149c00db05290036c1e9400db07710382400e600060039828b800e60236003982f9800e6000e00398286800e60c0e00398279800e60d660039827e800e609960039809c800e605be0039816c800e605c600398293800e60a5200398291800e60d26073a801bc000c006f0517001bc13cc006f0501001bc1a7c006f04f9001bc17cc006f050d001bc181c006f0019001bc1acc006f0037001c40196068200658328801960ca60065835f801960c9e00658285801960cc2006583738019600620065839f8019606360065821a80f3a008b00030022c145c008b04cd0022c0ea4008b039b0022c14ac008b05190022c1754008b028d0022c01d4020900398286800e60c9a00398288800e60a9a003982a9800e60cde003983c1800e60afa0039833a800e60a4a003982d7800e60d6e003982d6800e60e92003982cd800e60082003982c1800e60af6003982bb800e60ae60039834d800e60ade003982b5800e60ace003982b1800e60abe003982ad800e60aae003982a8800e60a96003982a3800e60a860039829f800e60a7600398323800e600c200398296800e60a5e0039827d800e60c9600398324800e6097a003982e4800e600b60039802f800e6006a003982db800e602b200398298800e60a3600398299800e60e1a0039829b800e60a3a0039829a800e602d2001a801bc000c006f0517001bc13cc006f0501001bc1a7c006f04f9001bc17cc006f050d001bc181c006f0019001bc1acc006f04fb001bc1354006f0031001bc142c006f05c9001bc00d4006f0155001bc146c006f070d001bc1474006f016d001bc05a4010100358286800d60a16003582e4800d6006a0037830b800de0a3e00378030800de09f600378288800de0b62003780c3800de030a00378267800de0e160037838d800de0c7a00378308800de0a36003780a8800de0e1a0037835a800de0a3a003780eb8006a006b0625001ac18bc01090031833081c82004f06530013c1944004f04d90013c07fc004f06bf0013c0ea40a55001b80428006e0b8600808008c002c0023050f0008c000c002304f30008c14040023069f0008c13e40023051f0008c001c0023050d0008c1acc002305170008c1954002306530008c13340023012f0008c046c002301130008c04c40023052b0008c1464002307970008c0e4c002305210008c121c002301990008c07c4002305290008c07940de5000b80018002e0a2e000b82798002e0a02000b834f8002e09f2000b82f98002e000e000b82868002e0c0e000b828f8002e0032000b83268002e0a22000b82a68002e0aa6000b83378002e0d66000b83c18002e0afa000b833a8002e0a4a000b82d78002e0d6e000b82d68002e0e92000b82cd8002e0082000b82c18002e0af6000b82bb8002e0ae6000b834d8002e0ade000b82b58002e0ace000b82b18002e0abe000b82ad8002e0aae000b82a88002e0a96000b82a38002e0a86000b829f8002e0a76000b83238002e00c2000b82968002e0a5e000b83bc8002e0a72000b829e8002e0a82000b82a28002e0a92000b82a78002e0aaa000b82ac8002e0aba000b82b08002e0aca000b82b48002e0ada000b834c8002e0ae2000b82ba8002e0af2000b82c08002e09fa000b827d8002e0ce6000b83388002e0c96000b83248002e0982000b80548002e0232000b80128002e00160011829a800460a6e00118299800460a620011802b800460126001180508004601460011808080046031a001180d980046043a0011800d8004600de00118036800460b1e0011828c800460b2e001182c5800460b0a001180a780046004e0011801880046006a001180c380046030600118268800460c8200118008800de0102003780b3800de0a3a0037830a800de0e1a00378117800de0a36003780a1800de0c6a0037831d800de018600f28008c172400230011001bc0d2c0a1500358001800d60a2e00358279800d60a020035834f800d609f2003582f9800d60a1a00358303800d60a3e00358359800d609f60035801a800de0a3600378386800de0a3a003780b6800de032e00378040800de0a12003781a680042006b0003001ac145c006b04f3001ac1404006b069f001ac13e4006b05f3001ac147c006b06b3001ac13ec006b019d001ac0554006b0159001ac1424006b034d001ac0044006b0021001ac01940a15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd82d7800360d6e000d82d6800360e92000d82cd800360ce6000d801a800360b1e000d82cb800360b16000d82c2800360016000d8287800360a2e000d8280800360d3e000d827c800360be6000d828f80036000e000d800c800360a1a000d8261800360682000d819f80036067a000d8290800360a12000d8285800360332000d80f8800360372000d82e48003600aa000d802f8003600d2000d807e800360316000d810c800360426000d8106800360022000d801780036026a000d800680122006b000b001ac143c006b0003001ac145c006b04f3001ac1404006b069f001ac13e4006b05f3001ac001c006b050d001ac181c006b051f001ac0064006b06b3001ac00dc006b04c3001ac0f0c006b03bf001ac0d04006b033d001ac1484006b050b001ac0664006b01d5001ac07b4006b00350032c083c00cb02130032c0bdc00cb02f90032c0bc400cb04d50032c071400cb05270032c148c00cb05290032c146c00cb04450032c1a4c08f90035810c800d6043600358113800d2006f000b001bc143c006f0007001bc1434006f0003001bc13cc006f0501001bc1a7c006f04f9001bc181c006f051f001bc0194006f04cd001bc0ea4006f039b001bc0e94006f0045001bc14ac006f0519001bc1454006f010d001bc043c006f018f001bc0b0c006f01fb001bc0a34006f024d001bc0acc006f02e5001bc0b7c006f0137001bc1484006f0527001bc00dc00db050b0036c104c006100658005801960a1e) (ReplayFast.packedGroup 2 0xd8338800360aa6000d8326800360a22000d82a6800360ef2000d829c800360a7a000d82a0800360a8a000d82a4800360a9e000d82aa800360ab2000d82ae800360ac2000d82b2800360ad2000d82b6800360d32000d82b8800360aea000d82bc800360cde000d80018003609e6000d8359800360f06000d82be800360b02000d833a800360a4a))))
def a17 : List (Nat × Nat) := [(5,0x3381820bc054024c05001f), (6,0x3381820bc0540284126028), (13,0x8e02700b803c010007402800b), (19,0xc1054028013e09302f815c09e028), (24,0xd80608280132093), (26,0x3381820bc054024c0b6028), (28,0x2800c105e02c415009303f8104050020), (34,0x2740c105f82a013e09302d80f005001d), (56,0x8e02700f605b01e008003a014)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7490005c166c001705a90005c19cc001706710005c19440017064f0005c14040017051f0005c1a7c001704f90005c17cc0017000b0006c143c001b00350006c163c001b05970006c164c001b058b0006c1664001b05850006c0034002300270008c0154002304bd0008c1984002306e70008c00c4002304d50008c0bfc0023051b0008c1a84002301430008c052c0023051d0008c0f540023059d0008c167c002305a30008c1694002305ab0008c004400cb00b90032c04bc00cb01370032c148400cb002f0032c104c00cb052b0032c149c00cb02670032c01b400cb02b10032c0b1c00cb02cf0032c060c00cb01570135400460cea00118292800460b5e0011835b800460b5a001182a9800460c9a00118288800460a9a001183bc800460a720011829e800460a82001182a2800460a92001182a7800460aaa001182ac800460aba001182b0800460aca001182b4800460ada0011834c800460ae2001182ba800460af20011833780046000600118279800460d66001183c1800460afa001182c0800460b0e0011833980046006a001182c7800460b26001182cc8004609fa0011827d80046001600118287800460ca20011802a80046097a00118330800460c9e0011837380046001a001180188004605fe0011828d80046028600118350800460a3a001181ea800460b3a001182cf800460b46001182d5800460b52001182d2800460ce2001183a4800460b36001182cb800460b16001182c2800460a3e001180a58004609aa0011825a80046004e0011828b800460a020011834f8004609f2001182f980046000e0011800c80046002200658032801d60a4200758017801d6082600758295801d60a4e0075808d801d604ce00758036801d6056200758163801d6059e007580c1801d602ae026a8036c092400db02470036c168400db067702d3401960a360065828f80196033200658366801960446006581138019602ba006580c38019603060065831b801960c82006582d0801960cee05a6802ac147c00ab000b002ac143c00ab0671002ac154c00ab064d002ac144400ab054d002ac1de400ab0539002ac14f400ab0541002ac151400ab0549002ac153c00ab0555002ac156400ab055d002ac158400ab0565002ac15a400ab056d002ac1a6400ab0571002ac15d400ab0579002ac19bc00ab0003002ac13cc00ab06b3002ac1e0c00ab057d002ac160400ab0675002ac149400ab05af002ac1adc00ab05ad002ac1d2400ab059b002ac19cc00ab0035002ac163c00ab0597002ac162c00ab0585002ac003400ab0027002ac145c00ab0501002ac1a7c00ab04f9002ac17cc00ab0007002ac143400ab050b002ac172400ab00b5002ac015400cb00110032c019400db05210036c066400db01b90036c017c00db0219036640196000600658279801960a020065834f8019609f200658003801960a1a0065828580196016a00658008801960ce2006582a9801960c9a00658288801960a9a006583bc801960a720065829e801960a82006582a2801960a92006582a7801960aaa006582ac801960aba006582b0801960aca006582b4801960ada0065834c801960ae2006582ba801960af200658337801960d66006583c1801960afa006582c0801960cea00658292801960b5e0065835b801960b5a006583a4801960b360065833980196006a006582c7801960b2e006582c5801960b0a0065828b8019600aa006582e4801960a3e00658005801960a1e0065800680196004e006582f980196005e006582958019602360065813380196006e0065833180196096200658032801b600be006d80dd801b60a36006d8036801d60baa0075807a801d6027e00758160801d6007200758158801d60086007581208148a00db06710036c154c00db064d0036c144400db054d0036c1de400db05390036c14f400db05410036c151400db05490036c153c00db05550036c156400db055d0036c158400db05650036c15a400db056d0036c1a6400db05710036c15d400db05790036c19bc00db00030036c13cc00db06b30036c1e0c00db057d0036c160400db06750036c149400db05af0036c1adc00db05ad0036c1d2400db059b0036c19cc00db00350036c163c00db05970036c162c00db05850036c145c00db052b0036c099c00db05010036c1a7c00db04f90036c046c00db00110036c147c00db000b0036c143c00db000d0036c009c00db06550036c194c00db05190036c0e6c00db03930036c0f3c00db04e90036c00e400db02c5015a401960ce2006582a9801960c9a00658288801960a9a006583bc801960a720065829e801960a82006582a2801960a92006582a7801960aaa006582ac801960aba006582b0801960aca006582b4801960ada0065834c801960ae2006582ba801960af20065833780196000600658279801960d66006583c1801960afa006582c0801960cea00658292801960b5e0065835b801960b5a006583a4801960b360065833980196006a006582c7801960b2e006582c5801960b0a0065828b8019604ce00658280801960d3e0065827c8019602360065802a80196000e0065828680196016a0065800680196001600658287801960be60065807e8019602760065807a801960072006582ea80196079e006581cd81462006f0517001bc142c006f0055001bc149c006f01bd001bc017c006f00fd001bc09d4006f00f5001bc177403d500118005800460a1e001180018004609e600118280800460d3e0011827c800460d660011827e8004609de00118008800de0a4200378017800de0a560037816c800de05c600378294800de0a460037801b8019605be0526801bc19bc006f0655001bc193c006f0647001bc198c006f0693001bc1974006f073b001bc19fc006f004f001bc010c006f066b001bc10640da9002f81d481e5a002304ef0008c00340023000b0008c143c002300030008c13cc002305010008c1a7c002304f90008c0b94002302f70008c1ce40023052b0008c149c002303a90008c198c079d) (ReplayFast.packedGroup 3 0x5170008c12bc0023000d0008c142c002300510008c02cc0023050f0008c1424002304290008c0c3c00a5000d80018003609e6000d83598003609fa000d832a800360c9e000d825e800360cc2000d839f80036078a000d832e800360706004e8005c001c001700190005c1434001705530005c1934001705110005c1534001707790005c14e40017053d0005c1504001705450005c15240017054f0005c1554001705590005c1574001705610005c1594001705690005c15b4001706990005c15c4001705750005c15e40017066f0005c000c001704f30005c1acc001707830005c15f4001705810005c161c001704fd0005c13ec001705170005c19d4001705250005c16bc001706b70005c16b40017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11828b800460a4e0011812f8004609e6001183598004609f60011827e800460016001182838004609da00118003800460a1a001181588004605820011816580046059e00118136800460bba001182f8800460c860011807a800460a52001180088009e0a42002780cc8009e011602148008c130c0023000b0008c001c0023050d0008c000c0023) (ReplayFast.packedGroup 0 0x460006))))
def a18 : List (Nat × Nat) := [(5,0x19c0c105e02a0126028), (6,0x2000f406082f01500a004c824c080028), (8,0x3e01820bc054024c10007f03701780b004f01f00e0050021), (23,0xff070830413e093), (27,0xf805b02a013009304001d80ae03e01c00a0040014), (54,0x26a13301fc0de04f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45801380116010a0045803380116061e0045802a801160e4a00458290801160736004580cc801160a3200458366801160c020045810c80116043e0045816580116008a0089802f802260562008982c7802260c42008982cb802260b1605848042c000c010b05170042c002c010b00270042c0044010b007f0042c001c010b050d0042c1724010b06750042c1494010b05af0042c1adc010b05ad0042c1d24010b059b0042c154c010b064d0042c1444010b054d0042c1de4010b05390042c14f4010b05410042c1514010b05490042c153c010b05550042c1564010b055d0042c1584010b05650042c15a4010b056d0042c1a64010b05710042c15d4010b05790042c19bc010b04f30042c1acc010b07830042c15f4010b05810042c0194010b04ed0042c0064010b00890042c1484010b00550042c143c010b00630042c0144010b00850045c024c011704b10045c0afc011705270045c097c056100898003802260a1a008982e480226000600898279802260d660089827d8022609fa00898005802260a0e0089827c802260032008982a9802260c9a00898288802260a9a008983bc802260a720089829e802260a82008982a2802260a92008982a7802260aaa008982ac802260aba008982b0802260aca008982b4802260ada0089834c802260ae2008982ba802260af200898337802260f06008982be802260b020089828b802260cea00898292802260b5e0089835b802260b5a008983a4802260b3600898339802260ce2008980cc802260372008980e2802260e9a008982c2802260a3600898031802260b160089838680226061e008982cb802260a3a00898392802260b1e008980f1802260e56008981cd80226043e0089828c802260c020044803fc002c00ff0003003fc13cc00ff06b3003fc1d7400ff0007003fc143400ff05c9003fc19d400ff0525003fc16bc00ff06b7003fc16b400ff0749003fc166c00ff0553003fc193400ff0511003fc153400ff0779003fc14e400ff053d003fc150400ff0545003fc152400ff054f003fc155400ff0559003fc157400ff0561003fc159400ff0569003fc15b400ff0699003fc15c400ff0575003fc15e400ff066f003fc1e0c00ff057d003fc160400ff0065003fc13ec00ff04fd003fc141c00ff04f9003fc006400ff0517003fc194c00ff0651003fc13bc00ff007f0044c020c011300270044c0214011300630044c13040113030f0044c0cdc011300550044c0fd4011305210044c0b84011302dd0044c0714011305230044c149c0113051b0044c0e1c0113044502354018e0bea0063825e8018e0a1e006380288018e0126006380508018a010b04d50042c002c010b00030042c13cc010b06b30042c1d74010b04bb0042c13ec010b04fd0042c141c010b04f90042c001c010b064b0042c191c010b04b50042c1d34010b015b0042c1484010b051b0042c10e4010b070d0042c0fdc010b031d0042c0c8c010b03830042c12dc0609008380018020e0a2e008382fa8020e097a0083819f8020e069a008382878020e0a42008380958020e00a2008383a68020e0126008380508018a00ff0007003fc143400ff05c9003fc006400ff0003003fc145c00ff007f0041c0cfc0107050f0041c04ac00cd007f8277801fe000e007f8286801fe0b92007f8005801fe0032007f8001801fe0a2e007f8013801fe00ce007f802a801fe0a42007f8170801fe05ba007f8291801fe0a4e007f81c3801fe0cc603c48033c17d400cf04bd0033c143c00cf00510033c024c00cf00a1002f401560ca6005583288015609820055821480156061e03368008c19d4002305250008c16bc002306b70008c16b4002307490008c166c002305530008c1934002305110008c1534002307790008c14e40023053d0008c1504002305450008c15240023054f0008c1554002305590008c1574002305610008c1594002305690008c15b4002306990008c15c4002305750008c15e40023066f0008c000c002304f30008c1acc002307830008c15f4002305810008c0194002304fb0008c13f40023000b0008c141c002300070008c1434002306530008c1944002304c30008c0154002300110033c019c00ff0521003fc00d400ff0075003fc142c00ff00a5003fc143c00ff0429003fc0c3c066d00758277801d60cc200758018801d6078a00758209801d6070e00758293801d605b60522801ac1424006b0035003ac02cc00eb066102854019e09de006782618019e000e006782868019e016e0067816e8019e05ae006782858019e0a4e006782948019e0d26000c8032c19cc00cb06710032c07fc00cb01fb0032c161400cb058f0032c165c0b150055826180156001600558003801560a1a0055826a8015600620055828580156014a0055803380156016600558287801560a4200558284801560852005581878014a002300030008c145c0023000b0008c130c002300270008c0154002305270008c17dc00210055826180156000e00558286801560cc60055801a8015600aa0065828780196015600658052801960a42006582858019608260030802ac000c00ab0517002ac002c00ab04c3002ac009c00ab04ed002ac001c00ab050d002ac154c00ab064d002ac144400ab054d002ac1de400ab0539002ac14f400ab0541002ac151400ab0549002ac153c00ab0555002ac156400ab055d002ac158400ab0565002ac15a400ab056d002ac1a6400ab0571002ac15d400ab0579002ac19bc00ab04f3002ac1acc00ab0783002ac15f400ab0581002ac19d400ab0525002ac16bc00ab06b7002ac16b400ab0749002ac166c00ab0673002ac19c400ab0653002ac194400ab04c1002ac0c3c00ab0725002ac0cdc00ab039b002ac10a400ab0519002ac148400ab0601002ac066400ab008b002ac085400ab021f002ac0b2c00ab0045002ac0ac400ab058f002ac099c00ab0597002ac162c0b0900358261800d60a120035805981cfa004f04cd0013c04ac004f01290013c143c004f05150013c0c440e49) (ReplayFast.packedGroup 3 0x5810022c0194008b04fb0022c13f4008b000b0022c141c008b04f90022c0064008b05170022c011400ff033f003fc020c00ff050f003fc04ac00cd004580088011600fe00458001801160a2e004582fa80116000e00458286801160b920045825e801160cea00458292801160b5e0045835b801160b5a004583a4801160b36004582a9801160c9a00458288801160a9a004583bc801160a720045829e801160a82004582a2801160a92004582a7801160aaa004582ac801160aba004582b0801160aca004582b4801160ada0045834c801160ae2004582ba801160af2004583378011609e600458359801160f06004582be801160b02004580328011609da0045800580116003200458339801160ce2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b70022c16b4008b07490022c166c008b05530022c1934008b05110022c1534008b07790022c14e4008b053d0022c1504008b05450022c1524008b054f0022c1554008b05590022c1574008b05610022c1594008b05690022c15b4008b06990022c15c4008b05750022c15e4008b066f0022c000c008b04f30022c1acc008b07830022c15f4008b) (ReplayFast.packedGroup 0 0x22c001c008b050d0022c1724008b00110022c19d4008b05250022c16bc008b))))
def a19 : List (Nat × Nat) := [(8,0xc105e02a012607f037013c050021), (19,0x6782a014009303f80fc06e028), (26,0x30415009304800a004201d), (34,0x1820bc054024c12207f037013c050019), (42,0x1c20cf050027c126091), (49,0x54027812605e01f00dc05002000c805001c008), (50,0xde06c504981fc0be04f), (51,0x54027812605e02c00f806e028010006402800e), (58,0x7083041780a8050026412609104081fc080028)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49802880126010e0049828d801260e1a0049828e80126032e0049800b801260092008982778022609620089825980226095e00898293802260a46008982948022604be0089811d802260c86008980f480226007a02928024c1434009305090024c13cc009306b30024c1c340093051d0024c005c009304fd0024c13ec009303d30024c136c009305170024c009c009304ed0024c10e40093043b0024c0f6c0093040f0024c135c009305270024c02040093025f0024c0234009302bd0024c0ac4009300490044c0b6c011304cb03bf4021e0a12008780018021e0a2e008782fa8021e000e008782868021e0b920087825e8021e0032008782798021e0d66008783508021e033a008780028021e0a3a0087802d8021e00d2008780258021e008e008783cf8021e0996008780728021e0a26008782918021e096600878229811b200a304db0028c000c00a304f30028c1acc00a306730028c19bc00a304d50028c1abc00a304390028c135c00a304b10028c12bc00a305270028c108400a301c90028c1c340a3500018003800060a1a000182e48000600160001800c800060c9a00018288800060a9a000182a9800060cde000180018000609e600018359800060f06000182be800060cea00018292800060b5e0001835b800060b5a000183a4800060b3600018020800060b06000182bd800060aee000182b9800060d36000182b7800060ad6000182b3800060ac6000182af800060ab6000182ab800060aa2000182a5800060a8e000182a1800060a7e0001829d800060c8e00018030800060a5a000182978000609f60001828b800060c9600018324800060a1e000180338000600c6000180288000609aa000180ad800060002008780498021e0a36008782988021e0146008783868021e07fe008782998021e0a3a0087829b8021e001e0087800b8021e0a6a008780358021a00bf0045002fc142400bf0007002fc143400bf05c9002fc004400bf0675002fc149400bf05af002fc1adc00bf05ad002fc1d2400bf059b002fc154c00bf064d002fc144400bf054d002fc1de400bf0539002fc14f400bf0541002fc151400bf0549002fc153c00bf0555002fc156400bf055d002fc158400bf0565002fc15a400bf056d002fc1a6400bf0571002fc15d400bf0579002fc19bc00bf0003002fc13cc00bf06b3002fc1e0c00bf057d002fc160400bf0065002fc006400bf0041002fc160c00bf057b002fc15dc00bf0573002fc1a6c00bf056f002fc15ac00bf0567002fc158c00bf055f002fc156c00bf0557002fc154400bf054b002fc151c00bf0543002fc14fc00bf053b002fc191c00bf0061002fc14b400bf052f002fc13ec00bf0517002fc19cc00bf0671002fc192c00bf0649002fc017c011300830044c0d040113050f0044c04ac011300510044c018c011300930044c056c011300010044c028c0113018d0044c146c011305310044c1c34011305330044c1474011305370044c065c011300170044c14d4011301610044c01ac011301890044c021c0113061d0044c075c011305850044c163c0113059702c54020e0a12008380038020e0a1a008382e48020e097a0083833a8020e0a4a008382d78020e0d6e008382d68020e0e92008382cd8020e0aa6008383268020e0a22008382a68020e0ef20083829c8020e0a7a008382a08020e0a8a008382a48020e0a9e008382aa8020e0ab2008382ae8020e0ac2008382b28020e0ad2008382b68020e0d32008382b88020e0aea008382bc8020e0cde008380018020e09e6008383598020e0f06008382be8020e0b02008380328020e09f60083827e8020e0016008382838020e09da0083800c8020e0ce6008383388020e0a42008381a78020e0332008380dc8020e038a008380e38020e0672008382c28020e0a36008382938020e010a008382c58020e0e1a008383318020e0b2e0083828e8020e0b1e008380f18020e002e008381078020e042e0083810d8020e00920083804b8020e0102008382658020e0c62008381e58020e0956076c802fc000c00bf0517002fc17d400bf0007002fc143400bf05c9002fc12f400bf0011002fc19d400bf0525002fc16bc00bf06b7002fc16b400bf0749002fc166c00bf0553002fc193400bf0511002fc153400bf0779002fc14e400bf053d002fc150400bf0545002fc152400bf054f002fc155400bf0559002fc157400bf0561002fc159400bf0569002fc15b400bf0699002fc15c400bf0575002fc15e400bf066f002fc13cc00bf06b3002fc1e0c00bf057d002fc160400bf0065002fc13ec00bf04fd002fc002c00bf0507002fc13b400bf0019002fc19c400bf0655002fc194c00bf007f002fc0d0400bf0339002fc148400bf0199002fc020c00bf0085002fc1b3400bf0219002fc0b2c00bf005f0044c0ac4011302b30044c1884011302650044c13a4011305850044c1684011307810044c0e4c0a31008580018021609e6008583598021609fa0085832a802160c9e008582778021605c20085816e8021605ae00858291802160a4e00858294802160cc6008583498021607960085832e80216070a004e8041c000c010704f30041c1acc010701990041c1304010700110041c19d4010705250041c16bc010706b70041c16b4010707490041c166c010705530041c1934010705110041c1534010707790041c14e40107053d0041c1504010705450041c15240107054f0041c1554010705590041c1574010705610041c1594010705690041c15b4010706990041c15c4010705750041c15e40107066f0041c1e0c0107057d0041c1604010700650041c002c010705170041c1954010706530041c1944010701290041c0484010700fb0041c1454010705190041c1e44010703110041c0e4c010703590041c0cd4010704e90041c169c010703ef0041c0fd4010706330041c1684010700830042c13bc010b02e10042c0b74010b05230042c149c010b03810042c10f408d5008382768020e0d9a0083816580ae200ff050f003fc04ac00cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1783a48005e0b36001782a98005e0c9a001782888005e0a9a001783bc8005e0a720017829e8005e0a82001782a28005e0a92001782a78005e0aaa001782ac8005e0aba001782b08005e0aca001782b48005e0ada0017834c8005e0ae2001782ba8005e0af2001783378005e0f06001782be8005e0b02001780328005e000e001782868005e09fa001783398005e0caa001783278005e0a3a001780f18005e002e008782118021e0102008782778021e05c20087816e8021e05ae008782918021e0a4e008782948021e0cc6008783498021e0cba0087836f8013a010304ed0040c1434010300030040c145c010306f30040c086c010302cb0040c0204010f02b10043c0acc010f060f0043c097c010f04e90043c14a4010f027b02934012600060049828b8012600160049801380126008a0049828480126000e00498286801260b9200498008801260cea00498292801260b5e0049835b801260b5a004983a4801260b36004982a9801260c9a00498288801260a9a004983bc801260a720049829e801260a82004982a2801260a92004982a7801260aaa004982ac801260aba004982b0801260aca004982b4801260ada0049834c801260ae2004982ba801260af2004983378012609e600498359801260f06004982be801260b02004980328012609da0049800c801260ca60049832880126000200498214801260d7e00498029801260736004981d28012607e2004981fc801260a320049828a801260c02) (ReplayFast.packedGroup 1 0x5e0006001782798005e0d66001782908005e0332001780088005e0cea001782928005e0b5e0017835b8005e0b5a))))
def a20 : List (Nat × Nat) := [(0,0xe106082f01500a004f024c0bc03e0140080032011), (11,0xe006603041780a804981fc0dc04f01f00a0028011), (36,0x3841820bc054028012607f037013c050019), (40,0x3841bc0d006082a014009c0498164050019), (47,0x13509981820bc054028412607f037013c050019), (63,0x54027812607f02f016006e028010006402800e), (64,0xdc06082a013809304001fc0dc06102f01700a003e014008002800c), (65,0xe006082f01500a104982400fe05902780a0040019), (66,0x1820be05e02a012608103f8184080028)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x582a0800160a8a000582a4800160a9e000582aa800160ab2000582ae800160ac2000582b2800160ad2000582b6800160d32000582b8800160aea000582bc800160cde00058279800160d66000583c1800160afa000582c08001600ca00058005800160b0e0005827e8001609f60005833980016004e00058024800160a420005800b800160332000583868001607aa0005828d800160286000580e280016000a004b82ce8012e00b6004b82cf8012e0432004b82cc8012e0426004b82c98012e03aa058e8023c0044008f06750023c1494008f05af0023c1adc008f05ad0023c1d24008f059b0023c154c008f064d0023c1444008f054d0023c1de4008f05390023c14f4008f05410023c1514008f05490023c153c008f05550023c1564008f055d0023c1584008f05650023c15a4008f056d0023c1a64008f05710023c15d4008f05790023c19bc008f00030023c13cc008f06b30023c1e0c008f057d0023c1604008f00650023c13ec008f04fd0023c002c008f05070023c13b4008f00070023c0064008f050d0023c0184008f05170023c16c4008f050b0023c1984008f00470025c0d2c009700270025c00c40097073f0025c104c009700750025c0154009705270025c143c0097025f0025c0ac4009702bf0025c1d1c009700950025c0164009700570025c01bc0097006b0025c1864009701af035a4011e0a16004783308011e00220047833a8011e0a4a004782d78011e0d6e004782d68011e0e92004782cd8011e0aa6004783268011e0a22004782a68011e0ef20047829c8011e0a7a004782a08011e0a8a004782a48011e0a9e004782aa8011e0ab2004782ae8011e0ac2004782b28011e0ad2004782b68011e0d32004782b88011e0aea004782bc8011e0cde004780018011e09e6004783598011e0f06004782be8011e0b02004780328011e09f60047827e8011e0016004782838011e000e0047800c8011e0a1a004783398011e0caa004783278011e0a42004780cc8011e008e004b819e8012e0692004b80258022600be008980438022605c20089816e8022605ae00898042802260a4600898293802260a52008981d8802260d260089832e802260e7a0089802780226099200898228802260dbe008982118022607ca008981f3802260d7600898234802260e12036c8043c01a40de5005f82908017e03ca005f802f814a200d305170034c143c00d3012b0034c13b400d304f30034c1acc00d300610034c1e0c00d305110034c149400d305b10034c087400d302cb0034c1d1c00d300950034c0ac400d306210034c015c00d3006f0034c01ac00d306190034c06bc0d69005f82758017e0a42005f82858017e0aa6005f83268017e0a22005f82a68017e0ef2005f829c8017e0a7a005f82a08017e0a8a005f82a48017e0a9e005f82aa8017e0ab2005f82ae8017e0ac2005f82b28017e0ad2005f82b68017e0d32005f82b88017e0aea005f82bc8017e0cde005f83c18017e0afa005f82c08017e0cea005f82928017e0b5e005f835b8017e0b5a005f83a48017e0b36005f83398017e0ce2005f83288017e0c9e005f826b8017e03aa005f80f18017e0b1e005f828e8017e0b2e005f83868017e00ee005f82c58017e0a36005f80df8017e0d26005f82c28017e0652005f80da8105a009700030025c145c0097050f0025c04ac009705210025c13b4009700190025c1434009705530025c1934009705110025c1534009707790025c14e40097053d0025c1504009705450025c15240097054f0025c1554009705590025c1574009705610025c1594009705690025c15b4009706990025c15c4009705750025c15e4009706750025c1494009705af0025c1adc009705ad0025c1d240097059b0025c19cc009704ef0025c0ed40097004b002fc12ac00bf0527002fc097c00bf02b1002fc0afc00bf02cb002fc025400bf06cd002fc083c00bf0629002fc054c00bf059702c74012e0a42004b82768012e0006004b828b8012e0a52004b83d28012e03ca06ac8023c000c008f04f30023c1acc008f05210023c0664008f050b0023c1984008f00110023c19d4008f05250023c16bc008f06b70023c16b4008f07490023c166c008f05530023c1934008f05110023c1534008f07790023c14e4008f053d0023c1504008f05450023c1524008f054f0023c1554008f05590023c1574008f05610023c1594008f05690023c15b4008f06990023c15c4008f05750023c15e4008f066f0023c1e0c008f057d0023c1604008f00650023c13ec008f04fd0023c002c008f05070023c13b4008f05170023c1944008f064f0023c16c4008f00270023c0cb4008f00310023c1cfc008f04650023c0bec008f04d50023c146c008f06a10023c050c008f051d0023c004c008f02130023c0974008f02cb0023c011c009704ef0025c12ac009702b10025c0acc009705290025c099c009702650025c0a14009702830025c186400970231031a4011e0cc2004780068011e078a004783498011e0996004781bf8011e070e004781c18011e0a520047828a8011e0a46004782898011e05ae06fe800ac0044002b0675000ac1494002b05af000ac1adc002b05ad000ac1d24002b059b000ac154c002b064d000ac1444002b054d000ac1de4002b0539000ac14f4002b0541000ac1514002b0549000ac153c002b0555000ac1564002b055d000ac1584002b0565000ac15a4002b056d000ac1a64002b0571000ac15d4002b0579000ac19bc002b0003000ac13cc002b06b3000ac1e0c002b057d000ac1604002b0065000ac13ec002b04fd000ac002c002b0507000ac001c002b0019000ac1434002b0517000ac12f4002b05c9000ac17d4002b0045000ac1424002b005f000ac009c002b0049000ac1484002b0199000ac005c002b070d000ac146c002b01c5000ac0014002b005b000ac01a4002b0219000ac012c002b0047000ac084c002b06cd000ac0054010f04cb0043c135c010f01e50043c13bc010f05130043c0f14010f05290043c19640da9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58b000bc1474002f0537000bc165c002f0097000bc14d4002f007302c740016008e00058022800160a1200058001800160a2e000582fa80016000e00058286800160b920005825e8001600220005833a800160a4a000582d7800160d6e000582d6800160e92000582cd800160aa600058326800160a22000582a6800160ef20005829c800160a7a) (ReplayFast.packedGroup 0 0xbc14cc002f))))
def a21 : List (Nat × Nat) := [(2,0xe300c105e02a014009303f81b809e028), (10,0x9a84cc0c105e02a012607f037013c050019), (11,0xde06c52ab14ac4ae20708e03681980a804982280c20280100074028011), (35,0xc105e02a012607f037013c050018), (47,0xe284001c00bc05c02a012609002e80a003a018), (52,0x16105b02a013c09304001fc0dc05e014008003a00e), (67,0x2d815009e04982000fe06e03081780b8050014008003a00e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s22 := by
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
  exact h22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)/2<995 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 15, outRef (64+i.val)/2<995 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<79) : outRef i/2<995 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<79 → wantedMask (newAt (0+i.val))=get4 s22 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<79 → wantedMask (newAt (64+i.val))=get4 s22 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<79 → wantedMask (newAt (128+i.val))=get4 s22 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<79 → wantedMask (newAt (192+i.val))=get4 s22 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<79 → wantedMask (newAt (256+i.val))=get4 s22 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<79 → wantedMask (newAt (320+i.val))=get4 s22 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<79 → wantedMask (newAt (384+i.val))=get4 s22 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<79 → wantedMask (newAt (448+i.val))=get4 s22 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<79 → wantedMask (newAt (512+i.val))=get4 s22 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<79 → wantedMask (newAt (576+i.val))=get4 s22 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<79 → wantedMask (newAt (640+i.val))=get4 s22 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<79 → wantedMask (newAt (704+i.val))=get4 s22 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<79 → wantedMask (newAt (768+i.val))=get4 s22 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<79 → wantedMask (newAt (832+i.val))=get4 s22 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<79 → wantedMask (newAt (896+i.val))=get4 s22 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 35, newAt (960+i.val)<79 → wantedMask (newAt (960+i.val))=get4 s22 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<995) : newAt i<79 → wantedMask (newAt i)=get4 s22 i := by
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
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h

end C6NextFresh
open Replay ReplayFast C6NextFresh
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
