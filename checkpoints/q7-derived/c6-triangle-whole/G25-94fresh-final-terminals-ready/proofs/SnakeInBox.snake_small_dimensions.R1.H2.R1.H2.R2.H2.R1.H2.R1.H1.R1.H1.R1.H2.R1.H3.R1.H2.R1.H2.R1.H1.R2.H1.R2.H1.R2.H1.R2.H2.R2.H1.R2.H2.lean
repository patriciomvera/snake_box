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


namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0xb606290b7051114407040b785141898625143d39d4df134b1c0c1700f5417605cd34a04803b804a812615181051508103150053f040934902503b5025c0960fc43f201e03eb01d83e70b8008f024011a02480af06901a101c00fb065018f063806b056414c052c0ec031c0b60194060 else (if page < 2 then 0x4d487271ca0a251cbc72c1ca8a421c347072b0070b284c71128647092b1070c2850b4e1c3cabf4ed53a314c48e414d88fb152d3b44e043d80f647fc0f783dc0ffc815206c2ef26102ea0bb4a110bb09824ec934e284017b05fc17e05f480904d08ef043c10d23b52c801480810b88519 else 0x18e8634342463918ccd0818e146714dcc6f149c52c149852914a052b14a8d8b32993ba4e1c3df4b442fb0bd0ca20bdcd030be4d3e0bccc9e0bd8cff51901800700d4006f13a6342813e059816b0590c273098c2432e0ca932800d20220c4630acc22514944550e541950253b64e91383)) else (if page < 5 then (if page < 4 then 0x36d146d517144f4f04ae42b8cade2b80adf368cacc2b38acb2b34acf364cd702878a203528a22288cd4d2638d0c264cd0f2648d0e38e0cae53954ce52e947750ad2d551a145751294204ef13aa4e2535835807371cfc73d1cec73935a8dbe34447161c4c71c1c547183504d4318d4637 else 0xb2c2ca3d20f3e3ce4fde3f6c1860620fdc3f3cfcb3f28fae3e6cfac3e84f9d3e70f413d0cbf02fc4bf22fd4e042fe0e0639d4bf32fd8bf939d8bfa3820e773aad51754594f151bd45e51454274f0cb7a2de4b9054554f051b945d4f093ae4e38b692d9cb662d90b653708b542d58b58) else (if page < 6 then 0x2d00b412d84b6046310482ac0ab42ac4ad528c8a354039009402100c456d00b2824a053f7cfe0442897d25e913b44f113744cd10f44407411d1100141bcff83fdcffb41ad0b13ff4ffc41b506c3fd909a3fe506942c90af1bd06f51bdcfd9186c61c188461d140050114345023ffc2cc else 0x48c91fe47f521f4878fc634dcd543578d503560d513fbcd5a3548d5c33f4cfc33ed1df3ee12103258f6347611e830ecc3947510c82fb0be62f94be42f8cc013014bfd2ffd0d13028c003010c082e04b852e10b8342dd0ba457d0b442f116142d518a42e115d42f516242d91a34200b43))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x4aa4ea83a9cea43a98ea53a38e8f46411924a6ce8739cce6d39c0e6f39b92af45a123b45b116745b523e48e923c454915848b12a4483528c482d2953804dfb37f8dfd37f10d9490126237390c2431d0c148e0dbc36dcdbb36e10a848a0d96365d07a41fd079481d019404901548891fb else 0x546d51a48bcd3a4738c154704bee467cb474614aba3b80ed83b3ceb53ab0e953968e4d38cce093764dc736a0d76332cb942934a24240081a1d8071f18ec52d0bf01c105b40da47111c5472128447251c7472928647312884ad11cd3b58ed53b50ed33b48ed14a0cecb3ac4ead46a51aa) else (if page < 10 then 0x56e16dd35e56d85b5d6d35b496ce5b356c35b096be5af56b95ae16b45acd6af5ab96aa5aa555f55788cc553d54e1d8d69b5a696965a556915a4168d5a3168a5a2552203a151e016951d00548bd22e88b622c48ab228488e221487a21a0859212083920a4772198458d11a82392fbcac2 else 0x363c4013630d8a0f44d8035ec3003634d7e35e801018c462d2dbc63018bcaea1484abe1480abc3a34b752bc83bd0f487f60f2caed0f34a5529407f800e03ca0f140320f0c07a01c406d01983b439e56fc57916f938d95dc5bd0e19575ce0b5bad6ea571d5c65b98dab56f96e136255b9)) else (if page < 13 then (if page < 12 then 0x44651184a590fe47951e443fd1e34a2d0e04a5d28e4a2903040bd02e40b4cb33b951ad428d14d428914c4685076465d074462107340cd1b246510fa40b1020407501c408cf7d3c80efb3610e153a28e392064c583880e1d1fd4c3130c0e0d38fc762155455436c055336b8dac100cc56 else 0x21344674078f693538e562d8cdc918b8adc357c0011cb50de2d3022f04a01250474988049c3d61cf85031414eb2426c506141c12f1fe86fa1be47381bd8ae21d8473c2df5164465904739b013557d0006453d51947082ff2b0c2ee32755185b256c74a492ba451921d487121b4a951f9) else (if page < 14 then 0x40ac89540a88c9409003b0b5071d3d00da122442e4147409811ac46c1460dd216145802858aaf216865f19808982ff085837007331c7889320f08aa40c48492e4c45911688c73f00f4a16300c440a03d75bc01753f1d0254098174155862c11a47210528fc221f46201c08e9e11a0fc1 else 0x1702224845c05e042605e451c04a451e0b5c517218416f146c09305b8ff31d1c628352084c219c8ca353c3bb40843b91c8901f04003dd14c07171c0445d03d412b06a462b2320fc3225c8a91c807060641032))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x17d5b6000c00500040a1024d0d6018402b021400b07dc1590124065013ce3a38b806b387002f003c07d00c405902bc0c501bcc48002404b02ac0bd28e806723608c4007c7a81dc80811720037009403916d05a8169836200643440c80023003400702e439f09b820004c001101d8013 else 0x25405101ec07301e4041815a0540074071813a04881080b380f811780680297f980577e19e807661d7675c80536d09a90023c0d1)
  (v >>> (14*(i%64))) &&& 16383
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x178028016c059017805e0168054008c05e00b005e0070030017803700fc05e0178026012805e011005c00bc05e0080031017805e0178058017805e0178012005005e017802700a805e00d804c0178013002805e0064055017800d017805e000000200a400900d0021002003c00f403b else (if page < 2 then 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e0178040017805e017805e0178024017805e017801e0178007017805e014005e009405e007c05e017805e017803a017805e017805e017805d00e405e010405e017805e01780350178016 else 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e0178032017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e013805e017805e017805e017805e017805e017805e)) else (if page < 5 then (if page < 4 then 0x17805e017805e00cc05e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e else 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e) else (if page < 6 then 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e else 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e001805e017805e017805e017805e017805e017805e017805e017805e else 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e) else (if page < 10 then 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e else 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e)) else (if page < 13 then (if page < 12 then 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e else 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e) else (if page < 14 then 0x17805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e else 0x5e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e017805e))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x208084032011c204101080760808403a011c202100e80660808403a019c2041010807e0808403e0118202100f80670808403e01d8202100f8076100f80740331f08ec7c2331f088c101f808403f1e04f00f804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d1d088c7013805c010007403401400647013805c01e008003a01a00a47013805c01e008003a01a00647013805c01e008003a0140065b01d807c037d807c03600bb603b00e806fb00e806c0176c03e01d00df601f00e806fe01d00d802e321118c026007002000c80580280088c02600b0038010006402c0148c02600b0038010006402c0088c02600b00380100064028008fc06e01f00bd701b807c02fb807c02e007ae03700c805f700c805c00fb807c03201782031010804620090028008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c00400110070023100880340137c09e01f007cf017807c01f3c03e00f003cf00f803c0173c05e011007cf00f804401f7807c02200fbc02200f003cd016807401b3403a011006da01d0088037a011006802ec812403200992019008802648064012007c8044012007,0xe560e280dfa0dcc0d9e0d700d420d140ce60cb80c8a0c5d0c470c310c1b0bed0b890b250ac10a5d0a4709e3097f091b08b70889085c082e080107d307a6077a07640700069c063805d405a70579054c051e04f104c40496043203ce036a030602d902ab027d024f022101f301c50198016b013d010f00e200b60088005a002c0000) else (if page < 2 then (0x50422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e004140060020008203e01e00c004140060020008203c01c00c00418208102080c7f80fc06e01ffc06e02f00fff01f80ec06ff80ec06e01ffc076037017ff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec06f3b08fcec23b3a03d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c80357607b01d80aeec07602b00dcdc23f3708ccd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601f00e006e02600b5b81dc06e017b703b80dc04f3005801c008003101700b0051c4082031008f102080c405b0406202d008f101880bc023c4082031017c101880bc0230406202f016cbc23f2f088c101f80c405f2e05700f806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801d880bc0560279602b00d803c01800b405400cda03101680afb01780ac017d80b405600bec05e02d015c9c20726053019805c028013808800db80bc04e007c2041010804708104042019,0xf2b0f150eb10e4d0de90d850d210cbd0c8e0c600c330c050bd80bab0b7d0b4f0b210af30ac50a970a690a3b0a0d09f709e1097d091908b5088608570841082b07c7076306ff069b0637060805d905750547051904eb04bd048f04610433041d040703d90375031102ad0249021c01b8018a015d0130010300ed0089005c002e0000) else (0x3e81840ba01dc205d0268077e81840ba04dfa05d02d8076e816c09a01dfa05d02d8137081740b601dad8506b40da03d01780b805b025006ab00d803c01800b205602a0123c8164092019f206102c806708164092019f205902a8067081640aa019f205902b8067081640ae019f206102c815f081640ae049ab847eae119ab03580ec05e02c015c08c016a9840f881840a2011c20510248047881840a2049c20510268047881840a204dc20510278047881840a204fa204f02480470814409e049a204f02680470814409e04da785069c06e02f014009e04a023003b3c0de04f007e781bc0a204fde051027803e9a11dfa06d02e8136980cc03601700a004d02500336813408a00dda05102680368813408a00dda0510268116e814409a045ba04d0258116d813c09a04bf206902c8127081640a2049b20490228026b812408e007ae04f024811f140ca04d022e28194092045a084ee82137a084d68212fa084b68211fa0847682119,0xb420b140ae60ab80a8a0a5c0a2e0a0009ea0986092208f408c60898086a083c080e07e007b20784076e075806f406de06b006820654062605f805ca059c056e0540051204e404ce046a043b040c03de03c8039a0336030802da02ac027e0250022201f401c60198016a013c010e00df00b0009a0084006e00580042002c00160000))) else (if page < 5 then (if page < 4 then (0x1fc0fa07b02dde42837909dde426f7908fde01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7903b81a40b3fc0ee05701bff03b819c06fe40ee05701bf903b819c06ffc0f207701bff03c81dc0afc40da069028ff037813c05ffc0de067017ff037819c09ffc0de06b017ff03881bc05ffc0e206f027fd036813405bf40da065026fd03881b405bf40e206d026fd03681ac05bf40da06b026fd03881b40d7e40e2069024d8c2bf630acd8c2a7630a2d8c26363081d842836109dd8426f61097d8423f6108ed8423361088d801c008003081780b80580285801c006102f01700b00500105801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500106102f81640a30206102f8176bc0de03f01800be05a02b013bf817c09e01fbe057027807ff81840be01fc205f027807f0817c0ae01fc205f02b813f0817c0b604ffa05d0268077e81740aa01d,0xc590c2b0c150bff0be90bd30b6f0b0b0aa70a4309df09b109830955092708f908cb089d086f0841081307e507b70789075b072d06ff06d106a306750647061905eb05d505bf05a90593057d05670551053b0525050f04f904e304cd04b7045303ef038b032702c3025f02310202019e01700142011400e600b8008a005c002e0000) else (0x6802c01400910470220021a00b005002441180880086882c4122089b1048823c1132208f04682277c19e09f047df82bc13e08fae04f024011e08a043003b3815c090047822810c00ecf057827c11f9e0af048823f3c13e091047d7827c12208fdd066827411b4209d04882373415a09d046e682b412208dcd04e824411b5a09d048823684132091044e48264122089810388184083020790308106040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81840830207f0388106040fe079020c081fc0f20718103f81f40830207f03e8186040fe07d038c081fc0fa079bf85f6fe179bf8586fe141bf84eefe137bf84befe11fbf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe07b03b80fefa179be8586fa141be84eefa11fbe8476fa119be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfa07b0368177e81ec0b603bfa07b03580eff81f40f603b,0xc530bfd0ba70b780b490b1a0aeb0abc0a660a1009e109b209830954092508f608c708980869083a080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a051b04ec04d604c004aa0494047e04680452043c03d8037403460330031a030402ee02d802c202ac024801e40180011c00b8008a005c002e0000)) else (if page < 6 then (0x3e81780bb05902a813403afa05f02ec1640aa04d00ebec17a0bb01ddf82f417603bff07b82fc16fec0be05c02dc1640a604b5f02e016e0b2053025806dec0be05c02dc16409601b7b02e016e0b2053025806d7e0b705380df001620ae05602a0120030f006002c415c0a804800c3c41820b1048f882c415a091c105882b4123e20b10578247c41820b1057e082c415e091ee05f02c015e0aa04700bbb817c0b0057829811c02eaf055829c11f620af053823ec415e0ab053f602f01600ad0550230059d80bc05682a814808c0165f82ec15e0abeb05d82bc157d60bb05682aeec15e0ad055df82dc15e0a7e705b82bc14fc00a104f027013009001070030014209e04e0240041c20c10508247841820a104cf08284132091c10508264123c20a104e82478414209d04cf0830414209fe1050827c123820a104f82478414209f04ce0828413e099a104f8264123c20a104f82768413e09d048d0827c13a099e106f828413f820bf050827ef814009f04d025811c01ede050027c134096047007b7817c09f04d025811c01ebf050827c11f780a004e826812808c00e6e028013a09a04a0230039b80bc050027413409400e6e02f013a09a04a0230039700a004c825812808800c6c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031820b10508247401600a00488238118010,0xfb60f600f0a0edb0eac0e7d0e270dd10d7b0d250cf60ca00c4a0c1b0bec0bbd0b8e0b5f0b300ada0a840a550a2609f709a1094b091c08ed08be088f0860083107db07850756072706f806c9069a066b063c060d05de05af05800551052204f304c404950466041003ba0364033502df0289023301dd0187013100db008500560000) else (0xf1070834419fe20d10678327841a20cf064f8834419e0cde1068833c19bdc0de068033c1940c60477703781a00cf065023809dde0cf047813fbc1be0cf027e7831c11e04fef067831c09f9e0cb047813fbc19e0cb047ef833c19604fd1067823c09fbe0d1067813fb01b80d0066832818804cec06e034019a0ca0460133b01b80d0066831011804ced06e833418b9a0cb0628237ac19e0cd065f403601a00c90630220091d20c90628227a41b20c9062f3833c1920c7e5066831408bca0c906281179419a0c9062c001820be05e02e01600a080030417c0bc05c02c00810006082f81780b80500102000c105f02f01600a00204001820be05c02c01400408003041780b805802800810106082840830106082c4083820b105081070417a0a1020c041820bd050c041820bf020e082fc142041c105f82c4083820bf05e81070017e0ba05b02b813c03efe06002fc1740b604f00fbf81800bf05d02b813c03efe06002fc16c0ae04f00fbfc17e0af04fff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb04fff82fc1760afbf05d82bc13ffe0bf05d82defc1760b704fdf82ec16e0afff06082fc13ffe0c105f82bf0417e0af04fff830417e0bbfa05f02f01760b2055026be817c0bc05d82c813403a,0xe880e590e2a0dfb0dcc0d9d0d470cf10cc20c930c640c350c060bd70ba80b790b4a0af40a9e0a480a1909ea09bb09650936090708d808a9087a084b07f4079d074606ef06980641061105e105b205830553052304f404c50496044003ea0394033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xff07e83ec1d70007c83d81e80e805c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c03dc1e40e606b02d80edfc0f707903981ac0b603b7c83dc1ce0b7ff07c83dc16ffe0f907b839ff01f00f507903901a80748003c41dc0ec07403400e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c2020ff07883bffc1de0cf057ff83bc1ce0cfff07783ac15fe20ef06782bffc1e20ef057ff83c41de0cff1077839c19fe20ef075833fc41da0cd056fe83c41da0adf107683ac19bfa0f107683afe41e20e9064fc83c41d20e5f1074839c193f20f1074839e000e106f03701b00d00307083781b80d806802800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060e106f8364143c20df06c8347841be0dd06cff03801be0da06b02780bdfe0df067827ffc1c20df04ff0837c19e09fff070837c19ff80e006e83681a80cc02e7003741b40d406602700b9f80e006e83681a809c02e7e03741b40d406602700b9c20dd0668277f41c20dd066f003641ac0d406402600b1f00d906b035019009802c7c8364192099f90708364133c20d90648267e41c20d9064f883841a2091e10688324123c20d10668247c41c20d1066f0834419a0c9,0xf9c0f6d0f160ebf0e690e120dbb0d650d0f0ce00cb10c820c2c0bd50b7f0b280ad10a7a0a4a0a1b09ec09bd098e095f0930090108d208a308740845081607e707b80789075a070306ad065605ff05a80579054a051b04c5049604670438040903b3035d030702b10282025301fd01a701780149011a00eb00bc008d005e002f0000) else (0xe70714381ba0dbf3c19dcf027714189c5022704181c10206ec175bb01d6dc16db701b404103fe07ffd03efd81efe40f3ee077ef037f681b7a40d3c2061df02fee8177640b3a2051cb025df80fec40635e02fab015d3809e840433e01f9d00ecc8066440231e00f8d006c48026020f10708306020f90708306020f90788306020f90788386020fd0788306020ff0708306020ff0788306020ff0788386020ff07c8306020ff07c8386020ff07c83c6020ff07e8306000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fd0107f83ec1bf0007e83e81e80ec05e01f3f81f80fb07903a81b407afc07d83c81d40da05d01ebfc1f60eb05dff83f41f60bb,0x93c0919090308ed08d708c108ab0895087f08690853083d0827081107fc07e707d207bd07a80793077e07690754073f072a0715070006eb06d606c106ac06970682066d06580643062e0619060405ef05da05aa057a054a051a04ea04ba048a045a042a03fa03ca039a034302ec0295023e01e701910161010a00b4005e002f0000)) else (if page < 10 then (0x6c43578957621ac65406a0153581a77571a6f4e1a274d1a1f4419d74319cf2f192f2e19272518df2418d71b188f1a188711183f1018370717ef0617e6fd179efc1796f31744453790b9e2298a0150028ba05bb111dce2dc888e22051008add169edc1696d3164ed21646c915fec815f6bf15aebe15a6b5155eb41556ab1504417050228015500a5620781810c006a54205810108004fe054024c0fc028fc054024c0f8028f8054024c0f0028a804981cc051e00a804981c0051c00a804981800519c0a80498138051980a80498130051900a80498120051800a80498100051740a804980e80516c0a804980d80515c0a804980b8051580a804980b005150093014008ea013c093014007aa01380930140072a01300930140062a012609001400433c18a0c102781140839e0bb05b813c076037,0x9970972095a0936091e090608ee08d608be08a6088e0876085e0846082e081607fe07e607ce07b6079e07860761073c071806f306ce06aa0692067a0662064a0632061a060205ea05d205ba05950571054c0528051004ec04b004740438040903cd03910355031902dd02a10265022901ed01b101820146010a00ce009200490000) else (0x7702f815ec815c02fdc0b2057be05902bdd02a8057a81740ab740b2055a901c80b405602a004ad815ed8156b81568806402a01300900450027d01e8077d0168077e810407b0407a01df407601df204101cc101c8067c80e406fc80dc03304072037f503ade80f6e40733403a00f00700320120053a8057a8096500af501cf2015ea033ec06e033a5012da025002d500e8056a806402b900a8017a01900ace017003ce00f003dc01e0079c01200793009ce40f20397563a1f4239689afa11cbe6a07501ab971c644cfcb0e333303980cdc60e062659901c8064e086f1e046efde06db12deee36c896f771b6e5a06d016b6d1b144afb60d8b2b03580adb18d62255,0x80307e207c107a0077f075e073d071c06d206be06aa0696063f061e05fe05dd05bc059c057b055a0539051904f804e304ce04b90462044e043a04270413040003ec03cc03b70397037603550336031702f702d702b802980283025f02470222020a01e601c101a901850160013c0124010c00e700c200aa00860061004900250000))) else (if page < 13 then (if page < 12 then (0x1de0e7053f4839c14fee0e9073f2831414bea0e5062f6839418bd20e5052f4839418bda0e9072f903a81cc0e405175839fac1cbce0e5f3049ed824f5c127aa093ea06d033819608a0257203501980c80628213f41820bdc105e82770417a0adbd05d8276f41760adc105e82efe4172099f906082e704172099f905c82dee416e099f405e02e01640a404a7a82f6f4173ca0ad052d9824e6c1272e09395049d1824e4c1172608793042fd03a8157e81d40cbf40f2075f606d035f7033809f7819c08fdc0de067ee069033ed03280976819408ba40ca045da069032f581aec407203501980c8022f605b00ddf02d806fd817c0b7740b601bf605d02ddf02e816fb815c02fdc0ae047,0x839081707f507d307b1078f076d074b0729070706cb06b606a1068c06770662064d063805ef05a6058405620540051e04fc04da04b8049604740452043003e703d203bd039b03860371035c03470332031d030802f302d202b10290026f024e022d020c01eb01ca01a9018801670152010800e700c600a500840063004200210000) else (0x2a01400930440104072028b805402801260880140063601700a004c824fa81b40cc065822a6a13301c40de04f9a84cc07f03881bf801b605d80ef6e17e07f02000fe07d037017b76140040018408203801b8077801b605b80df6e0cf027f1419a0c9dd850010004101c00dc041e40ef07483901560a2bf03f80fe07d03b017808203e01de7831415009f047813008a0280084700fa06101e008003a0140064001f40c205e02800f004001d00a0032f00f807602000f807402c0140065f00fa07a03a01c40c203c016c7013807d03080f004001d00a00323c05e01f008003e01a00b58010006102f01700a0020e105c026412c0940440062e013e09d04c8258110018fc07d83bc1be07adb83e815409f04edb828013a09904b0220031700a004e826412c08800c4b007803001680a804800c9701b807c03001780a804db7070827c134096047007b6e0de04f826812c08e00f5800c205e02e01600a0020ff06782f813e09a04b023803d7803c81d80e807102c00e2c407f03901bc0c804f01158010006102f01600a0020bf02000fe07a03b017807db705f82bf6e0bf05cef02f814009f04d025a000fd07883b819e0cd05801c36e0ac04001b008203c01c00bc05a00ceae27381008802400a00300139c0bd056f1036dc20de06e03601a00c1bf03f80fe07d03901c40cc06402f01680a803e01d80dc044012bf03f810007f03e81b80bc03b01bd0010007f030810407803701800478a04d024f383801b6ce865fce465df907a8397f41f20f5fb07582afec1d60cbef075832fb41d60cbfb07683afdc1ce0c7,0x122e11d811821146110a10cc108e105e0ffa0f960f660f430f200ec90e800e0f0d9f0d3b0cbe0c4f0beb0b7a0b230acc0a760a2009e409a7095108fb08a4084d07f6079f074806e5068e063705e005890566054304fa04960418040003b60393037d0334026801f70186016301400128011000ee00cc00aa00880066004400220000)) else (if page < 14 then (0x8003e41e20e106482e0160093fe07e030417c0a8050024c10007603a01b00b80288003e41e20d806803241700b0049e082dc1500930146282b01500a5049f141500930140016000c205c02c013407802000e8050023bc0d8a093030817c03f900a80498240113b68d5e09303c81840b3c5054024c0c205102780a38a0a804981840a2028008de01f00a804982000ec07402c00a00331804c016004001900b0023f81c00c105f02e015009f04980a0031f00e005c02a01400930140063e01c00cf054024c10007d03b017009e0280100067781b1412607f030817ef015a0a804981f40c205d0140072f80bc054028012609104682000fa07a01e00a0039b60bf03f80fe07d03b017807c03b017df02e016e0ae054024c06dfc0fc06082f815009301d00a38417c0a8049823805001ee105f02bc15009304880a003db1417c0a8050024c0fe05f01473030417c0bb05c02bc126041be05e02a815009301d00a3781abc4ae09303e81840bbf80e004001f40f407403081700b005001e0083781b1412607f02f807f8a0a804981540510007703a01c80c505802a012604101880bc0510007703a01c80cf06282c015009303800a2aa024fd817c0b8054024c06c028db81fc07f820af054028012604d0140063041600a8050024c09a02800c7141a20cf054024c122028c1057828013e0930476402a0130093044ee02f015009304600a0039c0054024c12206102c80a0032009e006d81fe0f907302dc1500938f01780b603e01d808003e016e847058f02a013c09302f00f805002000b003b7817c09f049824411fb707f83e414c093e605702a014e0938f02a013c09302f010405e028010005801dbb03d806e000f407882f0150093030817405001db805402801260900140062f01620a8050024c10206102080a00410007f83e419e0c505e02a012607c038011405001d0088037fc19e0a004f824c11d700a8050024c0c205902480a3f01c00ad050027412608d00e58010006102e013c09a02000fc001fe0f907a038016e09804981e3e41500a00498220050018be050027c12608e,0x17e0177c16d81667162b15ef15b2153514e914ad1461140a13b3133512de126111fe115a110e109e0ff90f7b0f250ec20e6c0e090da30d400cea0c910bfa0bae0b710ad90a4e0a3609e009bd095a08f708a00857081b07c5075406f0068c067405f605ad0570053404a90486040803b203350276022d01ca016701030092003c0000) else (0x6f03629558a5625710387142380da06482a012608a03080a004001d00a00478c03041780a8050024c0fe06e02780a3041780a804981fc0dc04f0140062d815009e04982000fe06e03081780b8050014008003a00ee284001c00bc05c02a012609002e80a003a018b082d815009e04982000fe06e02f00a004001d0074d426606082f015009303f81b809e02800cee030415009c04982000fe06e03081780b805001f00a00400140067083781a00c1054028013809302c80a0033c20c105e02a014009e049817807c0280100064023c00c105e02a014209304801fc0b204f0140080033820be05e02a012608103f8184080028a804f024c0fe05e02c00dc05002000c805001d820bc054024c12207f037013c050019a804f024c0bc03e01b80a004001900a00380115009e04981780b003e01b80a004001900a003b8419e0a004f824c123820bc054024c0fe06e02780a0043820a8049824005002100eef0362824c0fe05f027e782a014009303f80fc06e0288003d01820bc054028013209302000a3381820bc054024c0513509980fe06f027fc02d815009804982000ec05701f00e005002000a7f838418209f049c7013807b02d80f004001d00a5001820bc05882a012607f02080a0041b00c105002641271c04e017007802000e80500175607083041500a004c824c0bc05702300a002d3a05d02a012607a01f00f006402800d6f0362824c0be04f00ff142c00e0054024c0b805802780a004001fcd06082f01700a8050024c0c205d0140062d815009c04c024c08202800f80380171c06082a014209c04981340780280100068019820a804e024c05000fd806803041500a0049817409a02800ee082f015009d04980a37814009f049823b041500a004f824c0c205f0147e83b81a00c105802b415009303800a2800cf06082a014009f04982440c204101c00b4050020fd05e02a012603f01b80a003f558a5609300f804401fbc0d8e093,0x1637154214c21452139412fc125711cb10f310690fc50f210ea40e0d0d900cf90c620c190ba90b530b070aa40a2609dd099f08fb08bf085b07dd07a1073d06a5062705db055004c6044903b1036802eb02a202660203018600d4007100250000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<943 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5890 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank) i else 0x1000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000008000000000000000200000000000000000000000000000000000000000100000000000000004000200000001000008040000000002000000000000010120120000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5891 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5891 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5891 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5891 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5891 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5891 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5891 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5891 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5891 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5891 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5891 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5891 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5891 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5891 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 47, refAt (896+i.val)<5891 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<943) : refAt i<5891 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_7 : i<448
  · by_cases he0_3 : i<192
    · by_cases he0_1 : i<64
      · have h := seedPg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · by_cases he1_2 : i<128
        · have h := seedPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
        · have h := seedPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
    · by_cases he3_5 : i<320
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := seedPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
  · by_cases he7_11 : i<704
    · by_cases he7_9 : i<576
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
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
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h

theorem seedOk (f : Nat → Bool) (h : ∀ j<5891, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<943) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5891, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<943
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6690197c126c065f017d0197c049c065f02690197c1a04065f06af0197c0cbc0d7f0491035fc1afc0e4f032b0393c040c0e4f02810393c10cc00a106bf837c81afe08d606bf831081afe08ee06bf823a81afe069206bf839881afe090a06bf835881afe092606bf806f81afe0aaa06bf838781afe091206bf82b081afe0bca06bf82d981afe0e4e06bf807e81afe04fe06bf81a881afe015206bf835f81d1e0942074781e781d1e079a05ec8093c1224024f017d0093c14cc024f046b0093c1884024f04750093c124c024f048b0093c1d5c024f002d0093c049c0e8f005b03a3c01a400a10743836681d0e0e1e0743824481d0e00ee0743829981d0e0df20743824981d0e01be074382b081d0e0e620743838981d0e08d60743831081d0e08ea074383a181d1e090a0747835881d1e0e7a0747824581d1e0e8a074783a081d1e005a0747822781d1e02320747821881d1e00b60747824c81d1e00d20747808281d1e0cd20747839381d1e09360747813e81d1e0e2207478219801420e87045503a1c1b340e87070f03a1c12240e87007703a1c14cc0e87043903a1c1be40e87049303a1c037c0e87055503a1c15840e87073103a1c11ac0e87062103a1c16e40e8705b703a1c1d2c0e8703a503a1c1c340e87062d03a1c09b40e87032f03a1c12440e8700a703a1c1d0c0e8f049903a3c185c0e8f000503a3c126c0e8f037703a3c1d340e8f03b703a3c00e40e8f039703a3c04040e8f04a703a3c08f401f906cd838781b36091206cd803b81b360a6606cd821c81b360df206cd824981b3601be06cd82aa81b360ac206cd839881b3609a206cd82d981b36091a06cd826581b360d7606cd825b81b36097606cd825f81b36098606cd826381b36099a06cd826981b3609ae06cd826d81b3609be06cd827181b3609ce06cd827581b360c2206cd827781b3609e606cd827b81b360bbe06cd823581b360c4206cd836081b3609f606cd827f81b360bca06cd825181b360a4e06cd831381b360a4a06cd835181b360a2606cd822981b360d8606cd836e81b360d9a0747824581d1e093e0747819781d1e060e0747839e81d1e09220747824281d1e014e074783a181d1e09320747830b81d1e000a0747824d81d1e06ee074783a681d1e076e0747801c81d1e072e0747808081d1e094e0747811e803f20e87049f03a1c12240e87007703a1c14cc0e87056103a1c19a40e87037b03a1c126c0e8703b503a1c0edc0e87000d03a1c0e2c0e87045103a1c12940e87005103a1c09040e870103007e40e7e093e039f824480e7e0a66039f821c80e7e0df2039f823580e7e0c42039f837480e7e073e0743833481d0e0932074380b381d0e000a0743831a81d0e034e003881cfc1be4073f046b01cfc1884073f049f01cfc1ba4073f048901cfc178c073f05df01cfc126c073f017d01cfc0034073f039f03a741cee0912073b803b81cee0a66073b821c81cee0e26073b82d981cee091a073b826581cee09a2073b82ef81cee0df2073b823581cee0c42073b836081cee09f6073b82f281cee0946073b829381cee0c4e073b829281cee0d46073b828981cee0e02073b828081cee09f2073b827a81cee09e2073b830981cee09da073b827481cee09ca073b827081cee09ba073b826c81cee09aa073b826781cee0992073b826281cee0982073b825e81cee0972073b82d681cee0dea073b825581cee095a073b824981cee0b62073b82d781cee057a073b815881cee090a073b824581cee0e82073b838b81cee0002073b825981cee095e073b825a812c200af05e5002bc128c00af0527002bc189c00af0525002bc148400af0759002bc015c0e77051b039dc14740e77052303a84015e0eb2005783a18015e090a005783878015e0912005782998015e0e76005782f28015e0946005782938015e0c4e005782928015e0d46005782898015e09a2005782d98015e091a005782658015e0d760057825b8015e09760057825f8015e0986005782638015e099a005782698015e09ae0057826d8015e09be005782718015e09ce005782758015e0c22005782778015e09e60057827b8015e0bbe0057837c8015e08d6005783108015e0d820057827d8015e09fe0057839b8015e0e26005783808015e0a020057827c8015e09ea005782788015e0c26005782768015e09d2005782728015e09c20057826e8015e09b20057826a8015e099e005782648015e098a005782608015e097a0057825c8015e0a0a005782d68015e0dea005782558015e095a0057823b8015e08ea005782498015e0bc6005782d88015e0b5e005783ad8015e053a005781588015e0916005783a28015e01de005780168015e0e820057802d8015e0232005780008015e00d20057824c8015e095e005783348015e0692005782588015e09360057825a8015e0226005780068015e09660057828a8015e00860057828b8015e00ae0747828881d1e02ee0747828681422053b0485014ec1be4053b0493014ec155c053b070f014ec1224053b0533014ec10e4053b05e5014ec128c053b0527014ec189c053b0525014ec1a8c053b0513014ec1344053b05b3014ec1234053b04cb014ec1aec053b04b7014ec12ec053b04bf014ec130c053b04c7014ec1334053b04d3014ec135c053b04db014ec137c053b04e3014ec139c053b04eb014ec1844053b04ef014ec13cc053b04f7014ec177c053b046b014ec1884053b06c1014ec13ec053b04ff014ec1cdc053b0475014ec11dc053b0731014ec120c053b0701014ec1404053b04f9014ec13d4053b04f1014ec184c053b04ed014ec13a4053b04e5014ec1384053b04dd014ec1364053b04d5014ec133c053b04c9014ec1314053b04c1014ec12f4053b04b9014ec16b4053b06f5014ec12ac053b04ad014ec178c053b05e1014ec16c4053b05af014ec127c053b02c1014ec1d24053b06eb014ec0a740e8f074703aec18d40ebb01a703aec06a40ebb003903aec00f40ebb000503aec00040ebb003103aec12640ebb04af03aec1d740a05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x127802b8049e08f20127830a8049e08e2012783878049e09a2012782d98049e091a012782658049e0d760127825b8049e09760127825f8049e0986012782638049e099a012782698049e09ae0127826d8049e09be012782718049e09ce012782758049e0c22012782778049e09e60127827b8049e0bbe012783108049e0d820127827d8049e09fe012782f28049e0946012782938049e0c4e012782928049e0d46012782898049e065e0127809380e7e0d86039f836e80e7e0916039f81588127a024f04890093c01dc024f05330093c1be4024f04930093c037c024f05550093c1584024f07130093c11ac024f06210093c1cec024f049f0093c0914024f039f0093c1214024f02ad0093c1d14024f0127035fc059c0d7f049b035fc19a40931032f837c80cbe08d6032f802b80cbe08f2032f830a80cbe08e2032f838780cbe0912032f803b80cbe0a66032f821c80cbe0926032f806f80cbe0aaa032f839880cbe0e26032f831080cbe08ee032f823a80cbe0d9a032f83a180cbe093e032f812280cbe073e032f824280cbe0d62032f819781afe093206bf835681afe0c2e06bf80b381afe0e7e06bf833081afe0d0206bf8195809fa065f07310197c1be4065f046b0197c1884065f070f0197c124c065f00570197c11e4065f06150197c11c4065f05550197c037c065f04890197c01dc065f06cd0197c1d0c065f049f0197c0914065f039f0197c1214065f06b10197c14cc065f05610197c1c4c065f) (ReplayFast.packedGroup 0 0x127837c8049e08d6))))
def a0 : List (Nat × Nat) := [(43,0x6082f015009303f81b809e028), (147,0x6082f015009303f81b8050019), (334,0x7003041780a8050824c12007f02780a0040019), (929,0x1c20c105e02a014009303f8104050019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6110061c13bc018704f30061c13dc018705df0061c1884018706c10061c13ec018704ff0061c1c74018704790061c1854018704710061c03740187070f0061c12240187006d0061c1554018706f10061c127c018704250061c114c018707310061c1c4c018704770061c11d4018705bb0061c16dc018705b50061c00d4018705790061c15fc018700c30145c121c051705c90145c0aec051706510145c1c94051706930145c095c0517038f0145c1ac4051704990145c1294051703b70145c185c0517049b0145c0d2c051703970145c129c051705a70145c092c051703e90145c07cc051705c30145c07dc051706f70145c0184051702e30145c0114051703450145c0c14092900c382bf8030e0af200c382548030e032a00c382458030e0df200c382498030e006a00c382358030e0bca00c382518030e0a4e00c383138030e0a4a00c383518030e0a2600c382688030e0b6600c382468030e099600c3835d8030e096e00c3825d8030e097e00c382618030e098e00c382668030e09a600c3826b8030e09b600c3826f8030e09c600c382738030e09d600c383088030e09de00c382798030e09ee00c382ef8030e0c4200c383608030e09f600c3827f8030e0e3a00c3823c8030e0c2a00c382388030e01ba00c383878030e091200c380368030e0aaa00c383788030e093e00c382128030e08a600c383988030e0e2600c383808030e0a0200c3827c8030e09ea00c382788030e0c2600c382768030e09d200c382728030e09c200c3826e8030e09b200c3826a8030e099e00c382648030e098a00c382608030e097a00c3825c8030e0b5a00c3837a8030e095600c382568030e08ee00c382dd8030e0b7200c382d88030e0b5e00c3821c8030e0a6600c3801e8030e0e2e00c380338030e0186028b825980a2e00c2028b805d80a2e0172028b825a80a2e008a028b82a080a2e0962028b824a80a2e095e028b818280a2e010a028b836480a2e0602028b824880a2e0802028b816380a2e07b6028b825380a2e0dee028b820780a2e0516032f82e580cbe094a032f812581cb2051703050145c1794051705df0145c16ec051705b50145c1b2c051705c30145c179c051703eb01f44065609a2019582d980656091a01958265806560d760195825b8065609760195825f8065609860195826380656099a019582698065609ae0195826d8065609be019582718065609ce01958275806560c22019582778065609e60195827b806560bbe0195837c8065608d601958310806560d820195827d8065609fe019582f280656094601958293806560c4e01958292806560d4601958289806560bc6019582f0806560e560195824f80656032a028b823880a2e0c2a028b823c80a2e030e028b80c280a2e0a06028b828480a2e0a1e050680cac1be4032b049300cac114c032b05b700cac16e4032b030b00cac18b4032b02a900cac121c032b055700cac1c3c032b048900cac14cc032b046b00cac1884032b072b00cac127c032b073100cac10f4032b063b00cac09a4032b048500cac1ba4032b026d00cac1244032b043f00cac1c4c032b047700cac11d4032b056100cac0ce4032b00db00cac029c032b012700cac0164032b00ff00cac03f4032b01950145c094c051702550145c0944051700510145c1a3c0949012782428049e0046012780128049e000a012780068049e0932012783348126a00af0731002bc134400af05b3002bc123400af04cb002bc1aec00af04b7002bc12ec00af04bf002bc130c00af04c7002bc133400af04d3002bc135c00af04db002bc137c00af04e3002bc139c00af04eb002bc184400af04ef002bc13cc00af04f7002bc177c00af06f9002bc11ac00af0621002bc1b0400af04fb002bc13fc00af05e5002bc128c00af0527002bc189c00af0525002bc1a8c00af0513002bc049c00af0487002bc172400af032f002bc1a4c00af00570145c1b0c051706dd0145c122c0517073d024f4015e0df2005782358015e0c42005780938015e090e005782e48015e065e005783498015e0b6e005782da8015e05160057812b8015e09320057830b8015e0936005783988015e0d620057821b8015e0e4a005782278015e09260057802b80e7e08f2039f830a80e7e08e2039f82aa80e7e08ca039f838780e7e0912039f823b80e7e08ea039f81cf819860e7a0661833081afe093e06bf837181afe00fa06bf812281afe0e3206bf819581afe033e06bf814081afe036606bf812f81afe0e0e048e81cfc049c073f048701cfc0cbc073f072501cfc1be4073f049301cfc11ac073f005701cfc11e4073f061501cfc11c4073f00df01cfc1194073f070f01cfc1c4c073f048901cfc1884073f06f501cfc1b04073f048d01cfc128c073f052901cfc122c073f006d01cfc0e7c0d7f049f035fc0e3c0d7f04a5035fc09040d7f01e1035fc088c0d7f0227035fc1a840d7f005d035fc00d40d7f0033035fc011c0d7f0043035fc18940d7f015302b840e7e0df2039f823580e7e00ae039f823c80e7e0c2a039f823880e7e0e1e039f824480e7e0916039f803680e7e0c42039f809380e7e090e039f82e480e7e065e039f834980e7e0b6e039f82da80e7e0516039f812b80e7e0932039f830b80e7e0936039f839280e7e089e039f838980e7e08aa039f812280e7e0e32039f83a98067a065f01270197c121c065f05c90197c1be4065f046b0197c015c065f04790197c1854065f04710197c1c3c065f07130197c1224065f04d10197c16cc065f048d0197c132c065f06bb0197c12dc065f04bb0197c12fc065f04c30197c131c065f04cd0197c134c065f04d70197c136c065f04df0197c138c065f04e70197c13ac065f06110197c13bc065f04f30197c13dc065f05df0197c1884065f06c10197c13ec065f04ff0197c1794065f04a30197c149c065f06270197c1494065f06a30197c144c065f043f0197c0ce4065f02a90197c0aec065f02b70197c122c065f049f0197c1214065f07550197c1b0c065f02450197c1ba40ead) (ReplayFast.packedGroup 3 0x4470145c121c051702bb01a2403460e1e00d18244803460ac200d1824f80346084a00d18398803460df200d18235803460c4200d1824980346065a00d1818280346065600d1824a803460a7e00d1838f8034601a2028b810c80a2e00aa028b82a580a2e0a66028b834980a2e0d66028b835880a2e0936028b81db80a2e072e028b825380a2e0496020e8061c1be4018704930061c12a4018701950061c122c0187046b0061c1794018704a30061c149c018706270061c1494018706a30061c144c018704d10061c16cc0187048d0061c132c018706bb0061c12dc018704bb0061c12fc018704c30061c131c018704cd0061c134c018704d70061c136c018704df0061c138c018704e70061c13ac0187))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x32f837c80cbe08d6032f831080cbe0b6e032f82da80cbe090e032f815d80cbe0ca2032f81a280cbe0d26032f812b80cbe04f6032f824c80cbe076e032f830b80cbe072e049a8145c1be4051704930145c15540517070f0145c1224051705610145c129c051705a70145c092c0517020f0145c08540517021b0145c0154051700fd0145c14cc0517) (ReplayFast.packedGroup 0 0xcbe093e))))
def a1 : List (Nat × Nat) := [(43,0x3041780a804981fc0dc028), (97,0x6082f015009303f017c0ae028), (104,0xff06f030417e0bc05c02a012607a03c81800b804101f00a004001a), (147,0xe284401500930480140060028010007403200e), (202,0x7f83041780a804f824c0be028), (325,0x10007e03841820be05e02e015009303d01e40b804101f00a004001a), (407,0x8003f41bc0c105f02f01700a80498180050018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f83898023e0912008f82d98023e091a008f82658023e09a2008f82ef8023e0df2008f82358023e0c42008f83608023e09f6008f82f28023e0946008f82938023e0c4e008f82928023e0d46008f82898023e0e02008f82808023e09f2008f827a8023e09e2008f83098023e09da008f82748023e09ca008f82708023e09ba008f826c8023e09aa008f82678023e0992008f82628023e0982008f825e8023e0972008f82d68023e0dea008f82558023e095a008f82498023e0b72008f82db8023e0b62008f82d78023e01a2008f803b8023e0172008f82458023e0616008f83958023e0c5a008f814b8023e093e008f81568023e04da008f82428023e0922008f83748023e01b6008f80538023e024e008f80508023e0136008f804c8023e0886008f80428023e0d92008f82578023e011e0159825880566096a04b2805cc122401730077005cc14cc01730439005cc124c01730555005cc1584017305b3005cc1234017304cb005cc1344017305df005cc11ac01730621005cc1b04017304fb005cc1794017304a3005cc149c01730627005cc1494017306a3005cc144c01730701005cc1404017304f9005cc13d4017304f1005cc184c017304ed005cc13a4017304e5005cc1384017304dd005cc1364017304d5005cc133c017304c9005cc1314017304c1005cc12f4017304b9005cc16b4017306f5005cc12ac017304ad005cc1aec017304b7005cc12ec017304bf005cc130c017304c7005cc1334017304d3005cc135c017304db005cc137c017304e3005cc139c017304eb005cc1844017304ef005cc13cc017304f7005cc13fc01730475005cc178c017305e1005cc16c4017305af005cc10f4017300dd005cc00b401730717005cc1cfc01730741005cc016c017304b3005cc0464017300c5005cc12d401730499005cc12c401730669005cc12bc0173049b005cc14ac017300b900acc15ec02b3050300acc141c02b3050f00acc142402b3004700acc05dc073d00d18254803460e1e00d18244803460df200d1824980346090e00d1808b80346091600d1806e8034600da00d0808bc16e4022f05b7008bc0c2c022f02a9031640346090e00d182e480346018600d18254803460e1e00d1838980346091200d182d980346091a00d182658034609a200d182ef803460df200d18235803460c4200d183608034609f600d182f280346094600d18293803460c4e00d18292803460d4600d18289803460e0200d182808034609f200d1827a8034609e200d183098034609da00d182748034609ca00d182708034609ba00d1826c8034609aa00d1826780346099200d1826280346098200d1825e80346097200d182d6803460dea00d1825580346095a00d1835d80346096e00d1825d80346097e00d1826180346098e00d182668034609a600d1826b8034609b600d1826f8034609c600d182738034609d600d183088034609de00d182798034609ee00d1827f80346092600d182f1803460bc200d182dd803460b7200d182db803460b6a00d182d8803460b5e00d1821e8034601a2011780228045e008e011780218045e092a011782848045e0966011781828045e0602011782878045e096a011782308045e0802011782838045e0962011782538045e0a06011782578045e006a0117802d8045e018a011780ac8045e03560117810b8045e03ee0117824f8045e0576011783288045e0e42011783498045e04ae0117808b8126203ef055500fbc158403ef045500fbc094403ef017f00fbc067c03ef020f00fbc15ec03ef0541005d40346087a00d18243803460b9200d1806180346095200d18387803460e2600d18244803460df200d18235803460c4200d1802e8034600d200d180d58034603ee00d180688095608aa025580ca8095602fe025580be80956094e0255824d8095608320255838c80956056e075480cac1154032b048700cac1724032b070f00cac1224032b056100cac030c032b04a900cac1cc4032b06f900cac11ac032b062100cac014c032b0195012ac129404ab041f012ac0954051704850145c0adc0517067d0145c1c94051702570145c113c051704990145c06840517019f0145c185c0517014d0145c1a44051702510145c126c051704a10145c129c051703d103154095608ee0255823a809560dd2025583298095604aa028b812881a3a032b045500cac121c032b05c900cac1be4032b046b00cac1884032b045f00cac094c032b06e100cac0674032b02b700cac1ba4090900d18243803460b9200d1837c80346092600d182aa803460e1e00d18244803460ac200d183988034608d600d183108034608ee00d1823a803460bca00d182ef803460b7600d182db803460b6a00d1824f80346084a00d1815d803460ca200d18349803460e4a00d1812b803460d6200d1822780346071e00d1824c80346076e00d18252803460c2e00d1822880346093600d1802a80346069600d181cb8034606b200d182a58034607d200d18253803460b8600d18125803460dee00d180f68034605c600d1822b80346038200d181ef81282018704a90061c1c3c018707130061c1224018704d10061c16cc0187048d0061c132c018706bb0061c12dc018704bb0061c12fc018704c30061c131c018704cd0061c134c018704d70061c136c018704df0061c138c018704e70061c13ac018706110061c13bc018704f30061c13dc018705df0061c1be40187046b0061c1884018706c10061c13ec018704ff0061c124c018705e50061c128c018705270061c189c018705250061c1a8c018705130061c178c018705e10061c114c018701950061c122c0187071d0061c1bc4018704790061c127c018706150061c11c4018705610061c01b4018700dd0061c030c01a305030068c141c01a3050f0068c142401a300470068c161401a3058b0068c0e7c01a304870068c0aec01a307250068c03440517038f025240346090e00d182e480346093e00d182128034601a2028b819780a2a073f053301cfc00b4073f005501cfc01a400c1) (ReplayFast.packedGroup 4 0x8f82928023e0d46008f82898023e0e02008f82808023e09f2008f827a8023e09e2008f83098023e09da008f82748023e09ca008f82708023e09ba008f826c8023e09aa008f82678023e0992008f82628023e0982008f825e8023e0972008f82d68023e0dea008f82558023e095a008f82498023e0b62008f82d78023e011e00c581d480316074600c5824580316093e00c580368031601ba00c5805c80316090e00c582e480316014200c5825780316096200c5825a80316096600c580218031600ba00c5803480316035600c580ca8031602fe00c580be80316094e00c5824d80316083200c5838c80316056e07548050c1be40143070f0050c1c4c014300c30050c122c014300b90050c124c014300dd0050c12240143006d0050c127c014305550050c1584014304a90050c16ec014305b90050c00cc0143005b0050c0314014302170050c028401e300bf0078c150401e3053f0078c125401e303050078c0c0401e304610078c100401e304a70078c094401e3017f010740286090e00a182e480286018600a18254802860df200a1824980286010a00a1829580286092200a1818480286014200f18349803c60dc200f1816e803c6083e03448050c06ac014300650050c121c014305c90050c127c0143070f0050c1c4c014304890050c1be40143046b0050c1884014302b70050c0ce4014304850050c1d54014306e90050c194c014300f100114023e00ae008f80618023e0952008f83988023e0e1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8f83898023e0912008f82d98023e091a008f82658023e09a2008f82ef8023e0df2008f82358023e0c42008f83608023e09f6008f82f28023e0946008f82938023e0c4e) (ReplayFast.packedGroup 0 0x23e00ae008f80618023e0952008f83988023e0e1e))))
def a2 : List (Nat × Nat) := [(71,0x3041780a804981b8082028), (80,0x1c00c105e02a013c09303f0104050007), (92,0x16c0a804e024c0bc041014007c03200e), (97,0x3041780a804981f80be028), (104,0xde06082f015009303f0104050018), (139,0x1fe0de060827c132093), (202,0x2c011c06082f015009303f01840b80410140080034018), (463,0x4f02700b803e01e00dc04001f00e806803200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7330123c0cec048f027b0123c095c048f038f0123c154c048f05f70123c0edc048f05db0123c0e5c07d101778078805de087a0177802b805de018601778254805de0e6201778387805de0e2601778244805de0df201778235805de0c420177823a805de0926017782f1805de0bbe017782dd805de0b7201778299805de00d601778016805de02ee024781098091e0e7e024783a08091e089e0247808c8091e0932024783348091e06f60247824d8091e0c3e024783a68091e08a20247815e8091e0736024782428091e001a0247832d8091e092a024781828091e080203008109c12a4042704250109c1be4042704930109c00b40427070f0109c12240427006b0109c14cc042707310109c11ac042706210109c11dc042705e50109c16ec042705b90109c16d4042705b30109c1124042700ed0109c1c14042700e90109c1b24042704910109c129c042704950109c0b2c042703db0109c0b1c042705670109c0c040427040f0109c123c042706f70109c1184042702130123c172c048f03eb0123c170c048f05f702f64084e08ba021382538084e0df2021382498084e0aae0213821c8084e08d6021383108084e08ea021382f28084e0bc2021382528084e07e6021382d38084e0bce021382fd8084e0c020213810b8084e048e021380e58084e04220213810980956007e0255801e8095608620255808c80956089e0255824c8095606f60352810bc1be4042f046b010bc1884042f0477010bc1284042f02df035e405de0df201778249805de005a01778387805de091201778035805de08720177821e805de08d601778047805de08e20177830a805de08f20177802b805de095201778310805de0b76017782dc805de093e01778375805de02ee021782248085e0e0a021780748085e094e0217824a8085e0ace021780bf8085e0602021782308085e03ee021782528085e02d2021782d38085e049206c480fbc172c03ef041f00ac405de0df201778235805de011e01778238805de0c2a0177823c805de0c420177824f805de0dd601778387805de091201778299805de08720177802b805de018601778254805de0e2601778249805de0d420177839f805de0e8201778032805de02d201778354805de094a01778160805de024e017782e5805de083e0177822380cea01e3043d0078c015c01e300c30078c12a401e307310078c1c3c01e307130078c122401e304d10078c16cc01e3048d0078c132c01e306bb0078c12dc01e304bb0078c12fc01e304c30078c131c01e304cd0078c134c01e304d70078c136c01e304df0078c138c01e304e70078c13ac01e306110078c13bc01e304f30078c13dc01e305df0078c1be401e3046b0078c188401e306c10078c13ec01e304ff0078c124c01e305e50078c128c01e305270078c189c01e305250078c1a8c01e305130078c178c01e305e10078c0e8c01e3049f0078c01bc01e300f100bbc14cc02ef017700fbc05cc03ef017f00fbc142403ef04a700fbc143c03ef070500fbc141c03ef073f00fbc057c0a050177837c805de092601778078805de005a01778387805de091201778299805de087201778235805de011e01778238805de0c2a0177823c805de0c4201778398805de00ae01778254805de07460177824f805de0dd601778037805de087a01778061805de0e26017780bb807de0d4201f7839f807de0e8201f78032807de035601f780b4807de0d5201f78329807de094a01f78160807de024e01f78233807de0b9601f7822380cea02ef00f100bbc10e402ef06f900bbc11ac02ef008f00bbc11c402ef061500bbc11e402ef062100bbc1cc402ef005700bbc12a402ef03a300bbc127c02ef06eb00bbc1c3c02ef048900bbc01bc02ef043d00bbc124c02ef05bb00bbc16e402ef044900bbc1c1402ef00e900bbc129c02ef049500bbc159c02ef030100bbc118402ef040b00bbc056402ef05cb00bbc129402ef016900bbc169c02ef02490362405660682015981a180566050602c08078c1be401e3046b0078c023c01e304710078c185401e304790078c188401e307310078c015c01e304a90078c0e8c01e3049f0078c1bac01e3070f0078c122401e3006f0078c030c01e304770078c124c01e305bb0078c16e401e305b50078c121c01e305c90078c031401e300090078c112401e300ed0078c1c1401e300e90078c1b2401e304910078c129c01e304950078c0b1c01e305670078c0c0401e3048f0078c1bdc01e304610078c102c01e305c30078c0d0c01e305530078c0b7c01e304a10078c093401e306590078c08740339000980788002609120009824f8002600de0009821e800260e26000982d980026091a000982658002609a2000982ef800260df200098235800260c42000983608002609f6000982f280026094600098293800260c4e00098292800260d4600098289800260e02000982808002609f20009827a8002609e2000983098002609da000982748002609ca000982708002609ba0009826c8002609aa00098267800260992000982628002609820009825e800260972000982d6800260dea0009825580026095a00098249800260b62000982d7800260012015983508056609660159801980566096a01598258812ba01e304870078c172401e306f90078c11ac01e306210078c127c01e306eb0078c122401e3006f0078c1c4c01e305b70078c16d401e300650078c06ac01e3071b0078c113c01e307250078c0a1401e302b70078c10c401e306ef0078c121401e300290078c19a401e3000d024d40026090e000982e4800260df200098235800260c420009824f800260dd6000982448002600de0009821e800260e26000982db800260b6a000980218002600ba000980328002603560009838d80026089e0009839280026050a0009815b8002608620009824280026001200288062c121c018b05c90062c127c018b070f0062c1224018b06f90062c11ac018b06210062c05fc018b017d0062c129c018b049b0062c1064018b07190062c0adc0ea9) (ReplayFast.packedGroup 4 0x2ef005700bbc12a402ef00f100bbc122c02ef030b00bbc1cc402ef06f900bbc11ac02ef008f00bbc11c402ef061500bbc11e402ef05b900bbc16dc02ef03a900bbc0a5c02ef037100bbc104402ef040f00bbc1cac02ef05e300bbc1c3c02ef05df00bbc122402ef049f00bbc129c02ef017f00bbc0e7402ef056700bbc18b402ef02ad00bbc121402ef011700bbc121c02ef053300bbc188402ef06eb00bbc0da402ef036300bbc10fc02ef071300bbc179402ef05b300bbc172c02ef03eb00bbc0d0c02ef05ed00bbc111c02ef060300bbc049c02ef005900bbc195c02ef043300bbc003402ef035d024d403c60df200f18235803c6011e00f18238803c60c2a00f1823c803c600ae00f18061803c6095200f18398803c60e1e00f18310803c608ee00f18249803c60bca00f182ef803c60b7600f182da803c60b6600f18078805de02ee024782438091e0b920247812380956018a0255800480956089202558076809560e0a02558074809560d920255824880956092a025581658095607b602558163809560dee025582e1809560aa6025582fb8095607d2025582f680956083e025581f58103a048f01770123c121c048f05c90123c03c4048f008f0123c015c048f04a90123c1be4048f046b0123c1884048f04770123c1794048f05df0123c16dc048f05b50123c16b4048f04550123c1094048f02bb0123c1944048f06930123c1c94048f))
def a3 : List (Nat × Nat) := [(4,0x70030415009c04981780b804f01f00a003e018), (98,0xff07003041780a80498174050018), (120,0x3041780a804981b805001f), (172,0x4001c00c105f02f017009e04e0260080020), (187,0x2000fc07c83901820bc054024c0dc028), (251,0x3fc1f20e006082f817809e04e0260080020), (265,0x3841bc0c105e02a012607e01f80a003e019), (267,0x4001dc0e8072033c1820af054024c0e0028)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59005ec122c017b00b9005ec159c017b0439005ec1344017b05b3005ec1234017b04cb005ec1aec017b04b7005ec12ec017b04bf005ec130c017b04c7005ec1334017b04d3005ec135c017b04db005ec137c017b04e3005ec139c017b04eb005ec1844017b04ef005ec13cc017b04f7005ec177c017b046b005ec1884017b06c1005ec13ec017b04ff005ec124c017b05e5005ec128c017b0527005ec189c017b0525005ec1a8c017b0513005ec178c017b05e1005ec057c017b0169005ec140c017b04a5005ec141c017b01f7005ec143c017b0449005ec1424017b004701cf401660e1e0059824480166012a0059804780166094e005982b3801660df200598249801660aae005982998016608ca00598061801660e62005983898016608d600598310801660b72005982db80166075200598185801660e560059831680166093e005981568016602fe00598242801660dd2005980108016602ce005980b480166093200598252801660cd2005982e580166083e0059824d80166001a0059832e8016600a2005981288016600b200bd81a1802f6088e01268055c118401570403006540086093e00218242800860dd2002182448008602fe002182b3800860a660021821c800860342002180d280086034e002180d480086024e0021801c8008600420656804ac01ac012b0079004ac122c012b072b024f4023e0156008f820c8023e08ca008f80618023e00ae008f822d8023e0e62008f83878023e0e26008f82448023e0df2008f82358023e0c42008f82498023e0b72008f82db8023e011e00958073802560916009581d480256061600958395802560c5a0095814b80256081e0095820880256093e009581568025604da0095822e8025608c2009582008025607fe009582428025609220095805e802560dd20095804a8068201cf04890073c157c01cf043d0073c1c1401cf004501cf402ae0b7600ab82dc802ae092a00ab8182802ae080203008047c1c3c011f04890047c14cc011f04650047c030c011f07310047c1c4c011f06f90047c11ac011f06210047c11d4011f04930047c1144011f008f0055c127c015703a30055c1cac0157048b0055c1c140157073f0055c1d040157044f0055c04640157061f0055c0dec0931008f820c8023e0df2008f82498023e0aae008f83878023e0912008f82998023e0872008f82328023e0186008f802b8023e08b6008f83988023e09a2008f82d98023e091a008f82658023e0d76008f825b8023e0976008f825f8023e0986008f82638023e099a008f82698023e09ae008f826d8023e09be008f82718023e09ce008f82758023e0c22008f82778023e09e6008f827b8023e0bbe008f82358023e0c42008f83608023e09f6008f827f8023e0a0a008f823b8023e08ea008f82f28023e0946008f82938023e0c4e008f82928023e0d46008f82898023e0a42008f82f18023e0bc2008f822a8023e02e6008f80be8023e0a12008f824d8023e0a1e008f82868023e0cd2008f81a58023e0a0e008f82888023e0932008f82818023e0222008f80b38023e0062008f828a8023e072a008f801e8023e0a2e008f80ab8023e034e008f828e8023e011e00ab831a802ae0dd200ab80a6802ae090a00ab8250802ae05ce062a8047c1064011f06f90047c124c011f046b0047c1784011f008f0055c02ac01cf02530073c079401cf04710073c055401cf06150073c045408f100ab8252802ae0b9600ab830680fea011f05e10047c1174011f01550047c0454011f05a10047c11e4011f05190047c1854011f03eb0047c11c4011f025302524015e0e62005783878015e0e26005782448015e09a2005782d98015e091a005782658015e0d760057825b8015e09760057825f8015e0986005782638015e099a005782698015e09ae0057826d8015e09be005782718015e09ce005782758015e0c22005782778015e09e60057827b8015e0bbe0057837c8015e08d6005783108015e0d820057827d8015e09fe005782498015e0bca005782518015e0a4e005783138015e0a4a005783518015e0a26005782f18015e0bc2005782dc8015e0b6e0057802b8023e0952008f80618023e011e00ab8238802ae0c2a00ab823c802ae01e200ab8245802ae075200ab8185802ae0e5600ab808b802ae0c5a00ab814b802ae093e00ab8243802ae087e00ab8156802ae04da00ab81b8802ae0dd600ab8299802ae0aae00ab8242802ae092200ab80558039e083200e782078039e082200e7822e8039e08c200e782008039e07fe00e7804a8039e017a00e780d08039e02e600e780be8039e0a1200e7824d8039e0a1e00e783348039e0a0e00e7824c8039e0a0600e780028039e022a00e780188039e007200e780ab80552017b0477005ec11d4017b05e5005ec16cc017b0167005ec05a4017b0499005ec1294017b0349005ec0fac0bd90095824980256092a00958073802560a7e009582af802560aae00958235802560c42009580d280256035e009580d880256024e0095805e80256012a00cc8055c03c40157048b0055c1cc4015705b90055c16dc015700570055c12a4015703a90055c0c2c015702970055c09b4015704910055c18b4015702ad0055c1214015706f90055c11ac0157008f0055c11c4015706150055c11e4015706210055c1cac0157049f0055c1bac0157043f0055c045c015704870055c030c0157070f0055c1c4c015704890055c129c0157017f0055c05dc015704670055c108c015706530055c1284015701a50055c02ac024d01778387805de09120177802b805de095201778078805de091601778395805de093e01778253805de02fe01778398805de0df201778235805de011e01778238805de0c2a0177823c805de0b72017782db805de075201778185805de052e017781b8805de0c5a0177821f805de022e01778243805de0c420177823b805de0b76017782da805de081e0177822e805de048e017782e5805de02ee02498307809260bf205c28123c127c048f04a50123c09240dbd) (ReplayFast.packedGroup 3 0x621002cc11d400b30493002cc178c00b305df002cc14cc00b30095002cc023c00b304a7002cc0164017b048b005ec02f401cf049f0073c0e8c01cf02130073c1cfc01cf07410073c113c01cf01190073c126401cf06690073c0dec01cf049b0073c187c01cf018301cd402f60df200bd8235802f60e1e00bd8389802f608ca00bd8061802f600b200bd8245802f6017200bd8238802f60c2a00bd823c802f6092600bd8016802f6091200bd804a802f6011e00bd8253802f60aae00bd8299802f6087200bd8310802f608aa00bd80bf802f6017a00e7838d8039e034e003c805ec1c3c017b0489005ec0254017b008f005ec129c017b017f005ec1154017b06f9005ec1c4c017b0465005ec030c017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f82f28023e0bbe008f82db8023e0b6a008f82d68023e093e008f81d18023e084a008f815d8023e0ca2008f80688023e0d26008f83928023e0e66008f819d8023e04f6008f812b8023e071e008f82a98023e0bee008f81db8023e0bb6008f81cb80fa200b30465002cc030c00b30731002cc1c3c00b30713002cc122400b306f9002cc11ac00b3) (ReplayFast.packedGroup 1 0x23e00b2008f82438023e0b92008f82328023e0e62008f837c8023e08d6008f83108023e08ee))))
def a4 : List (Nat × Nat) := [(16,0x38a0e0054027012609003e81780b0038014008003200e), (43,0x1820bc054024c0dc028), (44,0x3fc1820bc054024c050019), (71,0x3fc1820bc054024c0c0028), (85,0x13a07f83ec1d603e01e00ec06401a), (291,0x7c038019e0a804981f40ec05c02780a0040019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa182718028609ce00a18275802860c2200a182778028609e600a1827b802860bbe00a1837c8028608d600a18310802860d8200a1827d8028609fe00a1824f802860dba00a182f180286087a00a181d580286011e00a1823c802860c2a00a1823880286090e00a182e48028600ae00a1822d802860e6200a1823b80286014200c3824d8030e018600c5819b80316067200c5834980316086e00c583588031604d600c581b98031606ae02808050c0284018b070f0062c1224018b049f0062c1be4018b046b0062c023c018b04790062c1854018b04710062c01f4018b00590062c12a4018b02450062c1584018b05e50062c128c018b05270062c189c018b05250062c1a8c018b05130062c1344018b05b30062c1234018b04cb0062c1aec018b04b70062c12ec018b04bf0062c130c018b04c70062c1334018b04d30062c135c018b04db0062c137c018b04e30062c139c018b04eb0062c1844018b04ef0062c13cc018b04f70062c177c018b06210062c1b04018b04fb0062c13fc018b06dd0062c121c018b07130062c1ad4018b032d0062c0adc018b04850062c1ba4018b000d0062c194c018b01a50062c06a4018b00250062c014c018b00ad0062c0114018b048f0062c1254018b02c703644030e0bc200c3802c8030e0bca00c382518030e0a4e00c383138030e0a4a00c383518030e0a2600c382548030e09a200c382d98030e091a00c382658030e0d7600c3825b8030e097600c3825f8030e098600c382638030e099a00c382698030e09ae00c3826d8030e09be00c382718030e09ce00c382758030e0c2200c382778030e09e600c3827b8030e0bbe00c3837c8030e08d600c383108030e0d8200c3827d8030e09fe00c3824f8030e0dba00c382f18030e087a00c381d58030e011e00c382438030e00ae00c3822d8030e0e6200c3823b8030e017a00c3821b8030e056e00c383588030e05ba00c381358030e06e600c381ab80a02017b043d005ec0284017b070f005ec1224017b049f005ec1be4017b046b005ec023c017b0479005ec1854017b0471005ec01f4017b0059005ec12a4017b0245005ec124c017b00df005ec1584017b05e5005ec128c017b0527005ec189c017b0525005ec1a8c017b0513005ec1344017b05b3005ec1234017b04cb005ec1aec017b04b7005ec12ec017b04bf005ec130c017b04c7005ec1334017b04d3005ec135c017b04db005ec137c017b04e3005ec139c017b04eb005ec1844017b04ef005ec13cc017b04f7005ec177c017b0621005ec1b04017b04fb005ec13fc017b06dd005ec121c017b05c9005ec015c017b045b005ec1cc4017b0713005ec1214017b0693005ec1ba4017b032d005ec0cd4017b0653005ec06ac017b01b3005ec0174017b0619005ec0114017b00b1005ec1b4c017b062b0250402860df200a1823580286011e00a1823c802860c2a00a1823880286093e00a18243802860b9200a1838780286091200a183108028602fa00a1824d802860e3200a1815b80286067207548047c127c011f00590047c12a4011f00570047c116c011f07310047c1c3c011f04890047c076c011f01d10047c1244011f04a10047c0b7c011f00950047c122c011f008f0050c05fc0143017d0050c129c0143049b0050c109c0c5500958243802560b920095818381b8a011f05e50047c128c011f05270047c189c011f05250047c1a8c011f05130047c0164011f04a90047c1344011f05b30047c1234011f04cb0047c1aec011f04b70047c12ec011f04bf0047c130c011f04c70047c1334011f04d30047c135c011f04db0047c137c011f04e30047c139c011f04eb0047c1844011f04ef0047c13cc011f04f70047c177c011f06f90047c11ac011f06210047c1b04011f04fb0047c13fc011f049f0047c1b74011f070f0047c124c011f00ef0004401660e6200598387801660df2005982498016608d6005982328016601860059802c8023e011e0095822a80256018a0095804a80286075200a1824580286014200bd8238802f6017a00d1830a80346094e00d1823c803460e0a00088050c1c3c014304890050c023c014307310050c0254014303a90050c122c0143006f0050c0164014304550050c0314014304650050c030c014307130050c16cc0143048d0050c132c014304d10050c177c014306f90050c11ac014306210050c1b04014304fb0050c1794014304a30050c149c014306270050c1494014306a30050c144c014307010050c1404014304f90050c13d4014304f10050c184c014304ed0050c13a4014304e50050c1384014304dd0050c1364014304d50050c133c014304c90050c1314014304c10050c12f4014304b90050c16b4014306f50050c12ac014304ad0050c124c014305b10050c16bc014300a10068c037401a304af0068c12c401a304b50068c12cc01a300430068c017401a300690068c06ac032900bd8387802f6091200bd82b3802f6011e00bd8398802f6012a00bd81d4802f6091600bd8037802f600b200bd822a802f6018a00bd8243802f60b9200bd8232802f6018600bd802b802f60df200bd8235802f60c4200bd823b802f6092600bd82dd802f60b7200bd82da802f608e200bd830a802f608f200bd809a802f6001200bd8224802f601da00bd8074802f6092200bd824a802f60d9200bd8163802f6060200bd8247802f60dee00bd8230802f6081600bd82e1802f6068600bd82a9802f605be00bd8250802f6049a00bd832c802f6043a0652804ac0164012b008f004ac1154012b00c5004ac121c012b05c9004ac1194012b00c3004ac015c012b045b004ac1c3c012b06f9004ac11ac012b0621004ac11dc012b0493004ac1794012b05df004ac16ec012b05b5004ac16cc012b00d1004ac045c012b0471004ac122c012b0615004ac11e4012b0009004ac1124012b00ed004ac1c14012b00e9004ac1244012b0495004ac1b24012b02c7004ac0b2c012b06f7004ac170c012b0553004ac17dc012b03e9004ac17b4012b041f004ac0fac081d) (ReplayFast.packedGroup 3 0xbd802b802f6014200bd8248802f603a600bd837c802f608d600bd8047802f608f200bd830a802f608e200bd8243802f60b9200bd8061802f60d2600bd819c802f2018707310061c1284018703790061c1be40187046b0061c1884018704750061c11dc0187034b0061c121c018705c90061c015c0187045b0061c1794018705b30061c0adc018702e70061c1b840187042b0061c1af4018703e30061c0ef4018703c702f6402860bc200a1802c802860bca00a18251802860a4e00a18313802860a4a00a18351802860a2600a182548028609a200a182d980286091a00a18265802860d7600a1825b80286097600a1825f80286098600a1826380286099a00a182698028609ae00a1826d8028609be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x570062c1244018b01d30062c1284018b07310062c1be4018b046b0062c1884018b049b0062c185c018b04990062c0df4018b04790062c1854018b04710062c121c018b05c90062c116c018b070f0062c1c4c018b05e30062c16c4018b05af0062c1a4c018b02710062c0cd4018b03390062c0dcc018b03e30062c18140cf100bd802c802f60952) (ReplayFast.packedGroup 0 0x18b00590062c12a4018b))))
def a5 : List (Nat × Nat) := [(44,0x1fe0c105e02a0126028), (71,0x7003041780a8049813c050018), (74,0xfe070030415e0a804f824c050018), (80,0xe006082f015e0a804980a003e018), (94,0xe006683041780a804980a003e018), (97,0x1c00cd06082f015009304881c0050018), (98,0x6f03301820bc05702a013c0930480138050018)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1827f8028600ca00a1824f802860dba00a1838780286091200a180478028600f200a182998028608b600a1838980286042e00a1819f80286078600a1818380286094a00a180b481cfa00cb008f0032c016400cb04a90032c015c00cb045b0032c1cc400cb070f0032c122400cb06f90032c11ac00cb06210032c11dc00cb04750032c179400cb05e30032c177c00cb05b30032c115400cb00a10032c126400cb06690032c0d2400cb037b0032c126c00cb00650059c1d0c016704710059c1854016704790059c076c016701d10059c1244016704a10059c10bc016702df0059c085c016703e30059c0efc0167034f0059c17b4016703b30059c1c44016703c501cd401960df200658235801960c420065823b8019608ea006580508019609320065833480196093600658089801960e1e0065824480196011e006582998019600b2006582548019600ae00658398801960e26006582d980196091a006582658019609a2006582ef801960d820065827d801960bca00658251801960a4e00658313801960a4a00658351801960a2600658380801960a020065827c8019609ea00658278801960c26006582768019609d2006582728019609c20065826e8019609b20065826a80196099e0065826480196098a0065826080196097a0065825c801960b5a0065837a80196095600658256801960d760065825b8019609760065825f8019609860065826380196099a006582698019609ae0065826d8019609be006582718019609ce00658275801960c22006582778019609e60065827b8019609fe00658249801960b62006582d780196087e0065815880196057a0065824580196090a006583618019601de0065805c80196005a00658006801960e8200658238801960d4200658000801960c2a00658032802ce00d200b38257802ce08f200b38258802ce026a00b380ed802ce03a200b3831b802ce096a00b38093802ce036e00b38259802ce088e00b38059802f6008600bd82b281c520143070f0050c12240143008f0050c14cc014300590050c12a4014307130050c1344014305b30050c1234014304cb0050c1aec014304b70050c12ec014304bf0050c130c014304c70050c1334014304d30050c135c014304db0050c137c014304e30050c139c014304eb0050c1844014304ef0050c13cc014304f70050c177c014306f90050c11ac014306210050c1b04014304fb0050c13fc014304930050c1794014304a30050c149c014306270050c1494014306a30050c144c014300a1005ec1214017b0739005ec0014017b00bd0061c0ac40187048b0061c1b0c018700ef03a0402f6011e00bd8050802f6090a00bd8002802f60e1e00bd8244802f60e7200bd8299802f600b200bd8254802f600ae00bd8398802f60e2600bd8268802f60b6600bd8246802f6099600bd835d802f6096e00bd825d802f6097e00bd8261802f6098e00bd8266802f609a600bd826b802f609b600bd826f802f609c600bd8273802f609d600bd8308802f609de00bd8279802f609ee00bd82ef802f60df200bd8235802f60c4200bd8360802f609f600bd827f802f6092600bd82f2802f6094600bd8293802f60c4e00bd8292802f60d4600bd8289802f60b7200bd82db802f60e6a00bd83a1802f608e200bd830a802f608f200bd839b802f603b600bd83a0802f6092200bd81d2802f6060e062c8050c1c3c014304890050c023c014305330050c0164014304a90050c1cc4014307130050c1344014305b30050c1234014304cb0050c1aec014304b70050c12ec014304bf0050c130c014304c70050c1334014304d30050c135c014304db0050c137c014304e30050c139c014304eb0050c1844014304ef0050c13cc014304f70050c177c014306f90050c11ac014306210050c1b04014304fb0050c13fc014304750050c124c014305e50050c128c014305270050c189c014305250050c1a8c014305130050c0af40143073d0050c1cd40143048b0050c1b0c0143006b0050c1d040143011903a24023e00b2008f82548023e00ae008f83988023e0e1e008f82448023e0df2008f82358023e0c42008f82498023e0b6e008f82da8023e090e008f82e48023e011e00a1815d802860ca200a1839a802860d2600a1839280286086e00a183588028604ae00a1839e80286089e00a181c780286093200a1824580286094a00a1830b802860ab200a180f080286093600a18050802f603a200bd80e9802f6047e00bd80e0802f608f200bd8248802f603de00bd830a802f605ba00bd8135802f603fa00bd8238802f6050200bd82b0802f600da00bd812f802f601fa00bd80578123a014306f90050c11ac014306210050c11d4014304770050c121c014305b70050c1724014305b50050c023c014306510050c0aec014306930050c095c014304990050c185c0143049b0050c0d2c014307250050c0e3c014304a50050c1cc4014306b10050c015c0143045b0050c1794014305df0050c16ec014304a10050c10bc014302e70050c18ac014303e30050c129c014303cb0050c169c014306f70050c0fa40b85008f82438023e0b92008f802c8023e0952008f802b8023e0df2008f82358023e011e00a1823c802860c2a00a1823880286014200bd8245802f6055200bd8371802f6012a00bd8349802f6065600bd8248802f60d6600bd80e9802f60186049a8050c023c014305e50050c128c014305270050c189c014305250050c1a8c014305130050c0164014304a90050c1344014305b30050c1234014304cb0050c1aec014304b70050c12ec014304bf0050c130c014304c70050c1334014304d30050c135c014304db0050c137c014304e30050c139c014304eb0050c1844014304ef0050c13cc014304f70050c177c014306f90050c11ac014306210050c1b04014304fb0050c13fc0143049f0050c1b74014304870050c1724014305e30050c17840143043d0050c0eac014300a1005ec02f4018b049b0062c185c018b04990062c031401a302b70068c095c0cf9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5270050c189c014305250050c1a8c014305130050c1344014305b30050c1234014304cb0050c1aec014304b70050c12ec014304bf0050c130c014304c70050c1334014304d30050c135c014304db0050c137c014304e30050c139c014304eb0050c1844014304ef0050c13cc014304f70050c177c0143046b0050c1884014306c10050c13ec014304ff0050c01940143049f0050c1b740143070f0050c12240143008f0050c01e4014305330050c1c4c014300b30050c122c0143073f0050c02e4014301670050c11c4014304990050c1854014306690050c11e4014300a1024d402ce04da06ae8050c015c014300590050c12a4014301d10050c12840143070f0050c12240143008f0050c01940143049f0050c01e4014307310050c1be40143046b0050c1884014304930050c185c0143017d0050c1264014300a10059c109c0167042b0059c129c016704a50059c0784048d00a1837c8028608d600a183108028608ee00a1823a80286069200a1802b8028600b200a182548028603a200a182508028605be00a1839880286090600a18249802860e6a00a182f280286094600a18293802860c4e00a18292802860d4600a182898028609a200a182d980286091a00a18265802860d7600a1825b80286097600a1825f80286098600a1826380286099a00a182698028609ae00a1826d8028609be00a182718028609ce00a18275802860c2200a182778028609e600a1827b802860bbe00a183608028609f6) (ReplayFast.packedGroup 1 0x14306f90050c124c014307310050c0164014304a90050c1cd4014305e50050c128c0143))))
def a6 : List (Nat × Nat) := [(50,0x1c20c105e02a0126028), (71,0x1820bc054024c050018), (80,0x3041780af0540280126028), (89,0x19e0c1057828013e093)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4db0032c137c00cb04e30032c139c00cb04eb0032c184400cb04ef0032c13cc00cb04f70032c177c00cb06210032c1b0400cb04fb0032c13fc00cb04930032c179400cb04a30032c149c00cb06270032c149400cb06a30032c144c00cb02b10032c0af400cb048b0032c121400cb002d0032c03a400cb071d0032c002c0cb50059837c8016608d60059800180166066600598238801660c2a0059823c80166087e005982eb80166091200598299801660baa00598247801660b9e0059824a801660bb200598253801660e26005982a88016609a2005982d980166091a00598265801660d760059825b8016609760059825f8016609860059826380166099a005982698016609ae0059826d8016609be005982718016609ce00598275801660c22005982778016609e60059827b801660bbe00598310801660d820059827d8016609fe00598249801660bca00598251801660a4e00598313801660a4a00598351801660a260059824d8016603060059800780166039e005980288016600d2005980988016600ae0059824f801660562005982458016601d200598022801660e3a005c802bc126c00af04d1002bc16cc00af048d002bc132c00af06bb002bc12dc00af04bb002bc12fc00af04c3002bc131c00af04cd002bc134c00af04d7002bc136c00af04df002bc138c00af04e7002bc13ac00af0611002bc13bc00af04f3002bc13dc00af05df002bc1b0400af04fb002bc13fc00af05e5002bc128c00af0527002bc189c00af0525002bc1a8c00af0513002bc178c00af05e1002bc1bac00af015f002bc04b400af0503002bc047c00af0507002bc143c0a11000382688000e0b66000382468000e09960003835d8000e096e0003825d8000e097e000382618000e098e000382668000e09a60003826b8000e09b60003826f8000e09c6000382738000e09d6000383088000e09de000382798000e09ee000382ef8000e0df2000382358000e0c42000383608000e09f60003827f8000e08ee0003823a8000e0bca000382518000e0a4e000383138000e0a4a000382908000e0bc2000383988000e00ae0003802c8000e0952000380478000e00ca0003824f8000e000600a18050802f6089e00bd80af802f602ce00bd80b4802f60a0600bd824c802f6094a00bd8283802f60cd200bd81a4802f60b9600bd8285802f6093600bd8288802f6022600bd828a802f60a2e00bd828d802f60a3a00bd8291802f60e5e00bd833a802f608f200bd8250802f60c2a00bd81be802f6085600bd8238802f6066a06fa8050c000c014305e50050c128c014305270050c189c014305250050c1a8c014305130050c0164014304a90050c1344014305b30050c1234014304cb0050c1aec014304b70050c12ec014304bf0050c130c014304c70050c1334014304d30050c135c014304db0050c137c014304e30050c139c014304eb0050c1844014304ef0050c13cc014304f70050c177c014306f90050c11ac014306210050c1b04014304fb0050c13fc014300650050c127c014306dd0050c1c3c014304890050c023c014300790050c124c014305570050c14cc014304390050c015c0143045b0050c1cc4014307130050c1d14014302ad0050c1214014300210050c0a74014306e90050c129c014304790050c1854014304710050c0914014303350050c18d4014301a50050c069c014301270050c00e4014300ad0050c02c4014300050050c123c014304a10050c12640143037d03844000e0bca000382518000e0a4e000383138000e0a4a000383518000e0a260003802c8000e0952000382688000e0b66000382468000e09960003835d8000e096e0003825d8000e097e000382618000e098e000382668000e09a60003826b8000e09b60003826f8000e09c6000382738000e09d6000383088000e09de000382798000e09ee000382ef8000e0df2000382358000e0c42000383608000e09f60003827f8000e00ca0003824f8000e0dba000383878000e0912000380478000e00f2000382498000e0aae000382998000e08720003802b8000e0e620003837a8000e08ee0003823a8000e0a520003839a8000e0142000382488000e03b6000380ea8000e03b2000380e98000e08f2000382508000e0c2a000382388000e0ac2000381228000e017a000380618000e0932000380888000e0b22000380da8000e0376000380018031602fe00c580b980316094e00c582b880316084e00c580f4803160d2a00c5830681cb2000700790001c14cc000704390001c067c000701a70001c06a4000700390001c1c8c0007000303124030e017a00c3837c8030e0e1e00c383898030e0bca00c382518030e0a4e00c383138030e0a4a00c383518030e0a2600c3802c8030e095200c382688030e0b6600c382468030e099600c3835d8030e096e00c3825d8030e097e00c382618030e098e00c382668030e09a600c3826b8030e09b600c3826f8030e09c600c382738030e09d600c383088030e09de00c382798030e09ee00c382ef8030e08d600c383108030e0d8200c3827d8030e09fe00c380328030e093e00c3836e8030e011e00c3802b8030e014200c382488030e03b600c3823c8030e0c2a00c382388030e017200c382458030e048a00c382448030e0ac200c380e98030e094200c3803c8030e092600c382ab8030e0a6600c3821c8030e0e6200c383348030e06fa00c3824d8030e02fa00c383798030e033e00c382428030e034e00c381348030e05ce00c3801c8030e0862027e805ec0164017b04a9005ec0194017b049f005ec1be4017b046b005ec015c017b00a1005ec1244017b01db005ec11e4017b0615005ec11c4017b0245005ec074c017b04a1005ec023c017b045b005ec1cc4017b070f005ec1224017b0621005ec113c017b0167005ec05a4017b0499005ec1294017b0669005ec0df4017b05cb005ec10ac017b03c3005ec126c017b06fb005ec0fdc017b03e7005ec0fd4017b017d005ec0cac017b045d005ec1164017b0553005ec18340df9) (ReplayFast.packedGroup 3 0x21828980086087e002181998008608e20021830a8008608f20021803280086093e002180bf800860dd60021802c80086011e002180d0800860042003780d3800de055a0037801e800de09160037801b81cfa011f05e30047c1784011f01870047c0614011f05030047c1424011f050f02834016600ca0059824f801660df200598235801660c420059802c8023e02ce008f83348126200cb06f90032c11ac00cb00030032c0ccc00cb04710032c185400cb04790032c10fc00cb05d70032c122400cb05330032c175400cb048f0032c173c00cb04950032c134400cb05b30032c123400cb04cb0032c1aec00cb04b70032c12ec00cb04bf0032c130c00cb04c70032c133400cb04d30032c135c00cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2182468008609960021835d80086096e0021825d80086097e0021826180086098e002182668008609a60021826b8008609b60021826f8008609c6002182738008609d6002183088008609de002182798008609ee002182ef8008608d600218310800860d820021827d8008609fe002182f280086094600218293800860c4e00218292800860d46) (ReplayFast.packedGroup 1 0x860df200218249800860aae00218001800860bae00218244800860a660021821c800860bb200218253800860e2600218268800860b66))))
def a7 : List (Nat × Nat) := [(1,0xc105e02a0126028), (16,0x1820a8050824c050019), (43,0x1c50a6033015009303601840b805902780a003200c), (71,0xde06c504981840be04f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82738003e09d6000f83088003e09de000f82798003e09ee000f82ef8003e08d6000f83108003e0d82000f827d8003e09fe000f823b8003e08ea000f82f28003e0946000f82938003e0c4e000f82928003e0d46000f82898003e0a42000f82f18003e0bc2000f801b8003e093e000f80078008600ae00218395800860952002180758008604020021803380086094a0021803280086085a002181c58008609320021830b8008602220021824d8008606960021828a800860042002f822e800be03d2002f80f3800be07fa002f8281800be0a0e002f8285800be0a1e002f8288800be0a12002f828b800be02f2002f8025800be0a36002f828e800be0196002f8291800be0a32002f810c800be0bd6002f81de800be0a3e002f8250800be0386002f811c80832004306f90010c124c004300030010c173c004304950010c00dc0043049f0010c003c004300570010c1cac004304a90010c03ac004300590010c0084005f05d90017c129c005f046b0017c00bc009306630024c1b5c009304710024c1244009306150024c02cc08f5002f8001800be0b9e002f824a800be0bb2002f8253800be006e002f824f800be001e002f802b800be0e56002f8254800be0402002f837c800be0926002f8075800be0aae002f829f800be0bae002f8244800be0aa2002f8235800be0c42002f837a800be0d82002f8246800be0946002f8294800be0456002f8116800be0176002f838f800be0062002f801780126009600498024801ae0c4a006b80a9815c200cf00030033c173c00cf04950033c176400cf04a70033c00dc00cf049f0033c003c00cf00570033c1cac00cf04a90033c080400cf06f90033c124c00cf00eb0033c016400cf045f0033c078400cf05a70033c08dc00cf06e70033c08cc0c65000f802c8003e006e000f824f8003e0006000f82e78003e092a000f82ec8003e094e000f82eb8003e0912000f82a88003e0df2000f82358003e0c42000f82498003e089e000f80078019e0e56006782548019e01d6006781008019e00ca006780f08019e02d6006782d38019e046e0067824c8019e0c66006783348019e046a0067824d8019e0306020e8032c000c00cb05c10032c16fc00cb06f90032c179400cb05e10032c129400cb042d0032c0fec00cb03f50032c117400cb05fb01f84003e00b2000f80018003e0bae000f82448003e0a66000f82ea8003e091e000f82e78003e092a000f83898003e0df2000f82358003e0c42000f823a8003e0926000f82458003e00d6000f80168003e01d2000f832d8003e0e82000f80078019602320065824d801960cd20498802cc00dc00b3049f002cc008400b30003002cc173c00b30495002cc176400b304a7002cc175c00b30713002cc122400b30551002cc134400b305b3002cc123400b304cb002cc1aec00b304b7002cc12ec00b304bf002cc130c00b304c7002cc133400b304d3002cc135c00b304db002cc137c00b304e3002cc139c00b304eb002cc184400b304ef002cc13cc00b304f7002cc177c00b306f9002cc11ac00b30621002cc1b0400b304fb002cc13fc00b30493002cc179400b304a3002cc149c00b30627002cc149400b306a3002cc144c00b30453002cc016400cb048b0032c015c00cb006b0032c03a400cb00450032c1c7400cb074d0032c0e7c00cb049d0032c0ddc00cb0183024d4016608a60059801b80166093e0059801080166000600598268801660b66005982468016609960059835d80166096e0059825d80166097e0059826180166098e005982668016609a60059826b8016609b60059826f8016609c6005982738016609d6005983088016609de005982798016609ee005982ef801660df200598235801660c42005983608016609f60059827f801660bca00598251801660a4e00598313801660a4a00598351801660a26005982dc801660b6e00598395801660c5a005982548016606520059839b8016608e20059823c8185200af06f9002bc124c00af0557002bc000c00af05d7002bc122400af0533002bc10e400af05cf002bc125400af0713002bc122c00af006b002bc00b400af00e9002bc011400af003d002bc019c00c100378010800de09a2003782d9800de091a00378265800de0d760037825b800de09760037825f800de098600378263800de099a00378269800de09ae0037826d800de09be00378271800de09ce00378275800de0c2200378277800de09e60037827b800de0bbe0037837c800de08d600378310800de0d820037827d800de09fe003782f2800de094600378293800de0c4e00378292800de0d4600378289800de00ae0037801b801660de2005983858122a00af0003002bc175c00af0489002bc176400af04a7002bc05fc00af0079002bc008400af0533002bc175400af048f002bc173c00af0495002bc16fc00af0551002bc134400af05b3002bc123400af04cb002bc1aec00af04b7002bc12ec00af04bf002bc130c00af04c7002bc133400af04d3002bc135c00af04db002bc137c00af04e3002bc139c00af04eb002bc184400af04ef002bc13cc00af04f7002bc177c00af06f9002bc11ac00af0621002bc1b0400af04fb002bc13fc00af05e5002bc128c00af0527002bc189c00af0525002bc1a8c00af0513002bc178c00af05e1002bc1a2c00af015f002bc126400af0503002bc19a400af0507002bc126c00af050f002bc003c00af01cf002bc142400af0051002bc081400af0131002bc085400af020d002bc015c00b30251002cc11e400b30471030a400de0006003782eb800de0912003782ec800de094e003780bf800de00f20037822a800de0b9e0037824a800de0aa20037837c800de08d600378310800de0dea00378360800de092600378246800de094600378294800de006e0059831e80166033e005983758016604a20059823c8016608e20614801bc155c006f0533001bc10e4006f01a7001bc06a4006f003d001bc0154006f0723001bc00c4006f002f001bc012c006f0625001bc054c0ae1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4e70010c13ac004306110010c13bc004304f30010c13dc004305df0010c1be40043046b0010c1884004306c10010c13ec004304ff0010c124c004305e50010c128c004305270010c189c004305250010c1a8c004305130010c0aa4004307250010c0e3c0043049f0010c1b8c004300950010c08ec004306dd0010c0ca4004304910010c186c004304710010c076c00430479030a4003e0df2000f82498003e0006000f82e78003e092a000f829f8003e0bb2000f82538003e0bae000f82448003e0b82000f82df8003e0aa2000f82688003e0b66000f82468003e0996000f835d8003e096e000f825d8003e097e000f82618003e098e000f82668003e09a6000f826b8003e09b6000f826f8003e09c6) (ReplayFast.packedGroup 2 0x10c11940043000f0010c121c004300030010c173c004304950010c1764004304a70010c16fc004304d10010c16cc0043048d0010c132c004306bb0010c12dc004304bb0010c12fc004304c30010c131c004304cd0010c134c004304d70010c136c004304df0010c138c0043))))
def a8 : List (Nat × Nat) := [(7,0xc1054024c050019), (16,0xbf03e41820a804f824c0fe028)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21802480086001e00218243800860df200218249800860006002182e780086092a0021829f800860baa00218247800860bb200218253800860b7e002182a88008605520021801b800860952002181008008600b20021837080086012a002180108019609220065811680196011600cc802cc000c00b305cf002cc125400b305d9002cc129c00b30037002cc12a400b30201002cc003c00b30487002cc0aa400b30725002cc113c00b305bf002cc1a4c00b30049002cc00bc00b304d1002cc16cc00b3048d002cc132c00b306bb002cc12dc00b304bb002cc12fc00b304c3002cc131c00b304cd002cc134c00b304d7002cc136c00b304df002cc138c00b304e7002cc13ac00b30611002cc13bc00b304f3002cc13dc00b305df002cc1be400b3046b002cc188400b306c1002cc13ec00b304ff002cc124c00b305e5002cc128c00b30527002cc189c00b30525002cc1a8c00b30513002cc1cf400b3038f002cc127400b304a5002cc1cdc00b30559002cc169c00b30237002cc07cc00b302330319400de009200378395800da0093000f0024c121c009300030024c173c009304950024c1be4009304930024c11ac009300d50024c03ac009300e90024c11c4009304a90024c122c009306150024c045c009303a9023d400be001e002f8243800be0df2002f8249800be0006002f82e7800be092a002f829f800be0bb2002f8253800be0bae002f8244800be0aa2002f8268800be0b66002f8246800be0996002f835d800be096e002f825d800be097e002f8261800be098e002f8266800be09a6002f826b800be09b6002f826f800be09c6002f8273800be09d6002f8308800be09de002f8279800be09ee002f82ef800be08d6002f8310800be0d82002f827d800be09fe002f82f2800be0946002f8293800be0c4e002f8292800be0d46002f8289800be0bc6002f82f0800be005e0049825480126006e0049815d801260e56004983928012609160049802480166071e00598022801660e3e0059825280166040a005980f2801660a1200598281801660a1e0506801bc015c006f000f001bc121c006f0003001bc1754006f048f001bc1764006f04a7001bc175c006f0489001bc16fc006f0551001bc1be4006f046b001bc1884006f0493001bc127c006f017f001bc0164006f0693001bc19f4006f0725001bc113c006f0009001bc045c006f030b001bc1c2c006f03a9001bc1a04006f049d001bc099c006f0279001bc1bac006f0491001bc0cf4006f00a5001bc1554006f007d001bc0944006f00fd001bc06cc03410009800780026090e0009802c800260e4a00098227800260006000982eb800260912000982ec80026094e0009824f8002602fe000982e780026092a000983898002609a2000982d980026091a00098265800260d760009825b8002609760009825f8002609860009826380026099a000982698002609ae0009826d8002609be000982718002609ce00098275800260c22000982778002609e60009827b800260bbe0009837c8002608d600098310800260d820009827d8002609fe000982f280026094600098293800260c4e00098292800260d4600098289800260916000980228002600de0009837880026006e000980048019603560065823c80196033e0065830a8019604a20470802cc000c00b305d7002cc122400b305d9002cc129c00b3049f002cc05fc00b3000f002cc121c00b304d1002cc16cc00b3048d002cc132c00b306bb002cc12dc00b304bb002cc12fc00b304c3002cc131c00b304cd002cc134c00b304d7002cc136c00b304df002cc138c00b304e7002cc13ac00b30611002cc13bc00b304f3002cc13dc00b305df002cc1be400b3046b002cc188400b306c1002cc13ec00b304ff002cc179400b304a3002cc149c00b30627002cc149400b306a3002cc144c00b30333002cc0aa400b30471002cc122c00b30615002cc1bc400b30009023c4015e001e005780018015e0b7e005782128015e06620057820f81b82009300030024c173c009304950024c175c009304890024c122c009300450024c003c009304870024c17540093048f0024c1764009304a70024c1c4c009305bf0024c1544009304d10024c16cc0093048d0024c132c009306bb0024c12dc009304bb0024c12fc009304c30024c131c009304cd0024c134c009304d70024c136c009304df0024c138c009304e70024c13ac009306110024c13bc009304f30024c13dc009305df0024c1be40093046b0024c1884009306c10024c13ec009304ff0024c11dc009304750024c124c009305e50024c128c009305270024c189c009305250024c1a8c009305130024c1484009305e30024c1784009305b70024c16d4009300d30024c0864009300370024c127c009302bb0024c1944009306930024c1c94009302570024c0e3c009304990024c1294009306170024c0444009301e50024c169c009301e30024c126c009305030024c0d2c009305070024c14540093050b0024c143c009305110024c1424009305170024c05e4009302050024c146c0093051d0024c082c009305230024c1464009301c70024c17ac0a3d00378037800de0de2005c8017c003c005f04870017c1be4005f04930017c000c005f05cf0017c1254005f053f0017c1764005f04a70017c175c005f07130017c1224005f05510017c1344005f05b30017c1234005f04cb0017c1aec005f04b70017c12ec005f04bf0017c130c005f04c70017c1334005f04d30017c135c005f04db0017c137c005f04e30017c139c005f04eb0017c1844005f04ef0017c13cc005f04f70017c177c005f046b0017c1884005f06c10017c13ec005f04ff0017c1794005f04a30017c149c005f06270017c1494005f06a30017c144c005f05e30017c1784005f02010017c07a4005f01e10017c140c005f04a50017c141c005f050f0017c1424005f004b0017c032c005f00d30017c08b4005f00210017c122c005f06c30017c0174005f043f0017c01bc005f07250017c0e3c093d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x378279800de09ee003782ef800de0df200378235800de0c4200378360800de09f60037827f800de0006003782a8800de0b9e003782ec800de094e0037824a800de09260037829f800de009200378017800de004200378245800de0bae00378244800de008a00378007800de090e00378004800de057600378392800de071e00378252800de006e005782548015e00ae005982df801660d26005982db801660b6a005983288016604ae0059824c801660c2e0059824d80166070a005982d3801660ab2005982278016603e6005980f8801660c72005981258016608ae005982508016608e200598173801660c2a005981f08016607a2047a801bc0804006f06c3001bc08dc006f00cb001bc08b40c65) (ReplayFast.packedGroup 2 0xde0bca00378251800de0a4e00378313800de0a4a00378351800de0a2600378268800de0b6600378246800de09960037835d800de096e0037825d800de097e00378261800de098e00378266800de09a60037826b800de09b60037826f800de09c600378273800de09d600378308800de09de))))
def a9 : List (Nat × Nat) := [(4,0x3801820a804f024c07c028), (16,0xc1054027c126028), (23,0x1820a804981dc07c028), (27,0x17806082a0126028), (36,0xc1054024c07e028)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27821a8009e04e6002781b68009e08a20027801b8009e027e002782488009e06a60027807f8009e0436002780538009e0862002781048009e025600268035c10f400d704a50035c000c00d704970035c092c00d7055d0035c169c00d700490035c07cc00d701f50035c047400d704990035c115c00d705630035c118c00d704730035c178c00d705bb0035c16e400d705b70035c16c400d7046d0035c11bc00d706730035c11a400d7046b0035c035400d7030f0035c019400d706410035c01ac00df06670037c03e400df043f0037c111c00df002b0037c18b400df04850037c114c00df02750037c0e9c00df03870037c1b3c00df047b0037c12a400df00630037c124400df02010037c08d400df00a50037c02a400df020f0037c084400df048f0037c128400df04510037c116400df012f0037c188c00df03e50037c126c00df064d0037c097c00df03030037c0d7400df02c90037c112c0bb9006b82dc801ae0b6e006b810d801ae045e006b8033801ae0c5a006b8229801ae074e00628033c000c00cf04970033c092c00cf05a70033c158c00cf04630033c134400cf05b30033c123400cf04cb0033c1aec00cf04b70033c12ec00cf04bf0033c130c00cf04c70033c133400cf04d30033c135c00cf04db0033c137c00cf04e30033c139c00cf04eb0033c184400cf04ef0033c13cc00cf04f70033c179400cf04a30033c149c00cf06270033c149400cf06a30033c144c00cf05e30033c178400cf05df0033c0a9400cf02ab0033c122400cf04870033c059400cf01610033c13ec00cf05030033c13fc00cf05070033c143c00cf05090033c05e400cf020501074019600060065824b8019608da006582398019608de006583398019608d20065806a8019608d600658252801960496006582d3801960aba006582b18019608c600658268801960b66006582468019609960065835d80196096e0065825d80196097e0065826180196098e006582668019609a60065826b8019609b60065826f8019609c6006582738019609d6006583088019609de006582798019609ee006582f280196094600658293801960c4e00658292801960d4600658289801960bc6006582f080196093e006580b4801960dda006580ae80196090e00658287801960a06006582e2801960a1200658363801960dc20065810280196087e0065810780196043600f68024c000c009304970024c12940093024b0024c1574009305630024c118c009305b90024c16dc009305b50024c07f40093021f0024c08cc009300490032c11a400cb046b0032c11f400cb046d0032c11bc00cb06670032c035400cb043f0032c03e400cb002b0032c121400cb00590032c122c00cb030f0032c015c00cb062d0032c1a0400cb047b0032c114c00cb02670032c124400cb00a50032c123c00cb06230032c018c00cb03a70032c127c00cb007d0032c122400cb068901494018e00060063824b8018e0cc604a8802cc10fc00b30003002cc125c00b3024b002cc169c00b30563002cc118c00b305b9002cc16d400b3006d002cc01d400b30489002cc127c00b305d3002cc002400b3028f002cc0a4c00b3049b002cc114400b3025b002cc082400b301cf02474015e061e0057813481a02009302330024c07f4009300030024c125c009304a50024c092c0093055d0024c158c009304730024c1854009304790024c11ec0093002f0024c122c009300370024c1214009302690024c012400af043f002bc0abc00af02a7002bc0a8c00af049f002bc121c00af0489002bc05fc0dbd004982458012600060049824b801260b72004982db801260d020049814c801260d1a004982248012608a600498254801260446004983318012603b60049824a8012606260490801bc00bc006f048b001bc000c006f0473001bc1854006f047b001bc125c006f05b9001bc16dc006f00370024c10fc009300830024c00ac0093049f0024c03e4009303a50024c11240c5900378017800de091600378001800de08e60037830a800de08f60037824b800de0b72003782db800de01ee00378079800de089200378223800de013e00378056800de016200378248800de091e00378250800de04da003781ea800de0c760037816d800de095200378163800de01b204948017c000c005f04730017c1854005f047b0017c1884005f04970017c003c005f04490017c0394005f00d70017c0374005f00630017c0384005f04a90017c1254005f04930017c03cc005f04910017c0f6c005f00210017c1214005f00ad0017c123c005f05d10017c0b1c0d9100218223800860922002180018008608e60021830a8008608f6002183108008608ee0021824b800860bca002182d9800860d62002181358008605b20021816d8008605860021816580086058e002182f680086091e002182fa800860be2002180578008607ca04a08007c000c001f04970007c16dc001f05b50007c03e4001f00f70007c00ac001f043f0007c01c4001f006d0007c01d4001f04850007c121c001f04890007c127c001f00090007c126c001f06170007c1264001f038d0007c095c0511000982dc800260b6a0009812e80026073202908001c1344000705b30001c1234000704cb0001c1aec000704b70001c12ec000704bf0001c130c000704c70001c1334000704d30001c135c000704db0001c137c000704e30001c139c000704eb0001c1844000704ef0001c13cc000704f70001c1794000704a30001c149c000706270001c1494000706a30001c144c000705e30001c1784000705df0001c1be40007046b0001c124c000706210001c1b04000704fb0001c13fc000700030004c1544001305d70004c1764001305cf0004c1224001304a70004c12540013053f0004c003c001304870004c01240013002f0004c00840013048b0004c0024006f0045001bc0aec006f0725001bc0e3c006f04a5001bc1564006f0037002bc07e400af01fb002bc02ec00af071f002bc00d400af0205002bc140c00af0509002bc143c0a0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2783108009e0d820027827d8009e09fe002780018009e08e60027830a8009e08f2002780478009e0dd60027821f8009e054e002783298009e090a002780d9800da001b04990006c1884001b06690006c126c001b00030006c125c001b024b0006c1574001b05630006c009c001b043f0006c0abc001b02a50006c0aac001b04850006c1224001b04870006c00dc001b01830006c003400df05330037c040c00a1002780018009e08e60027830a8009e08f6002781d28009e0932002781bd8009e08aa002783108009e0cd20027824d8009e08f20027823a8009e092e002781258009e0b4e002782ae8009e0ac6002782318009e0b72002782db8009e0c5a0027839e8009e0e1a002781dc8009e090a) (ReplayFast.packedGroup 2 0x2782f28009e0946002782938009e0c4e002782928009e0d46002782898009e09a2002782d98009e091a002782658009e0d760027825b8009e09760027825f8009e0986002782638009e099a002782698009e09ae0027826d8009e09be002782718009e09ce002782758009e0c22002782778009e09e60027827b8009e0bbe))))
def a10 : List (Nat × Nat) := [(1,0x6082a0126028), (4,0x38419a0a004e824c12201c), (6,0x6d81d00e106c02a013e09303e81e4090028), (7,0x38a140054024c10003e01e00e005001f), (16,0x6d81dc0be05d82dc15009304880c405c028), (19,0xdb02a014209f04c824c10006102e00f0070028), (23,0x1b60a002a012608001e00e005001f), (27,0x1b60a002a012608001e00e0050011), (36,0x5e41f00a804981f40ec028), (43,0x33c1760b7050027c126091), (44,0x2f80bb054024c12207d03c80a004201f), (49,0x2fc0fe054024c0fa07602f00f8076028), (50,0xdd83e01c00a804981f40b2028), (51,0x5f01c20a8050827c12607d03c8164076028), (53,0xdd83e015009f04981f40ec028)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x498313801260a4a00498351801260a260049815780126054e0049824f80126090e0049837580126011e004980b4818d20057000d0015c000c005704970015c12940057024b0015c169c0057055d0015c158c005704630015c11cc005705b90015c16dc0057002b0024c11b4009304950024c11f4009306210024c18540093002f0024c00dc009304790024c11ec0093048b0024c1214009302690024c01240197043f0065c0abc019702a30065c0a9c019700f70065c127c019704890065c121c019704490065c1bac0197017f0065c05a40197063b0065c1b140197022102544012604d20049802b801260d1a004982498012603c204a88015c0034005700030015c125c005704a50015c092c0057055d0015c158c005704730015c00ac0093047d0024c1884009306150024c00bc009300370024c11ec0093048b0024c1214009306b10024c09a4009300490065c124c019700af0065c03e4019700f70065c111c0197043f0065c01bc019702810065c1a04019704890065c096c019703190065c123c019700a50248402be091600af8001802be092e00af82dc802be0b6e00af8224802be01b200af831d812a200df00030037c125c00df043f0037c01f400df073d024f4012600060049824b801260aba004980f08012601aa004982548012601ee0049821f81a320057000d0015c1174005700030015c125c005704a50015c092c0057055d0015c158c005704630015c11cc005705b90015c16dc0057046f0015c19cc005704690015c11ac005701e10015c199c005700d50015c12a40057043f0015c03e4005703110015c00ac0093066f0024c01b40093049f0024c122c009303a70316400ae0006002b824b800ae0056004982428012609520049818880126087e004982f1801260bbe004982dc801260b6a00498244801260ba60049814980126051e0049812e8012604b60049822880126091e004981d080126015e0049805280126094200498248801260842004983678012607a60049803880126081e0049824380126075a004982e2819ea001b00030006c125c001b04a50006c092c001b05a70006c1574001b05b70006c0124001b01f30006c07d4001b04570006c0474001b04990006c003400df048b0037c01bc019704690065c11ac0197047d0065c11b4019700650065c030c019706670065c10fc019700710065c01b4019700a10065c121c0197064902444030e000600c3824b8030e01ba00c382278030e049600c382d38030e0ac600c382688030e0b6600c382468030e099600c3835d8030e096e00c3825d8030e097e00c382618030e098e00c382668030e09a600c3826b8030e09b600c3826f8030e09c600c382738030e09d600c383088030e09de00c382798030e09ee00c382f28030e094600c382938030e0c4e00c382928030e0d4600c382898030e0bc600c382f08030e0bbe00c380818030e020a00c3810d8030e018600cb82438032e0b8a00cb833d8032e087e00cb81598032e091200cb80228032e017a00cb82818032e018a00cb82848032e0a1e00cb82838032e09fe00cb827d8032e030200cb829c80152018b04630062c0814018b017901074030e043600c380828030e01ba00c381258030e0b4e00c382b18030e08c600c382f18030e0bc200c382ef8030e00e200c380b28030e005a00c380b08030e09f600c382818030e09fe00c382838030e0a1e00c382848030e0d4a00c381028030e0b0a020e805ec15e4017b057d032a40286000600a1824b8028600e200a1803980286090e00a1812b81212012b0479004ac19ac08f5006f824c801be089e006f8001801be092e006f8125801be0b4e006f82ae801be0ac6006f8231801be08e6006f82f2801be0946006f8293801be0c4e006f8292801be0d46006f8289801be0e02006f8268801be0b66006f8246801be0996006f835d801be096e006f825d801be097e006f8261801be098e006f8266801be09a6006f826b801be09b6006f826f801be09c6006f8273801be09d6006f8308801be09de006f8279801be09ee006f82f1801be0bc2006f82ef801be0b72006f82da801be0b5a006f8310801be0c2a006f8017801be08ea006f823b801be0d82006f837a801be0cd2006f823c801be08f6006f807f801be0366006f810d801be0692006f827d801be0956006f824d801be09fe006f8280801be095a006f827c801be09ea006f8278801be0c26006f8276801be09d2006f8272801be09c2006f826e801be09b2006f826a801be099e006f8264801be098a006f8260801be097a006f825c801be00d6006f824f801be06f6006f8037802560422009581048025608a2009582c38025603060095828480256091200958287802560a0e009582818025602c20095824380256056600958147802560b7e067a8037c000c00df04970037c116400df01c90037c04ac00df01cf0037c049400df04a10037c123c00df00790037c0f9400df02e50037c121400df00730037401e60bca007982d9801e6079e007981e6817b200df04a10037c126400df04850037c1c0c00df00290037c009400df04310037c111c00df03530037c0dac07c9006b803a801ae02f606868006c1294001b00030006c125c001b024b0006c1574001b05a70006c0124001b01f30006c07d4001b011d0006c1264001b04570006c113c001b05630006c11cc001b04d10006c16cc001b048d0006c132c001b06bb0006c12dc001b04bb0006c12fc001b04c30006c131c001b04cd0006c134c001b04d70006c136c001b04df0006c138c001b04e70006c13ac001b06110006c13bc001b04f30006c13dc001b05e50006c128c001b05270006c189c001b05250006c1a8c001b05130006c177c001b05b70006c16d4001b006b0006c11f4001b06210006c1854001b06c10006c19a4001b04790006c13ec001b049b0006c13fc001b000d0037c127c00df01690037c1bac00df008f0037c05ec00df04870037c009c00df02890037c095c00df04850037c00dc00df00830037c06cc0ca5) (ReplayFast.packedGroup 3 0x4df0024c138c009304e70024c13ac009306110024c13bc009304f30024c13dc009305e50024c128c009305270024c189c009305250024c1a8c009305130024c1784009305b90024c16dc009304790024c0254009306210024c01240197073d0065c0a640197068d0065c127c019704530065c12a4019706eb0065c194c019701df0065c1b1c0a0500498268801260b66004982468012609960049835d80126096e0049825d80126097e0049826180126098e004982668012609a60049826b8012609b60049826f8012609c6004982738012609d6004983088012609de004982798012609ee004982ef80126012a00498310801260d820049827d8012609fe0049823c801260bca00498251801260a4e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4982db8012604d2004980248032e0c2a00cb82348032e0c7e00cb80f08032e075204a88024c122c009302690024c00ac009301b30024c0034009300030024c125c009304a50024c092c009304d10024c16cc0093048d0024c132c009306bb0024c12dc009304bb0024c12fc009304c30024c131c009304cd0024c134c009304d70024c136c0093) (ReplayFast.packedGroup 0 0x49824580126001a0049825280126000600498239801260b72))))
def a11 : List (Nat × Nat) := [(6,0x1f00a804981f40ec028), (21,0x2800f8054024c0fa028), (36,0xf806782a012609103e80a004001e), (53,0xb002000fa061027813408201f), (55,0x6782a013e09304880a004201d), (60,0xf1077839019e093), (74,0x39e1b7), (80,0x32415009304480a004201f), (87,0x6782a012608e01f80ec05001e), (94,0x4780b205701f008003e01a), (97,0xa0838416e0a804981f40f205901d80dc05001f), (98,0xbe02000fa07402d80f007601d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67821f8019e0b6e0067814c8019e00560067810d8019e001a006780018019e092e006782528019e0496006782d38019e0ac6006782318019e091a006782518019e0b6a006782948019e08f60067804a8019e04d2006783108019e090a006783608019e00f60067803f8019e0912006782438019e0d26006782df8019e0b8a006781478019e0926006782288019e0732006780f08019e03ca006780f18019e04120067824d8019e0196006782b88019e039a006780e28019e037605908024c122c009300030024c11cc009300490033c121400cf00670068c188401a306150068c11e401a3047b0068c034c01a303a500684034e09a200d382d98034e091a00d382658034e0d7600d3825b8034e097600d3825f8034e098600d382638034e099a00d382698034e09ae00d3826d8034e09be00d382718034e09ce00d382758034e0c2200d382778034e09e600d3827b8034e0bbe00d383608034e09f600d3827f8034e005600d380d98034e001a00d380018034e092e00d382528034e049600d382f28034e094600d382938034e0c4e00d382928034e0d4600d382898034e0bc200d3824f8034e0dd600d380478034e033a00d380cd8034e0d8e00d382bd8140a01a304d10068c16cc01a3048d0068c132c01a306bb0068c12dc01a304bb0068c12fc01a304c30068c131c01a304cd0068c134c01a304d70068c136c01a304df0068c138c01a304e70068c13ac01a306110068c13bc01a304f30068c13dc01a305df0068c122c01a300490068c121401a300670068c188401a306c10068c13ec01a304ff0068c00ac01a301010068c003401a300030068c125c01a304a50068c157401a305e50068c128c01a305270068c189c01a305250068c1a8c01a305130068c178c01a305e10068c16e401a305b70068c034401a705090069c143c01a705070069c140c01a705830069c077c01a7057b0069c079401a704a90069c124c01a7031d0069c18b401a702a50069c0aac01a704890069c121c01a70533001e4034608aa00d180018034608e600d1824580346009200d182428034600ce00d1830a8034608f600d1823c803460c4200d1801580346043600d1807f80346092e00d1825280346049600d182d3803460ac600d18231803460bc200d182ef803460b7200d182db803460b6a00d180658034603fe00d181078034608a200d180ba8034602f200d1824d80346091200d183348034606ee00d1815280346052200d1824c803460dde00d181dc80346053200d1814780346086600d180a180346086a00d182df80346005200d1822780346072600d180028191a0197048b0065c00ac0197021b0065c000c019704970065c12940197024b0065c169c019705630065c118c019704a90065c032c01a304490068c0c5c01a304950068c081401a3020f0068c162401a3031d0068c1c7c01a3053f02494032e095200cb823d8032e08f200cb82458032e005600cb810d8032e001a00cb822e8032e000600cb824b8032e094a00cb81258032e0b4e00cb82b18032e08c600cb82dc8032e0b6e00cb831d8032e0c5a00cb81b88032e054a00cb82068032e091200cb82308032e02f2020e8033c00ac00cf021b0033c040400cf000d0033c000c00cf04970033c129400cf055d0033c178400cf05b90033c16dc00cf04690033c11ac00cf047d0033c078400cf01e50033c02dc00cf046d0033c11bc00cf05030033c0c3c00cf00cb0033c18b400cf00d10033c0a9400cf02ab0033c019c01a704890069c121c01a70533001e40346095200d1801580346043600d180d980346001a00d1822e80346000600d1824b80346094a00d18125803460b4e00d182b18034608c600d18268803460b6600d1824680346099600d1835d80346096e00d1825d80346097e00d1826180346098e00d182668034609a600d1826b8034609b600d1826f8034609c600d182738034609d600d183088034609de00d182798034609ee00d182f280346094600d18293803460c4e00d18292803460d4600d1828980346093e00d18032803460d8e00d180cc80346041e00d180a38034602a200d1823080346093a00d182508034607a2040c8065c1784019704a50065c0034019704690065c0794019705030065c0784019704a90065c11f40197002b0065c06cc019700030065c125c0197024b0065c1344019705b30065c1234019704cb0065c1aec019704b70065c12ec019704bf0065c130c019704c70065c1334019704d30065c135c019704db0065c137c019704e30065c139c019704eb0065c1844019704ef0065c13cc019704f70065c1794019704a30065c149c019706270065c1494019706a30065c144c019704530065c0e9c0197049f0065c0194019706c700cf40126091600498015801260366004980068012600060049824b80126094a004981258012608e600498268801260b66004982468012609960049835d80126096e0049825d80126097e0049826180126098e004982668012609a60049826b8012609b60049826f8012609c6004982738012609d6004983088012609de004982798012609ee004982f280126094600498293801260c4e00498292801260d4600498289801260bc2004980248032e08f600cb830a8032e08d200cb82358032e08fa00cb80f08032e03ca00cb82378032e095200cb82818032e061e00cb8065803460d3e00d1822980346074e00d1824f8034600ca00d183638067a019705e10065c12940197000d0065c11a4019701e50065c140c0197047d0065c122c0197002b0065c06cc019700030065c125c0197024b0065c1344019705b30065c1234019704cb0065c1aec019704b70065c12ec019704bf0065c130c019704c70065c1334019704d30065c135c019704db0065c137c019704e30065c139c019704eb0065c1844019704ef0065c13cc019704f70065c1794019704a30065c149c019706270065c1494019706a30065c144c019705b90065c16dc019706410065c18fc0197049f0065c0194019704530065c1b1c033d) (ReplayFast.packedGroup 3 0x5130033c127c00cf00650033c01d400cf06c700cf40126001a004982528012600060049824b8012608e6004982458012600920067821f8019e00ce008380418032e08f600cb830a8032e08d200cb82358032e03c200cb82548032e074e00cb824f8032e010200cb82438032e0b8a06e08041c10fc010704a50041c000c010704970041c0e94010703a90041c127c010704a90041c0204010701e10041c121c010706e10041c17140925006780248019e087e006782458019e00060067824b8019e08e6006782dc8019e0b6e0067814c8019e0c5a0067803d8019e0c2a0067823d8019e00ce008381348020e093e008380418121200f7046b003dc11f400f7030f02374019e0916006782dc8019e0092))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b30033c000c00cf04970033c092c00cf04d10033c16cc00cf048d0033c132c00cf06bb0033c12dc00cf04bb0033c12fc00cf04c30033c131c00cf04cd0033c134c00cf04d70033c136c00cf04df0033c138c00cf04e70033c13ac00cf06110033c13bc00cf04f30033c13dc00cf05e50033c128c00cf05270033c189c00cf05250033c1a8c00cf) (ReplayFast.packedGroup 1 0xcf05e10033c129400cf000d0033c11a400cf01e50033c140c00cf047d0033c00ac00cf))))
def a12 : List (Nat × Nat) := [(36,0x4e81f00a804981f405001e), (51,0x1b707c038015009303e817805001f), (61,0x6dc17e09f), (105,0x1c507c038015009303e813c050020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd382508034e084200d381e88105a016b0475005ac165c016b0477005ac1794016b04a3005ac149c016b0627005ac1494016b0521005ac178c016b05b1005ac0704016b0499005ac19a4016b037b005ac0d24016b049b005ac1454016b0123005ac0484016b0517005ac146c016b051d005ac148c016b0519005ac19dc016b05eb005ac0d34016b03d9005ac04e4016b0679005ac10d406e90061822b8018608b200618097801860936006183348018606ee0061824c80186038200ca8027c1144009f04a50027c0034009f01eb0027c115c009f00670027c0194009f002b0027c086c009f01050027c0404009f00030027c125c009f024b0027c169c009f055d0027c158c009f04630027c11cc009f04d10027c16cc009f048d0027c132c009f06bb0027c12dc009f04bb0027c12fc009f04c30027c131c009f04cd0027c134c009f04d70027c136c009f04df0027c138c009f04e70027c13ac009f06110027c13bc009f04f30027c13dc009f05e50027c128c009f05270027c189c009f05250027c1a8c009f05130027c178c009f05df0027c013c00c3047d0030c188400c306150030c1b0400c3047b0030c13ec00c304ff0030c141c00c3050f0030c142400c301750030c161c00c3049b0030c084400c306690030c0ddc00c304590030c126400c301c100654013e0006004f824b8013e08e6004f82688013e0b66004f82468013e0996004f835d8013e096e004f825d8013e097e004f82618013e098e004f82668013e09a6004f826b8013e09b6004f826f8013e09c6004f82738013e09d6004f83088013e09de004f82798013e09ee004f82f28013e0946004f82938013e0c4e004f82928013e0d46004f82898013e0bc6004f82ef8013e0b72004f82da8013e08da004f82378013e01ae004f83398013e08d2004f82358013e016e004f800f8013e008a004f802780186091200618284801860ba60061828780186051e006182838018605660061827f80186090e0061827d801860a6e003c800fc10f4003f005f000fc007c00c1006780328019e08aa006780418019e00560067810d8019e03fa006780848019e020a006780068019e08ba006780018019e092e006782528019e0496006782d38019e0aba006782b18019e08c6006782398019e091a006782518019e08f20067824e8019e0c2a006782348019e08d60067823e8019e03c2006780f28019e03c60067806e8019e016e0067805a8019e08da006782378019e0952006780618019e0622006780f68019e00ce00d3806980386042200e1823080386019200e1820980386081a00e182108038608b600e181ed80386094200e1824880386015206428069c114401a704570069c12a401a700030069c11cc01a704790069c185401a7047d0069c11b401a704970069c11a401a700dd0069c127401a704550069c10f401a7048d0069c128c01a704590069c04bc01a705950069c126c01a703770069c032c01a701cb0069c070c01a7048f0069c164401a706230069c06fc01a700d10069c017c01a700450069c122401a702610355403460b0a01928065c1284019704210065c0f4407cd006782368019e087a006782318019e041e006781048019e0d2e006781028019e0406006782ca8019e00be006782c88019e037e01928032c020c00cb002b0032c086c00cb01fd0032c06cc00cb000d0032c117400cb00030032c125c00cb04a50032c092c00cb05a70032c157400cb05630032c118c00cb04730032c134400cb05b30032c123400cb04cb0032c1aec00cb04b70032c12ec00cb04bf0032c130c00cb04c70032c133400cb04d30032c135c00cb04db0032c137c00cb04e30032c139c00cb04eb0032c184400cb04ef0032c13cc00cb04f70032c179400cb04a30032c149c00cb06270032c149400cb06a30032c144c00cb05e10032c127c00cb00750032c019c00cb04790032c185400cb04690032c11ac00cb047d0032c078400cb01e50032c11bc00cb00650065c12a4019705030065c0c44019701ed0065c1b1c0197020f0065c0824019701990065c1184019701dd0065c104c0197040d0065c0f740941006780018019e092e0067824f8019e00ea006780698019e03160067803381882010700030041c125c010704730041c020c019706210065c1854019704790065c11ec019700cb0068c0e8c01a3049f0068c01d401a500cb82688032e0b6600cb82468032e099600cb835d8032e096e00cb825d8032e097e00cb82618032e098e00cb82668032e09a600cb826b8032e09b600cb826f8032e09c600cb82738032e09d600cb83088032e09de00cb82798032e09ee00cb82ef8032e010600cb83108032e0d8200cb827d8032e09fe00cb80018032e08e600cb830a8032e08f200cb823d8032e06ca00cb81b08032e08a600cb821e8032e005600cb81178032e043600cb80828032e001a00cb824b8032e094a00cb81258032e0b4e00cb82b18032e08c600cb82f28032e094600cb82938032e0c4e00cb82928032e0d4600cb82898032e0bc600cb82f08032e095200cb80ef8032e01ca00cb82818032e0a0e00cb82878032e0a1200cb80ff8032e041e00cb81088032e044a00cb82288032e02ea00cb80bc8032e0b1200cb822c8032e026e00cb824d8032e091200cb802e8032e06ba00cb80398032e04ba04848041c114c0107043d0041c00ac010701050041c0034010704a50041c000c010704970041c11a40107046b0041c11f4010701e10041c0374010700b70041c11b40107046f0041c12a4010700670041c0e8c0107049d0041c01640107005b0041c017c010700830065c0054019700450065c1214019702b502444016600560059810d80166094a0059800180166092e005980398016600b204848041c11b40107043d0041c00ac0107021b0041c0414010700030041c125c010704a50041c092c010705a70041c158c010704630041c016c0107005f0041c0054010700450041c1a5c010704850041c12240107020f0041c0844010700090041c04bc0935) (ReplayFast.packedGroup 3 0x4f80068013e0b3a004f82548013e00ce004f80328013e0106004f80158013e0436004f809d8013e08ba004f80018013e092e004f82528013e0496004f82d38013e0ac6004f82318013e08e6004f82688013e0b66004f82468013e0996004f835d8013e096e004f825d8013e097e004f82618013e098e004f82668013e09a6004f826b8013e09b6004f826f8013e09c6004f82738013e09d6004f83088013e09de004f82798013e09ee004f82f18013e0bc2004f82ef8013e009e00618281801860ad6006182b780186031e006182c08018603ca0061827d801860a12006182348018609fe00618310801860c2a006182828018608f600618286801860a2200618030802d6042200b58230802d6016a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x59d0027c013c00c3020f0030c082400c305a50030c165400c305910030c06e400c30061005ac11a4016b046b005ac11f4016b00dd005ac02dc016b0697000f401860b2a0061822c8018608ae006180018018608e600618310801860c2a0061823a801860d820061837a8018608f600618030802d6038200b580e4815a200c304a10030c0dfc0195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4a90027c019c009f00650027c00ac009f021b0027c0414009f000d0027c000c009f04970027c1294009f024b0027c169c009f05630027c118c009f048d0027c128c009f) (ReplayFast.packedGroup 0 0x9f))))))
def a13 : List (Nat × Nat) := [(15,0x47809e03e010007c034016), (39,0xf8054024c0fc07d03480a004001f), (44,0x7c02ec15009303e80a004201f), (50,0x3e01c00a804981f405001f), (51,0x7c02a012607d02700a004001f), (65,0x3e01be0a804981f405001f), (104,0xaf03780fc06002f81740ac04e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29807f800a6001a0029822f800a600060029824b800a608e6002982dd800a60b72002982db800a60b6a002982d8800a60b5e00298316800a60d0200298229800a6074a002981d3800a6086a0029823d800a6093a00298254800a604de0029830a800a6047a0029835b800a60ce200298234800a608d60029823e800a603a2002982aa800a60b8e00298236800a6094200298349800a60cc600298214800a608720029822e800a6016e0029817a800a605aa0029837f800a60932002980a1800a6000a00298372800a6007e0029801480196089e00658299801960866006581fd801960912006582e080a4a00c3048b0030c000c00c304970030c11cc00c305b90030c16dc00c3073d0030c11ec00c3049d0030c185400c3007b0030c18b400c306cf0030c114c00c303a70030c124400c304a90030c08f400c301db033840166045e005980d980166001a0059800180166092e005982dc801660b6e0059821f80166005600598024801660c42005982358016608fa0059803d8016608de00598316801660d020059802b8016608a60059813380166093a0059824880166009e0059824f80166074e0059825480166047a005980ed819c2009f002b0027c10fc009f00030027c125c009f05b90027c16d4009f007d0027c0204009f04890027c1a0c009f05d30027c09dc0525004980068012600560049821f8012600060049824b8012608e600498268801260b66004982468012609960049835d80126096e0049825d80126097e0049826180126098e004982668012609a60049826b8012609b60049826f8012609c6004982738012609d6004983088012609de004982798012609ee004982f280126094600498293801260c4e00498292801260d4600498289801260bbe004982dc801260b6a004983608012608fe0049827d8012608f20049823d8012609fe00498037801260e7a0049824480126093e004981288012601020049837580126011e00498243801260d06004982e68012604ae0049833d80126093200498227801260c2e004980d1801260936004982288012604ba02908015c10fc005700030015c125c005704850015c01fc005704870015c17340d25000d801580036001a0049808780122001b00030006c125c001b05b70006c16d4001b00650006c0034009f043f0027c01c4009f006d0027c01cc009f00590027c121c009f04890027c1214009f046f0027c0024009f047d0027c126c009f06210027c185c009f04990027c0284009f038d014440036087a000d801580036045e000d810d80036020a000d80068013e0006004f824b8013e094a004f81258013e0b4e004f82b18013e08c6004f82398013e09a2004f82d98013e091a004f82658013e0d76004f825b8013e0976004f825f8013e0986004f82638013e099a004f82698013e09ae004f826d8013e09be004f82718013e09ce004f82758013e0c22004f82778013e09e6004f827b8013e0bca004f82518013e0a4e004f83138013e0a4a004f83518013e0a26004f82f18013e0bc2004f82ef8013e00ce004f80278018608ca006180f08018603be006180c88018601ca00618234801860a0600618310801860c2a006183608018608f60061827d8018609fe00618283801860a1e006182848018603fe0061810780186044a006182c480186026e005c8027c00ac009f021b0027c07f4009f000d0027c000c009f04970027c1294009f024b0027c169c009f055d0027c158c009f04630027c1344009f05b30027c1234009f04cb0027c1aec009f04b70027c12ec009f04bf0027c130c009f04c70027c1334009f04d30027c135c009f04db0027c137c009f04e30027c139c009f04eb0027c1844009f04ef0027c13cc009f04f70027c1794009f04a30027c149c009f06270027c1494009f06a30027c144c009f05e30027c1784009f05df0027c013c00c301ed0030c15ec00c305030030c0184010706210041c1b04010704fb0041c13fc010705070041c143c010705090041c020c016b0209005ac161c0421008382f18020e0bca008382518020e0a4e008383138020e0a4a008383518020e0a26008382f08020e001a008382528020e0b4e008380018020e092e008382ae8020e0056008380fe8020e0496008380278020e03da008382bd8020e0a06008382688020e0b66008382468020e09960083835d8020e096e0083825d8020e097e008382618020e098e008382668020e09a60083826b8020e09b60083826f8020e09c6008382738020e09d6008383088020e09de008382798020e09ee008382ef8020e00c2008383108020e0d820083827d8020e09fe008382838020e0a1e008382848020e08e60083830a8020e08f6008382278020e00ca0083822a8020e010600b5810d802d60ac600b58231802d6016a00c381078030e08a200c380978030e02f200c3824d8030e091200c383348030e06ee00c3824c8030e077200c380b58030e05660486805ac1294016b05a7005ac000c016b0497005ac1574016b002b005ac07f4016b024b005ac013c016b01ed005ac0184016b0621005ac11d4016b0599005ac178c016b05e5005ac128c016b0527005ac189c016b0525005ac1a8c016b0513005ac1784016b000d005ac15ec016b0503005ac1344016b05b3005ac1234016b04cb005ac1aec016b04b7005ac12ec016b04bf005ac130c016b04c7005ac1334016b04d3005ac135c016b04db005ac137c016b04e3005ac139c016b04eb005ac1844016b04ef005ac13cc016b04f7005ac177c016b06c1005ac13ec016b04ff005ac141c016b050f005ac1424016b0067005ac1c74016b06f5005ac12a4016b0105005ac1174016b05bb005ac16e4016b0529005ac1184016b05a5005ac0814016b058f005ac1254016b00b50061c124c018703110061c1ae4018705bf0180402d6087a00b580f1802d601ba00b582c8802d6003e00b5802e802d6036a00b58019802d6003206248030c019400c3002b0030c129400c304690030c11ac00c3047d0030c030c08d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xff0014c0034005300030014c125c005304730014c1344005305b30014c1234005304cb0014c1aec005304b70014c12ec005304bf0014c130c005304c70014c1334005304d30014c135c005304db0014c137c005304e30014c139c005304eb0014c1844005304ef0014c13cc005304f70014c1794005304a30014c149c005306270014c1494005306a30014c144c005305df0014c16e4005305b70014c0184005304850014c00a400cf007b0033c188400cf06150033c1b0400cf04790033c11ec00cf04fb0033c0e9400cf04ff0033c0a6400cf04350033c09b400cf03630033c124400cf00a70033c008c00cf03b50033c107400cf04a90033c1cdc00cf046700324008e090a002381c58008e071e0023824c8008e090e002380a18008e000a00228032c134400cb05b30032c123400cb04cb0032c1aec00cb04b70032c12ec00cb04bf0032c130c00cb04c70032c133400cb04d30032c135c00cb04db0032c137c00cb04e30032c139c00cb04eb0032c184400cb04ef0032c13cc00cb04f70032c177c00cb007b0032c188400cb06c10032c13ec00cb04ff0032c000c00cb04730032c185400cb04790032c112400cb05e50032c128c00cb05270032c189c00cb05250032c1a8c00cb05130032c178c00cb05e10032c119400cb01db0032c088c00cb02250032c080400cb01ff0032c125400cb05090032c0c3c00cb050f0032c124c00cb05070032c07a40a0500298242800a600b200298117800a60202) (ReplayFast.packedGroup 0 0x5304550014c122c005300590014c08bc0053))))
def a14 : List (Nat × Nat) := [(6,0xf8054024c0fa028), (17,0x8803e41c20d9054024c12004f01800a004000e), (20,0xa083841500a004981f405001e), (21,0x1f20a80498240050021), (36,0xe2858015009f04981f4050021), (39,0x7c82ec1500930478184050021), (44,0x50415009f04981f4050021), (48,0x17e07082a014009304881f405001e), (50,0x5f817e0a804f824c10007f03e817805e028)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43b0013c05fc004f039d0013c012c004f05430013c152c004f05330013c14e4004f02090013c083c004f04870013c13ec004f04590013c1184004f04ff0013c009c00a705090029c143c00a705070029c140c00a700850029c113400a700a10029c11ac00a7047d0029c01ec00a7046d0029c1a5c00a702010029c014c016b04a9005ac10cc016b0129005ac0fb4016b049b005ac0d74016b044b005ac02d40187049d0061c1774018701450061c181c018704a10061c106c082900b582dc802d60b6e00b581d4802d60c7600b581b381032014300030050c11cc014306210050c1854014306eb023c4009e001a002782e68009e08c6002780018009e092e0027824f8009e04a2002780bf8009e0ac6002781078009e018a002782c58009e08da002780cf8009e08fa002782278009e004e067a8025c127c0097017f0025c10ec009700030025c125c009702510025c158c009704630025c1344009705b30025c1234009704cb0025c1aec009704b70025c12ec009704bf0025c130c009704c70025c1334009704d30025c135c009704db0025c137c009704e30025c139c009704eb0025c1844009704ef0025c13cc009704f70025c1794009704a30025c149c009706270025c1494009706a30025c144c009705e30025c1784009705df0025c197c009700550025c020c009704fb0025c13fc009700a10025c140c009705070025c143c009705090025c1ca40097004b005ac1634016b020d005ac11b4016b019d005ac067c016b0129005ac11f4016b011b005ac126c016b0621005ac19a4093100a1824f8028602fe00a1800180286092e00a181288028608e600a1804280286014200b58310802d60c2a00b58375811e20143049f0050c000c014304970050c09440143017f0050c02140143044d0050c10cc014305e30050c10ec014304630050c177c0143039d0050c0034014305630050c16e4014305b70050c11ac0143047d0050c01ec0143007f0050c171c014306970050c083c0143020d0050c154c014304590050c04a40143049b0050c0d740143035b0050c0284016b0485005ac0a9c016b062d005ac19ec016b0453005ac113c033d00a182e38028608be00a182f2802860b6600a180a380286029e00a180a880286093a00a1824c80286094200a181aa80286072200a181a380286078600a182f68028607de03f88042c0674010b057900cc40046088a0011800880216014e0085804280272010700030041c125c010705630041c118c010706c10041c16ac010706210041c083c01070697023e400a609160029802c800a6045e0029810d800a6021a00298085800a6021200298081800a6020200298006800a600060029824b800a60ac600298231800a608e600298268800a60b6600298246800a609960029835d800a6096e0029825d800a6097e00298261800a6098e00298266800a609a60029826b800a609b60029826f800a609c600298273800a609d600298308800a609de00298279800a609ee002982f2800a6094600298293800a60c4e00298292800a60d4600298289800a60bc6002982f0800a60bbe002982dc800a60b6e002980148020e055e008381528020e0556008382428020e0912008382438020e0a66008380508020e08f20083830a8020e08d20083823e8020e0c820083803f8020e010600b58236802d608de00b5821a802d60a0600b58248802d601aa00b58040802d6014e00b58284802d60a1e00b58283802d609fe00b5827d802d60b5600b580c0802d600aa00b5834b802d6018e00b58107802d6013a00b5811e802d6088200b5834e812a20143048b0050c00a4014302ab0050c121c014302a50050c1224014305330050c0abc014304850050c01640143022f0050c086c0143010d0050c042c014301030050c0404014300ff0050c000c014304970050c158c014304730050c1344014305b30050c1234014304cb0050c1aec014304b70050c12ec014304bf0050c130c014304c70050c1334014304d30050c135c014304db0050c137c014304e30050c139c014304eb0050c1844014304ef0050c13cc014304f70050c1794014304a30050c149c014306270050c1494014306a30050c144c014305e30050c1784014305df0050c005c014304910050c020c014306210050c1854014306c10050c11ec014304fb0050c09b4014304ff0050c1b44014304490050c0c64014303130050c0c7c014304930050c1254014304a90050c02040143023d0050c1cdc014302010050c18cc014305090050c07a40143050f0050c141c0a05008380018020e092e008382438020e0ab6008382448020e0a66008382b18020e08c6008382688020e0b66008382468020e09960083835d8020e096e0083825d8020e097e008382618020e098e008382668020e09a60083826b8020e09b60083826f8020e09c6008382738020e09d6008383088020e09de008382798020e09ee008382f28020e0946008382938020e0c4e008382928020e0d46008382898020e0bc6008382f08020e0bbe008382348020e08fa0083804a8020e08da008382378020e0a7e0083803f8020e0a06008380408020e0a12008382878020e0a0e0083827f8020e09f6008382d58020e0302008382a68020e00a20083802a8020e0a7a008382198020e00160083834b8020e091e008381058020e0c46008381638020e08b202ce8040c05e40103004b002a401fe08d2007f823e801fe08da007f829f801fe0006007f824b801fe01aa007f8243801fe0ab6007f8006801fe0062007f801e801fe0af6007f82bc801fe0182007f8031801fe0882069c8039c1c0400e705e30039c178400e705df0039c13f400e705010039c13ec00e7056b0039c15b400e705030039c142400e7050f02834005e090a001782458005e0b72001782db8005e0b62001782d78005e088a0017800b801ce00ce00738310801ce0c8200738335809ba00cf00030033c125c00cf04850033c029c00cf00170033c049c00cf013f0033c050c00cf049b0033c19a40931) (ReplayFast.packedGroup 3 0x4b82da8012e0526004b83558012e0542004b81518012e08a2004b82438012e090a004b80a38012e033a004b80cc8012e011e004b80b18012e09fe04fa8013c000c004f04970013c00a4004f049f0013c0944004f048b0013c0164004f022f0013c086c004f01b30013c0434004f01030013c0404004f000d0013c158c004f04630013c1344004f05b30013c1234004f04cb0013c1aec004f04b70013c12ec004f04bf0013c130c004f04c70013c1334004f04d30013c135c004f04db0013c137c004f04e30013c139c004f04eb0013c1844004f04ef0013c13cc004f04f70013c1794004f04a30013c149c004f06270013c1494004f06a30013c144c004f05e30013c1784004f05df0013c16c4004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b824f8012e09a2004b82d98012e091a004b82658012e0d76004b825b8012e0976004b825f8012e0986004b82638012e099a004b82698012e09ae004b826d8012e09be004b82718012e09ce004b82758012e0c22004b82778012e09e6004b827b8012e0bca004b82518012e0a4e004b83138012e0a4a004b83518012e0a26004b82ef8012e0b72) (ReplayFast.packedGroup 0 0x12e0912))))
def a15 : List (Nat × Nat) := [(8,0x97010407c03701780a8022007), (11,0x880384150093048013c05e028010007803a019), (19,0x50415009303e80a003c01d), (20,0x5041c20a804981f405001e), (37,0xb003801780a804f824c11808002780a004001c), (51,0x7142200a8049824009e02f014008003a019), (57,0x1bc0d62093), (63,0xdb85f826c118054026012607d02b80a0040014), (64,0x11c04e01f40b603c01d808003a014), (65,0x17c054024c10007d02e015405001b), (66,0xb0038010006102e015c0a0020), (80,0x36c0a804981840a2028)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44f0045c059c011704990045c0f0c011703f50045c0fe40117041b0045c1174011704a90045c1b7400c500318029800c6093a00318001800c6092e00318234800c608fa00318236800c601aa00318006800c608d6003182e3800c609160031803d800c600520031824f800c604a20031802c800c6045e0031810d800c603660031822f800c60ac600318231800c60b72003182db800c60c7e0031831d800c608a600318254800c600c6003180ce800c6033e00318100800c608ba003180a7800c602a200318227800c6041e0031824c800c60942003182a9800c6078603f88012c000c004b04970012c111c004b00b10012c029c004b00ad0012c1284004b04910012c123c004b02c70012c0f2c05a1000180138000609120001801480006093e000182458000600b20001811780006021a0001808380006020200018231800060bc6000182ef80006000200258012800c604ca03a08012c122c004b01010012c041c004b010d0012c08bc004b00590012c00a4004b049f0012c009c004b00010012c014c004b049d0012c1224004b047d0012c11bc004b05d30012c11b4004b000d0012c11ac004b05c70012c000c004b04970012c0944004b021b0012c06cc004b01710012c03fc004b05630012c118c004b04d10012c16cc004b048d0012c132c004b06bb0012c12dc004b04bb0012c12fc004b04c30012c131c004b04cd0012c134c004b04d70012c136c004b04df0012c138c004b04e70012c13ac004b06110012c13bc004b04f30012c13dc004b05e50012c128c004b05270012c189c004b05250012c1a8c004b05130012c178c004b05e10012c177c004b05bb0012c16e4004b05b50012c0a3c004b02a10012c098c004b04870012c1214004b00310012c057c004b01670012c058c004b05030012c1264004b04fb0012c13fc004b05070012c143c004b05090012c0814004b020f0012c0834004b05490012c154c004b04590012c170c004b00250045c111c011700b10045c029c011704a10045c1244011703c30045c0df4011703d501f240096090a002582198009608fa002582378009608da0025824f800960916002582f18009601160025806380096004a008d8226802360296008d80cb802360936008d80b78023604c2008d8225802360dee035e8012c16e4004b05b70012c0094011b019d0046c10d4011b0453031f4022e0866008b82348022e08fa008b82368022e0a7e008b80018022e092e008b806a8022e093e008b83228022e019e008b82478022e0b1a008b81308022e033a008b80a58126a006304850018c122c006301010018c041c0063010d0018c08bc006300590018c00a40063049f0018c009c006300010018c10cc006300530018c1274006300030018c125c006304690018c11f40063046d0018c0354006305550018c1224006302510018c06cc006301090018c0034006305630018c16e4006305b70018c06640063019f0018c11340063014f0018c05440063014b0018c114c006304990018c12840063049b0018c18fc006303c30018c0984006304350018c09b40063048f0018c1244006300ad0018c18a40063008b0018c0bac006304590018c026c0063045b01f2400060866000182448000608fa00018237800060ba6000182368000608d20001800180006092e000182b1800060b660001824680006099600018268800060bca00018251800060a4e00018313800060a4a00018351800060a26000180398000609f20001827a8000609e2000183098000609da000182748000609ca000182708000609ba0001826c8000609aa00018267800060992000182628000609820001825e8000609720001835d80006096e0001825d80006097e0001826180006098e000182668000609a60001826b8000609b60001826f8000609c6000182738000609d6000183088000609de000182798000609ee000182f0800060b72000182da800060b62000182d7800060b5a00018228800060d8e0001836d80006051e0001828180006091e000181508000604c6000182438000600fe000182428000602be00018018800060a8e0001829a80006015a0001837280006095600018322800060002008d825680236011a00b58257802d6096600b5825a812c200a700270029c122400a7047d0029c11bc00a705d30029c000c00a704970029c00a400a7049f0029c094400a7048b0029c016400a7021b0029c06cc00a705630029c134400a705b30029c123400a704cb0029c1aec00a704b70029c12ec00a704bf0029c130c00a704c70029c133400a704d30029c135c00a704db0029c137c00a704e30029c139c00a704eb0029c184400a704ef0029c13cc00a704f70029c179400a704a30029c149c00a706270029c149400a706a30029c144c00a705e10029c16e400a705b50029c012c00a70053005ac024c016b00b50061c1144018706c70061c0a3c018705030061c0a84018701870061c121c0187015f00cd402d608c600b582ef802d6041e00b580ce802d60b5600b58047802d609fe04fa8049c051c0127013d0049c12140127025d024d4014e0916005380d98014e00b2005380148014e00060053824b8014e093e005381288014e004e005382448014e08fa005382378014e0ba6005380258014e08d6005382368014e08d2005382408014e001a005382318014e0bc6005382ef8014e0b72005382db8014e0b6a005382d88014e0b5e005382308014e0402005383258014e09520053834e8014e00a60093824d8024e02f60093809e8024e033a009381d08024e08a6009381478024e0c7e009381318024e086a0093816b809ba00a7047d0029c11b400a7046f0029c032400a7048b0029c06cc00a700590029c00a400a700030029c125c00a7049f0029c094400a700270029c122400a705d30029c012c00a704330029c041c00a700ff0029c158c00a705b90029c16dc00a7025d0029c098400a704850029c123c00a701470029c02b400a700930029c009400a702070029c10d400a7019d0029c114c0c7d) (ReplayFast.packedGroup 3 0x8b826b8022e09b6008b826f8022e09c6008b82738022e09d6008b83088022e09de008b82798022e09ee008b82f28022e0946008b82938022e0c4e008b82928022e0d46008b82898022e0bbe008b82a98022e0b56008b827d8022e09fe008b804580236033e008d836e802360952008d820d81a12011704d10045c16cc0117048d0045c132c011706bb0045c12dc011704bb0045c12fc011704c30045c131c011704cd0045c134c011704d70045c136c011704df0045c138c011704e70045c13ac011706110045c13bc011704f30045c13dc011705df0045c16ac011704fb0045c13fc011705530045c00340117045f0045c1794011704a30045c149c011706270045c1494011706a30045c144c0117))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4970046c11a4011b047d0046c11b4011b00d50046c11bc011b000d0046c0804011b00c90046c12a4011b009d0046c11040d39008b82438022e001a008b82e38022e0006008b824b8022e093e008b81288022e08be008b82688022e0b66008b82468022e0996008b835d8022e096e008b825d8022e097e008b82618022e098e008b82668022e09a6) (ReplayFast.packedGroup 0 0x11b04910046c000c011b))))
def a16 : List (Nat × Nat) := [(0,0x1b70a084e815009304681f405001e), (18,0xcd05e02ec15009304600c4050011), (24,0x36e141054024c11c07d02e00a003c011), (41,0xdb850415009303e813c05001e), (69,0x5f82c00f107002dc15009804981f40ea05c01f00ec050020), (70,0x36e12e05702a012607d03d80c005000e), (73,0x54027412608d030814409e028)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x418237801060cce0041802780106087e029a8013c122c004f000d0013c000c004f04970013c158c004f04730013c16e4004f05b70013c009c008300410030c124400c300590030c121400c3002b0030c018400ef06d1003bc18b400ef026d003bc0e9c00ef047b003bc12a400ef0615003bc08f400ef0469003bc155400710061803d8018604e60061830a801860e1a006181d2811ea00b3048b002cc000c00b30473002cc00a400b306cf002cc11ec00b3007b030a40106004e0041800b801060916004180068010600060041824b801060ac6004182318010608e6004182f2801060b76004182dc801060b6e004182da801060b66004180208016609520059811e8016601c600598029801660052005980308016608f60059811a801660c2a005982348016608d60059823e8016600f6005982aa801660b8e005982368016608de005983168016601f20059810080166088e005980528016601520059810780166041a00598247801660942005982a98016608b200598311801660852005981c4801660b86005981ef8016607c6005982de801660c9a0059833280c0a00a7000d0029c000c00a704970029c158c00a704850029c00ac00a700a7007a40106001a0041800180106092e004182b18010608e6004182dc801060b6e004181d3801060c5a004182248010600f60041818e801060c2a004182498010608f6004182aa801060e7a0041824280106005600418053803ea004f048b0013c0034004f00030013c125c004f05630013c16ec004f05b70013c10fc004f02af0013c0aac004f04850013c121c004f055b0013c00e4004f023d0013c009c008304a90020c1244008300a70020c03ec008304490020c036c008304930020c171c008303ed0178400e600060039824b800e6006e00398234800e60cce047c8013c122c004f029f0013c0034004f00030013c125c004f04730013c119c004f024f0013c08f4004f04a10013c12a4004f031f0013c0f4c004f005303684005e0916001780068005e00060017824b8005e0ac6001782398005e08a2001780138005e08ce001781288005e049e0017811e8005e093e001782508005e0952001781d38005e00620017821f8005e055e001781528005e0556001782428005e0912001782438005e0306001782ad8005e0a660017824d8005e0706001781dd8005e089e001781c58005e0932001780028005e0072001780208005e002e005982488016607a60059802980166063e06d08029c0a5400a7026d0029c11ec00a7040f0029c185400a703ed02354005e00060017824b8005e0ab6001782428005e08e6001780538005e002e0053807d8014e08f20053806d8014e08d206148018c0e9c006305b90018c16dc006305b10018c16bc0063062d0018c0a64006303b70018c0c7c006304350018c0dfc0063038901374009e08a2002782458009e001a002780018009e092e002782b18009e0b72002782db8009e004e00318234800c608d60031823e800c6012a0031803d800c60aaa003182e3800c608da00318237800c60cce0031806a800c6087e00318015800c601f200318316800c60d020031821b800c6088e00318133800c6009e00318248800c6093e00318052800c6015200318030800c6074e00318247800c609420031811a800c6095200318311800c60852003181c4800c60402003181d9800c60dfe003181c7800c6090e00318356800c600ee0031836c809f2004f04510013c0034004f00030013c11cc004f06210013c1854004f047b0013c009c0063049b0018c185c006301830018c05ec006304990018c12240063049f0018c0e2c0063037b0018c0a94006303a501dc4009e0006002782398009e0c2a0027823d8009e0c42002782288009e092e002782b18009e0cd200278013800c602fe0031824f800c6005200318242800c60dde0031801b800c60cfe003182ad800c6055604868014c0abc0e79002783108009e0cd2002782dc8009e0b6a002782448009e004e0029801b800a6090a00298151800a604ba02908013c1224004f00030013c125c004f05b90013c16dc004f05b50013c153c004f055b0013c121c004f064f0013c0a84004f06ef0013c09740521000182458000600060001824b8000608e600018268800060b66000182468000609960001835d80006096e0001825d80006097e0001826180006098e000182668000609a60001826b8000609b60001826f8000609c6000182738000609d6000183088000609de000182798000609ee000182f280006094600018293800060c4e00018292800060d4600018289800060bc2000182ef8000603660001802c8000600520001824f8000604a2000180008009e0c420027830a8009e0142002783608009e08f20027827d8009e09fe002780478009e033a002780cd8009e02f6002783638009e0936002782818009e0cd2002780ad81262000300270000c1224000300030000c125c000300290000c127c000302510000c122c000300590000c08bc0003021b0000c06cc0003010d0000c0424000301010000c158c000304630000c1344000305b30000c1234000304cb0000c1aec000304b70000c12ec000304bf0000c130c000304c70000c1334000304d30000c135c000304db0000c137c000304e30000c139c000304eb0000c1844000304ef0000c13cc000304f70000c1794000304a30000c149c000306270000c1494000306a30000c144c000305e30000c1784000305df0000c16e4000305b50000c11a40003046b0000c11f40003046d0000c11bc000300d50000c14fc000305d30000c014c0003049d0000c0004006302930018c1aac006302a10018c0a8c006304510018c0e84006304850018c009400630031003fc10d400ff026d003fc023400ff020f003fc083400ff054b003fc16ac00ff008b003fc01fc013704fb004dc1284013702e9004dc140c013704ff004dc072c01370151004dc141c0137048f004dc06740137050f004dc14240137058d004dc033c01370459004dc110c05a1) (ReplayFast.packedGroup 3 0xb83138002e0a4a000b83518002e0a26000b82ef8002e0b76000b82dc8002e0b6e000b80208002e0c42000b830a8002e0142000b83608002e08f2000b823d8002e09f6000b81368002e09fe000b814d8002e052e000b831d8002e011e000b821f8002e06de000b82548002e0ca6000b80d48002e043a000b80278002e0a86000b82a28002e0ab6000b81078002e090e000b82308002e0402000b81508002e054e000b824a8002e0912000b80288002e090a000b817e8002e0016006181638123a009f00030027c125c009f00390027c03dc009f00f30027c1214009f00d90027c037c009f04950027c00840925004182458010600060041824b801060b72004182db8010608d20041823e801060aaa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb81288002e002e000b82458002e001a000b82b18002e08c6000b82398002e09a2000b82d98002e091a000b82658002e0d76000b825b8002e0976000b825f8002e0986000b82638002e099a000b82698002e09ae000b826d8002e09be000b82718002e09ce000b82758002e0c22000b82778002e09e6000b827b8002e0bca000b82518002e0a4e) (ReplayFast.packedGroup 0 0x2e088a000b80018002e092e000b80138002e093e))))
def a17 : List (Nat × Nat) := [(0,0x5042740a804981f405001e), (5,0xa002f815e0a804981f405001e), (11,0x50015009303e817405001e), (19,0x5001c20a804981f405001e), (20,0xe1067827c126091), (24,0x2000ff07883841b80a004f824c0c001e), (28,0x140054024c10003c01c00a0040011), (32,0x36e14007c82f8150093040018405001e), (39,0x1b60a003b817c0a804982000fe03c01c00b8050020), (41,0x140054024c12008003e80f805e028), (44,0x38415e0a8049824405001e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5180828014604a20051803a80146087a005182b1801460b660051824680146099600518268801460bca00518251801460a4e00518313801460a4a00518351801460a26005180398014609f20051827a8014609e2005183098014609da005182748014609ca005182708014609ba0051826c8014609aa00518267801460992005182628014609820051825e8014609720051835d80146096e0051825d80146097e0051826180146098e005182668014609a60051826b8014609b60051826f8014609c6005182738014609d6005183088014609de005182798014609ee005182f0801460b5a0051820d8014607a20051820a8014608c20051817d801460092005182288014602fe005180bd801460d8e005183558014609120051836d801460936005182818014608660051812e80146091e0051801a80146090a005180568014600be0051802d80146018e00518381801460c8a00518256801460a7604aa8024c11540093045f0024c118c0093019f0024c083c0093044f0024c154c07f5002780d98009e002e0027823e8009e08de002780068009e08d6002782e38009e0002002780018009e092e002782348009e01ba002780828009e04a20027803a8009e08aa0027822f8009e09a2002782d98009e091a002782658009e0d760027825b8009e09760027825f8009e0986002782638009e099a002782698009e09ae0027826d8009e09be002782718009e09ce002782758009e0c22002782778009e09e60027827b8009e0bca002782518009e0a4e002783138009e0a4a002783518009e0a26002780358009e09360027801380126090a0049802080126033a004980cf80126028a004980a080126089e00498250801260932004981e1801260092005181f680146083603f68024c000c009304970024c0944009301b30024c0004009300750024c1154009300170024c11f40093046f0024c01ac0093049b0024c1794009304a30024c149c009306270024c1494009306a30024c144c009304d10024c16cc0093048d0024c132c009306bb0024c12dc009304bb0024c12fc009304c30024c131c009304cd0024c134c009304d70024c136c009304df0024c138c009304e70024c13ac009306110024c13bc009304f30024c13dc009301050024c11a4009300dd0024c009c009304850024c01040093019d0024c11b40093046b0024c08bc0093043d0024c12a4009306630024c186c009300b70024c04cc00b5004182288010602fe00418244801060ba60041812e81aaa004f04550013c10f4004f05e10013c051c004f00150013c194c004f019b0013c016c004f06c70013c15f40a050021800180086092e002181288008600020021803a8008608aa0021821e80086001a002182b18008608e6002182dd800860b7200218005800860c2a002180178008608f2002182a7800860ab6002182aa8008600c2002180c5800860d720021824980086088a0021822e8008607da002182548008601ca0021800b8008601ea002181188008600c6002183198008604460021824a8008608c20021822d800860042002781808009e0d26002782e980afa002f0001000bc000c002f0473000bc1854002f0479000bc062c002f00a1000bc1884002f0497000bc0944002f0075000bc1154002f04d1000bc16cc002f048d000bc132c002f06bb000bc12dc002f04bb000bc12fc002f04c3000bc131c002f04cd000bc134c002f04d7000bc136c002f04df000bc138c002f04e7000bc13ac002f0611000bc13bc002f04f3000bc13dc002f05e5000bc128c002f0527000bc189c002f0525000bc1a8c002f0513000bc1784002f006b000bc194c002f019b000bc126c002f06c7000bc19a4002f0503000bc056c0931000b82348002e08fa000b82aa8199a0003000d0000c000c000304970000c122c000300010005c043c001701b10005c005c001700270005c127c001702510005c01240017007b0020400060916000180068000600060001824b800060ac600018239800060b72000182db800060002000b800b8002e004e000b824f8002e04a2000b800580146092200518028801de00820077830a801de08f600778030801de006e00778242801de00ca00778134801de087e029a8032c03dc00cb009f00794018600060061824b801860a9e006182aa801860daa04928028c000c00a304970028c094400a305630028c11cc00a304d10028c16cc00a3048d0028c132c00a306bb0028c12dc00a304bb0028c12fc00a304c30028c131c00a304cd0028c134c00a304d70028c136c00a304df0028c138c00a304e70028c13ac00a306110028c13bc00a304f30028c13dc00a305e50028c128c00a305270028c189c00a305250028c1a8c00a305130028c177c00a304490028c01ec00a300530028c188400a306150028c1b0400a304790028c11ec00a304fb0028c09a400a304ff0028c023c00a300490028c08c400a300650028c12a400a3068d0028c0c7400a3043f0028c124c00a30555007b401260bca00498251801260a4e00498313801260a4a00498351801260a26004980018012608e60049830a8012608f200498268801260b66004982468012609960049835d80126096e0049825d80126097e0049826180126098e004982668012609a60049826b8012609b60049826f8012609c6004982738012609d6004983088012609de004982798012609ee004982ef801260c42004983608012609f60049827f80126011e0049805080126092e0049812880126009206528005c000c001704970005c0004001700270005c127c001702510005c005c0017048b0005c158c001704630005c11cc0017000b0028c112400a3007b0028c0c7c00a302730028c0c4c00a303190028c188400a306150028c12a400a304950028c124c00a3047b0028c14fc00a302010028c155400a300cd0028c00dc00a300f70028c03e400a304850028c10fc00a300490028c01f400a304470028c1ac400a3021d0028c122400a302810028c083400a306890028c0244091d) (ReplayFast.packedGroup 4 0xa301b30028c005c00a3047d0028c11b400a300010028c000c00a304970028c11a400a300dd0028c11ac00a3022f0028c086c00a301050028c094400a300750028c10f400a304d10028c16cc00a3048d0028c132c00a306bb0028c12dc00a304bb0028c12fc00a304c30028c131c00a304cd0028c134c00a304d70028c136c00a304df0028c138c00a304e70028c13ac00a306110028c13bc00a304f30028c13dc00a305e50028c128c00a305270028c189c00a305250028c1a8c00a305130028c178c00a305e10028c177c00a304a90028c198c00a301e90028c02dc00a305030028c017c00a306a50028c1b1c00a300830028c142400a304fb0028c143c00a30507027f4010603660041800b8010608fa0041823780106001a00418235801060b8e004180008010600060041824b8010608d20041806e801060aaa0041810d80106020a004180808010604a20041803a8010608aa0041821e801060ac6004182318010608e6004180a48010602a2004180a6801060936004182428010609320041802080146033e005182278014600a20077821c801de005a00778354801de00be0077801f801de0d2e007782a58083a00a305b70028c16d400a304870028c095c0509002780108009e03660027800b8009e08d6002780068009e07da002782328009e004e0051824e8014608fa005182378014608da005182e38014600020051800180146092e005182348014601ba0051810d80146020e))
def a18 : List (Nat × Nat) := [(0,0xa804981f405001e), (5,0x1b70a00200082020), (11,0x6d82c00a804981f40c2028), (16,0x50017c0a804981f40c2028), (19,0xff07882f815009303e81840bc028), (32,0x141054024c0fa07103081780a2028), (36,0x2f816008003e41ec0b804001f40f406102f0170078020), (40,0xa083f815009303e81840bc028), (48,0x17c0ae054024c072028), (50,0xa0030010004101e00e005e020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22f003bc124400ef007d003bc007400ef01db004c4014609a2005182d980146091a00518265801460d760051825b8014609760051825f8014609860051826380146099a005182698014609ae0051826d8014609be005182718014609ce00518275801460c22005182778014609e60051827b801460bbe00518310801460d820051827d8014609fe00518254801460002005180018014608e60051830a8014608f2005180c88014608f60051824b80146047a0051822480146087a00518006801460ac6005182f280146094600518293801460c4e00518292801460d46005182898014609260051819080146064a005182aa80146059a0051800780146020a005181178014600ea0051809b8014600a2007782e6801de090e00778038801de005a005a803ac178c00eb05e1003ac088c00eb0225003ac07a400eb01ff003ac140c00eb0509003ac143c0a0d0051800180146092e005182b1801460c420051825480146047a00518000801460926005182aa80146001e005181178014608e6005183398014609a2005182d980146091a00518265801460d760051825b8014609760051825f8014609860051826380146099a005182698014609ae0051826d8014609be005182718014609ce00518275801460c22005182778014609e60051827b801460bbe005183608014609f60051827f801460c2a0051823c8014603220051823d8014608ee0051823a80146002e0051824f80146001a00518231801460bca00518251801460a4e00518313801460a4a00518290801460bc6005182f0801460b76005182dc8014608b60051809b8014603ae005180e8801460942005182148014606fe00518028801d600ea0077817f801de08c200778203801de0c66007782f4801de0bd600778301801de03d20077828c801de07ce00778281801de0a3a007781e1801de0a0e0077824c801de0a1600778088801de0a220077828b8145200eb0017003ac127c00eb0001003ac003400eb045f003ac000c00eb0497003ac170400eb05d3003ac0fec00eb00b9003ac0e3c090d0051800680146002e0051824f80146000600518239801460c2a0051823c801460952005180e8801460942005182148014608f60051809b8014608b60051824b801460ac60051831080146047a00518000801460926005182aa80146001e005181178014601fe005183398014603220051823b8014608be005182f2801460bc2005182dd801460b720051822e8014607e200518319801460bce005182fd8014608c20051835e8014605fe005182238014605c2005182e08014600560051801180fd2004f04a90013c0004004f00030013c11cc004f06150013c11e4004f01910013c125c004f023d0013c1124004f000d0013c16ec004f05b70013c171c004f066d0013c0bbc004f045d0013c0084004f022f0013c018c004f02230013c1254004f01db0013c0c340921002180018008608e60021830a8008608f60021800b80086093e0021800080086001a0021824b800860ac6002182db800860b6a00218017800860ab60021824380086071e00218328800860cf60021821f8008604b20021807a80086090a0021837780086088e002180588008606f60021825080086085206fa800bc0004002f0003000bc125c002f0563000bc11cc002f05bb000bc16dc002f0075000bc0944002f0021000bc1124002f0027000bc01dc002f04a9000bc0144002f000b000bc03dc002f00f5000bc1854002f0017003fc153c00ff0555003fc11e400ff01ad003fc08c400ff0493003fc01f400ff02ef003fc117400ff0063003fc088c00ff0495003fc076c00ff030d0248401f60006007d8239801f60c2a007d823c801f60952007d8224801f6087a007d824b801f60b76007d82dc801f60882007d8162801f60922007d8191801f6003a007d80ed801f6014a007d8339801f6044a007d804b801f6091e007d8230801f60886007d82e880bfa00ef0021003bc112400ef0003003bc125c00ef0251003bc000400ef0075003bc003400ef0563003bc11cc00ef05bb003bc16dc00ef0041003bc188400ef0615003bc005c00ef0477003bc11ec00ef01b3003bc003c00ef00f5003bc153c00ef0555003bc111c00ef0493003bc0c6c00ef02f7003bc1a9c00ef0491003bc0bbc00ef05e7003bc17f400ef03d9003bc02a400ef06bd003bc106c0941004182348010608d60041817681a72004f00210013c0004004f000d0013c000c004f04730013c0634004f018b0013c12a4004f04790013c1854004f04690013c11ac004f02ed034e4008600060021824b8008604a20021800080086001a002182b18008608c600218268800860b66002182468008609960021835d80086096e0021825d80086097e0021826180086098e002182668008609a60021826b8008609b60021826f8008609c6002182738008609d6002183088008609de002182798008609ee002182f280086094600218293800860c4e00218292800860d4600218289800860bc2002182ef800860042002780d98009e04360027800b8009e08d6002780138010608a6004180c6801060de2004180c5801060312004182548010609fe0041824e801060a060041834e8010607da0041827d801060d8e004182d580106041e0041823080106081a004181ed8010607b2069a8013c0084004f01b30013c005c004f04690013c11f4004f046d0013c14fc004f00010013c000c004f04970013c0374004f05550013c0434004f02510013c01d4004f04550013c0034004f04d10013c16cc004f048d0013c132c004f06bb0013c12dc004f04bb0013c12fc004f04c30013c131c004f04cd0013c134c004f04d70013c136c004f04df0013c138c004f04e70013c13ac004f06110013c13bc004f04f30013c13dc004f05e50013c128c004f05270013c189c004f05250013c1a8c004f05130013c1784004f00510013c1a74004f00270020c1104008304a10020c010400ef0653003bc066c00ef06c7003bc140c00ef0035003bc15ec0181) (ReplayFast.packedGroup 4 0x4cd0013c134c004f04d70013c136c004f04df0013c138c004f04e70013c13ac004f06110013c13bc004f04f30013c13dc004f05e50013c128c004f05270013c189c004f05250013c1a8c004f05130013c177c004f05b90013c16d4004f04a90013c08f4004f00270028c11a400a3046b0028c11f400a306310028c18bc00a305550028c11b400a3046f0028c124400a302f90028c080400a300510029c014c00ef00f7003bc040400ef021b003bc004c00ef06c3003bc13fc00ef04fb003bc16ac00ef020f003bc114400ef0181003bc15cc00ef0577003bc122400ef028f003bc0acc00ef0487003bc00b40079001380018004e092e001382aa8004e09520013811e8004e0ac60013807b8004e0436001380828004e04020013800b8004e093e001380008004e087a001382dc8004e0b6a001383318004e016e0013802f8004e0d32001380228004e002600778244801de090a0077815a801de0db202928029c005c00a7049f0029c000400a7000d0029c000c00a704970029c16dc00a705b50029c10fc00a700710029c121c00a7038f01434014600020051800180146092e005182b1801460b72005182da80146045e0051811a8014600160051802980146087e00518036801460db20051814981222004f00030013c125c004f04a90013c08f4004f04490013c0004004f000d0013c11cc004f06150013c11e4004f01910013c0144004f05c70013c009c00ef0021003bc110400ef02c5003bc042400ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x49f0013c0004004f00030013c125c004f05630013c118c004f04d10013c16cc004f048d0013c132c004f06bb0013c12dc004f04bb0013c12fc004f04c30013c131c004f) (ReplayFast.packedGroup 0 0x4f04490013c005c004f))))
def a19 : List (Nat × Nat) := [(9,0x2fc0fe05e02dc15009303e817807c03b01b80bc050020), (11,0xa804981f40c2028), (16,0x1b60a002e015009304001f407c028), (19,0x1fc0bf054024c0fa028), (32,0x1b707f83e417e093), (58,0x3781b142fc0fe04982000fe07d037017807c037), (62,0x36c17e09703f817e0b7054029c12608002f00c405001f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6210019c1854006706c10019c1bd4006704790019c13ec006704ab0019c13fc006704ad0019c1c74006700190019c016c0067005d0019c00b40067003300264009e0036002780008009e001a002780018009e092e002782dd8009e0b6e002780728009e01ba002782548009e0926002782e38009e07da02f08010c006c0043000d0010c000c004304970010c009c0043054f0010c1554004306b90010c11a4004304930010c008400e303ed0038c08f409510027800d8009e006a0027800b8009e093e002780068009e00060027824b8009e0ac6002782398009e01ee0027807d8009e08ce002781278009e047a002782238009e0942002782548009e004e0071823d801c60c2a00718235801c608fa0071834e801c60b8e007181f6801c608de00718029801c607a6007182ff81a6a00a700510029c117c00a705e50029c16cc00a7040f0029c105400a704030029c17b400a705fd0029c0fdc00a703af01f04014608be0051830780146078203fc8013c1794004f05b30013c0e8c004f037f0013c0f44004f03e30013c103c004f04110013c0f84004f05ef0013c0fac004f060302f64006e006a001b800b8006e093e001b80008006e001a001b80018006e092e001b82b18006e08c6001b82398006e0bca001b82ef8006e0b66001b82d68006e0892001b80138006e083a001b80208006e0c42001b830a8006e08ee001b823d8006e0746001b80288006e0926001b82aa8006e0036005380178014e01f6005381278014e088e005382508014e06fe005381e88014e07c6005381f08014e0bde005381e18014e077a005382f68014e078e05da801ac0004006b0003001ac125c006b043f001ac01c40099001b80828006e0b66001b82468006e0996001b82688006e0bca001b82518006e0a4e001b83138006e0a4a001b83518006e0a26001b80398006e09f2001b827a8006e09e2001b83098006e09da001b82748006e09ca001b82708006e09ba001b826c8006e09aa001b82678006e0992001b82628006e0982001b825e8006e0972001b80008006e0006001b82398006e001a001b80138006e0082001b830a8006e08f2001b82d68006e0c42001b837a8006e0956001b82568006e0032001b82318006e002e001b824f8006e083a001b823d8006e0746001b80288006e0926001b835d8006e096e001b825d8006e097e001b82618006e098e001b82668006e09a6001b826b8006e09b6001b826f8006e09c6001b82738006e09d6001b83088006e09de001b82798006e09ee001b82ef8006e0d82001b827d8006e09fe001b838e8006e0892001b821e8006e006a001b802d8006e005a004c800cc16c4003305af000cc00640037001b0029c12cc00a704af0029c12d40961004d800b80136093e004d8006801360b6e004d82da80136090e004d82e680136071e0286801ac000c006b0473001ac118c006b000d001ac009c006b0017001ac127c006b041d001ac0104006b0615001ac11ec006b03a3001ac0144006b0493001ac1794006b04a3001ac149c006b0627001ac1494006b06a3001ac144c006b0479001ac0004006b04d1001ac16cc006b048d001ac132c006b06bb001ac12dc006b04bb001ac12fc006b04c3001ac131c006b04cd001ac134c006b04d7001ac136c006b04df001ac138c006b04e7001ac13ac006b0611001ac13bc006b04f3001ac13dc006b05df001ac1884006b06c1001ac13ec006b04ff001ac1c74006b05ad001ac1bd4006b04ab001ac12b4006b0449001ac10f4006b0105001ac00d4009b03150026c1244009b001d0026c016c009b0033002e400d6021e00358082800d6000600358239800d608c600358006800d6004e0035800b800d6093e0035820e800d600820035830a800d608f6003581d1800d600a200358249800d60bca00358251800d60a4e00358313800d60a4a00358351800d60a260035823c800d6000200358268800d60b6600358246800d609960035835d800d6096e0035825d800d6097e00358261800d6098e00358266800d609a60035826b800d609b60035826f800d609c600358273800d609d600358308800d609de00358279800d609ee003582ef800d60c4200358360800d609f60035827f800d60e3a0035837a800d608920035821e800d6092e003582b1800d60a520035824a800d60a7e00358026800d6003e0035802e800d60e3e00358296800d6006a0053800c8014e040a005383128014e02a605708026c0004009b043d0026c1124009b00030026c11cc009b04630026c0034009b00270026c005c009b049f0026c1074009b00410026c1854009b047b0026c0e8c009b00510026c0c9c009b04450026c124c009b04950026c14fc009b010d0026c0414009b04970026c1554009b05e50026c128c009b05270026c189c009b05250026c1a8c009b05130026c11e4009b04d10026c16cc009b048d0026c132c009b06bb0026c12dc009b04bb0026c12fc009b04c30026c131c009b04cd0026c134c009b04d70026c136c009b04df0026c138c009b04e70026c13ac009b06110026c13bc009b04f30026c13dc009b05df0026c1884009b06c10026c13ec009b04ff0026c1c74009b05ad0026c1bd4009b04ab0026c12b4009b05290026c00cc009b004d0029c02ec00a700bf0029c016c00a704410029c168c00a7052f0029c021c00a7008903124014600820051830a8014608f600518232801460bca005182f18014606220051817b801460d4e005182f58014607b20051820b8014608c204048019c005c0067049f0019c0004006705b30019c1234006704cb0019c1344006705e50019c128c006705270019c189c006705250019c1a8c006705130019c01cc006704f90019c13d4006704f10019c184c006704ed0019c13a4006704e50019c1384006704dd0019c1364006704d50019c133c006704c90019c1314006704c10019c12f4006704b90019c16c4006705af0019c00b4006700330028c121c00a304af0028c0acc00a304b10028c122400a304b50028c010c0965) (ReplayFast.packedGroup 3 0x718127801c6094200718170801c607a600528019c009c006700210019c0414006700350019c00040067043d0019c16cc0067048d0019c132c006704d10019c1794006704a30019c149c006706270019c1494006706a30019c144c006700730019c13e4006704f50019c13c4006706130019c13b4006704e90019c1394006704e10019c1374006704d90019c1354006704cf0019c1324006704c50019c1304006704bd0019c12e4006700030019c11cc006706bb0019c12dc006704bb0019c12fc006704c30019c131c006704cd0019c134c006704d70019c136c006704df0019c138c006704e70019c13ac006706110019c13bc006704f30019c13dc006705df0019c16b40067046b0019c124c0067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1580138005600420015808280056009a0015801680056087a0015801a8005600be001580228005608de00158244800560ba6001582dc800560b6a00158149800560d2e0015802d800560b76001582db8005605ea0015800b80056093e0015820e8005608ca0015810d80056092e001582b180056002a001d800e801c6090a00718248801c60db2) (ReplayFast.packedGroup 1 0x158000800560066001580018005608e60015800d80056001a001582e38005607da0015835c800560cda0015823e8005608da))))
def a20 : List (Nat × Nat) := [(10,0x7f82a014009303e817809e028), (12,0xaac52b049813c03e00f), (13,0xbf054024c0fa028), (16,0x2800a804981f407c028), (19,0xa804981f407e028), (25,0xb6054024c0fa028), (26,0xa804981f4050021), (38,0x1500a004981f4050018), (40,0x2000f907b03c41ca0b8), (41,0x4001fe0f907b03c41dc0e105f02ec1700b0053824c0fc070)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x782f28001e0946000782938001e0c4e000782928001e0d46000782898001e0bc6000782f08001e0bbe000780c08001e02f20007827d8001e0a120007827f8001e0a1e000783618001e0a0e000780318001e03d205028002c006c000b000d0002c00cc000b05c70002c1ae4000b00050003c0054000f04a90003c000c000f04730003c19b4000f047d0003c11b4000f02010003c11bc000f05bb0003c16dc000f02f50003c125c000f023d0003c009c000f00210003c086c000f00170003c127c000f045f0003c158c000f04630003c1794000f05b90003c16d4000f05b30003c004c000f069b0003c01dc000f03fb0003c154c000f05c10003c183c000f020f0003c0844000f05ed0003c1144000f04590003c04bc000f02cb0003c126c000f03030003c1824000f0007001dc121c0077004d001dc1944007702b9001dc1bbc00770381001dc0d4406bd000782f28001e0b66000780098001e001a0007822f8001e0066000782e38001e00360007835c8001e000a000781fd8001e0c1e000782f68001e0b26000780138001e00420007810d8001e08c6000780018001e092e0007800a8001e09520007811e8001e08e6000783368001e08fa000782368001e0402000782b18001e0aa6000781078001e08a2000781088001e0b820007829f8001e0aaa000782dd8001e0b6e0007817a8001e0882000780868001e0216000780808001e006a0007800b8001e0002000782468001e09460007821c8001e005a000780608001e03d2000780f38001e00760007801f8001e007a000782a68001e0ae600078003801fe0b36007f80b6801fe037a0590801dc0054007704a9001dc009c00770021001dc041400770035001dc005c0077049f001dc00040077043d001dc16cc0077048d001dc132c007704d1001dc1794007704a3001dc149c00770627001dc1494007706a3001dc144c00770073001dc13e4007704f5001dc13c400770613001dc13b4007704e9001dc1394007704e1001dc1374007704d9001dc1354007704cf001dc1324007704c5001dc1304007704bd001dc12e4007706bb001dc12dc007704bb001dc12fc007704c3001dc131c007704cd001dc134c007704d7001dc136c007704df001dc138c007704e7001dc13ac00770611001dc13bc007704f3001dc13dc007705df001dc16e4007705b5001dc16b400770533001dc14dc00770535001dc1224007704fb001dc12ac0077028f001dc0ad4007704ff001dc12b400770485001dc1b0c00770703002d40016002a00058254800160066000580018001608e6000583368001608fa000582368001604020005823780016092e000582aa80016047a000580138001600420005810d8001602020005801a80016002e0005824f80016000200058006800160ac600058231800160b72000582da80016089e000581c580016071e0005824c80016090e0005801680016007a0005801d800160a960005829980016000a007f8107801fe0912007f8242801fe08a2007f82e9801fe056a028e803bc005400ef04a9003bc00cc00ef0003003bc11cc00ef001b003bc003400ef05c7003bc1ae400ef066d003bc11f400ef046d003bc080400ef0497003bc155400ef023d003bc009c00ef0021003bc086c00ef0101003bc00d400ef0017003bc127c00ef0001003bc117c00ef0563003bc118c00ef03f7003bc0ff400ef044f003bc0e2c00ef038f003bc154c00ef05c1003bc126400ef0487003bc083c00ef0211003bc00b400ef003d003bc114400ef012f003bc00ec00ef0533003bc1aac00ef049b003bc001400ef0489003bc09740909001380198004e0006001382398004e0036001380068004e0b8e0013835c8004e0cda0013823e8004e08da0013824b8004e0aaa001382dd8004e0b6e0013817a8004e002a001382548004e004e001380108004e045e001380808004e006a0013800b8004e093e001380008004e08be001382688004e0b66001382468004e09960013835d8004e096e0013825d8004e097e001382618004e098e001382668004e09a60013826b8004e09b60013826f8004e09c6001382738004e09d6001383088004e09de001382798004e09ee001382f28004e0946001382938004e0c4e001382928004e0d46001382898004e0bbe001382fe8004e0586001381fb8004e07fa001382488004e089e001381c78004e0b82001382438004e002600778016801de007a00778361801de0a6e0077827f813ea002b000d000ac00cc002b05c7000ac006c002b0017000ac127c002b045f000ac000c002b0473000ac16ec002b05b7000ac1194002b041d000ac0fb4002b02f5000ac1ae4002b066d000ac11f4002b046d000ac11bc002b0015003bc017c00ef0071003bc17f400ef05ff003bc0fdc00ef03b10207401c608ca007182f2801c60b660071834d801c60bda007181eb801c608060414802fc107400bf0465002fc117c00bf05bb002fc16d400bf060f002fc0fec00bf03fd002fc0ec400bf05f3002fc104c00bf02fb02e140056002e0015824f8005600360015800680056083a001580198005607da001582e3800560b76001582db8005605ea0015800e80056093a001580018005608e60015835c800560cda0015823e8005608de001582368005608ca001580138005600420015810d80056020a0015801a8005600020015824b8005609a2001582d980056091a00158265800560d760015825b8005609760015825f8005609860015826380056099a001582698005609ae0015826d8005609be001582718005609ce00158275800560c22001582778005609e60015827b800560bca00158251800560a4e00158313800560a4a00158351800560a26001582ef800560b72001582da80056009a0015801680056003e0015800a8017e008a005f82298017e0e3a005f82448017e081e005f827f8017e0ba6005f81478017e0bfe005f827d8017e08a2005f834d8017e0106005f81e98017e049e04a0800ec1194003b03a3000ec103c003b03db000ec0f640d35) (ReplayFast.packedGroup 4 0x5b30009c1234002704cb0009c1aec002704b70009c12ec002704bf0009c130c002704c70009c1334002704d30009c135c002704db0009c137c002704e30009c139c002704eb0009c1844002704ef0009c13cc002704f70009c1794002704a30009c149c002706270009c1494002706a30009c144c002705df0009c16e4002705b50009c14a400270013001dc083400770211001dc114400770575001dc16a40077028f001dc13ec007702b3001dc13fc00770487001dc1b0c00770075001dc00b400770063001dc1a940077059f030e4004e0036001380068004e0066001382e38004e0d72001380038004e08760013800b8004e093e001380028004e0852001382508004e0b72001382da8004e0392001380e58004e0936001382478004e07320013813080a32000f00150003c12a4000f00330003c000c000f04730003c19b4000f047d0003c11b4000f02010003c125c000f023d0003c009c000f00210003c086c000f01030003c00d4000f00010003c158c000f04630003c1224000f00450003c001c002700550009c152c041d000780198001e0006000782398001e0cda0007823e8001e08da0007800a8001e0952000780138001e0042000781178001e0002000782688001e0b66000782468001e09960007835d8001e096e0007825d8001e097e000782618001e098e000782668001e09a60007826b8001e09b60007826f8001e09c6000782738001e09d6000783088001e09de000782798001e09ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b0002c0034000b00330002c171c000b06b90002c001c000b043b0002c005c000b049f0002c0014002704290009c1284002700150009c12a4002700030009c11cc0027066d0009c11f40027046d0009c0804002704970009c08f4002700270009c00840027022f0009c086c002701050009c00d4002700010009c158c002704630009c13440027) (ReplayFast.packedGroup 1 0xb000d0002c00cc000b05c70002c006c000b00030002c11cc000b06b90002c19b4000b047d0002c11bc000b00070002c174c000b))))
def a21 : List (Nat × Nat) := [(2,0xf6054024c0fa028), (3,0x15009c04981f406e028), (10,0xff054024c0fa028), (14,0x10007f83d81c20cf05f02a014e093), (47,0x3fc1f20f6072838417c0bb05c028412603b), (56,0x2000ff07b03981c80be05d82a014e093)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x781f78001e0026000780168001e000e00358234800d605e60035836a800d60c2a00358339800d608f20035823d800d6032200358319800d6044600358230800d608b6003580e8800d605fa00358250800d6059600358169800d60852003581bf800d60bda003581e080f82005b00130016c0014005b045d0016c000c005b04970016c0054005b04a90016c08f4005b00270016c0084005b022f0016c086c005b01010016c00d4005b00170016c127c005b00010016c158c005b04630016c11cc005b04d10016c16cc005b048d0016c132c005b06bb0016c12dc005b04bb0016c12fc005b04c30016c131c005b04cd0016c134c005b04d70016c136c005b04df0016c138c005b04e70016c13ac005b06110016c13bc005b04f30016c13dc005b05e50016c128c005b05270016c189c005b05250016c1a8c005b05130016c177c005b05b90016c16d4005b043b0016c174c005b003b0016c19cc005b02010016c198c005b04690016c1b0c005b05550016c13fc005b04fb0016c16ac005b020f0016c1144005b05770016c15cc005b028f0016c0acc005b04870016c00b40079003b8009800ee002a003b800d800ee08c6003b82f2800ee0bc6003b82dd800ee0b72003b8364800ee0602003b8305800ee08c204068009c00140027045d0009c0054002704a90009c009c002700210009c08bc002700010009c000c002704970009c11cc0027046f0009c12540027047d0009c198c002706150009c064408f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4970006c1224001b006d0006c10f4001b05610006c011c001b005d0006c01a4001b01050006c1ca4001b054300074001e087a000782d88001e0b5e000781138001e04520007802d8001e00ba0007804b8001e0086000782988001e0966000782578001e096a04b08002c0004000b04a70002c000c000b04970002c16ec000b05b50002c119c000b02410002c090c000b04a50002c1284000b060d0002c171c000b04090002c170c000b03c9037b4000600060001824b8000608e6000182f2800060b76000182dc800060b6e000182d980006001a0001800080016002e0005824f8001600360005801380016004200058117800160066000582e380016002a0005825480016047a000580028001e08ba) (ReplayFast.packedGroup 1 0x4e0b06001382528004e00b6001382e38004e0146001381778004e088200968006c000c001b))))
def a22 : List (Nat × Nat) := [(0,0x54024c0fa028), (2,0xfa06282f016e0a804982040fe028), (3,0xaac52b0bf82b812606e02f00f805e02a010007c03a00e), (6,0xe282a013809304001ec0bc05b01f00a003e00e), (9,0xf605b82c815c0a804f025812607803b81b80bc05701f00d805e02a014008003e00e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<943 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 30, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<943 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<94) : outRef i%2≠0 → outRef i/2<943 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<94 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<94 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<94 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<94 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<94 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<94 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<94 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<94 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<94 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<94 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<94 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<94 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<94 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<94 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 47, newAt (896+i.val)<94 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<943) : newAt i<94 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_7 : i<448
  · by_cases he0_3 : i<192
    · by_cases he0_1 : i<64
      · have h := newPg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · by_cases he1_2 : i<128
        · have h := newPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
        · have h := newPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
    · by_cases he3_5 : i<320
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := newPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
  · by_cases he7_11 : i<704
    · by_cases he7_9 : i<576
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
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
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<5891 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 30, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<5891 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<94) : outRef i%2=0 → outRef i/2<5891 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.H2 := by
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
