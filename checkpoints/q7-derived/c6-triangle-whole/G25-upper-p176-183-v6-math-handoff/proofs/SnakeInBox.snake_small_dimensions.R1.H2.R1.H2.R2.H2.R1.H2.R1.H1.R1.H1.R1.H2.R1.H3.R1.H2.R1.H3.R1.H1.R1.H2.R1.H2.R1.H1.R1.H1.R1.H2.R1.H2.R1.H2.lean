import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x825208f8239f0f7f01fbeaafeabe5fceabd5b6d6dfa8cea2d4f892d84b8aabb3ce1b8c3848e203845aef3841a916a09adf6a06ab96b884776a49a88aabeaa9aa7ea95aa1ea76a9a6a5832e532032cca2c469ca234a4139f4c5d31032b43a13294a2016f81f50ddc468119c14b0d98327 else 0x7e05f807dfe8f27dfa8efa3ba4a36011808600580b600d8076029802601a3b65bb96f15bad6f45bb56f05bcd6ec5bbe31d8cce1b084d26cf80260058a7e2cc92e64ba84623928f2e38f8f35fec8d322fb82421a08212083820a228822219b866a199820619d869619f7c75f1c83b608d) else (if page < 3 then 0x9ac29359ae293897925e5978a5e694d695c94d2961950a95f9232489922a3608d6635c8d7a21f6d51b326ccdb3c6cde2458906240a44a243890a23fa43a1ba86e68f986f21b7a3d613c84ee94184ea93f84e293ea4f60aba3ce0a8a3aa8e9804200f803a00da43200ca42a9097e0df82 else 0x74edd2a7489d1773cdcc771f9c687171c4a70ddc186f85afa6ad1a9d57c53f24c9d2e846d5150388ccc13118a3426a888517684790efc33006829e4a7969dfa7529d5a882856a18a855a1867e89fc679ea62e7a0a636a069e8698ea81ea0fa852982a84271ea5b2727a59e72ca5aaa0b)) else (if page < 6 then (if page < 5 then 0x7c79f177f25f187c25ceb75edd714c95d1c46c9ce343850e0437dc517051c0d5a109a9453c99d450513d061d13b42a109e266416a05a49920d9c35f04e2b247271a5c50a136a491923b48e523048a9229489d1f546f10ae35b4cd22afcabe2a48a6c2905dc97715dbc7689d8375fdd6b else 0x9912a009856905a412616a40ea01a7d69f193324cda71e942a7169158f8e914a6b6913a6ae3a0a406900a3fe998a6ba99ba65da0a6815a06a0ca51c9c2246d9a6e3808e8e6188e66614984e81d7dae6107da5f688e51f43841e10484060f383c60ee83a5fdb7f65fd47da9f457c8df21) else (if page < 7 then 0x7f7800302c90499a5e4dc9541fb3837293b8366908a6a401151653930001cb86da8d767019adc69f9d92766e82f5e9a7be59f1dc476deb2bac8eb22ac86b1fac7ab1dac72b1bac6ab19ac5dfb4836a16731de6e826e8c6327249bc45b98877ed69a1a7e69479b6a946990e645a45ea02 else (if page < 8 then 0xa1fa91d70ee4d8a52a4da8052791a612788954607481e6033808e01380665cc9e2678d9e2e037a289fb6994a17b97d9df73fe62f55ef43fbacbd11097f63639ec173814da1727c068fa9c928fd9dd8555630ab2868f125435ddfa0859a5d10fe9e098b4de017ce245860b5ccf42f6b25 else 0x84220243f6a2b38c922707eaa0d27b329c38311e85a655bc23d55720a5544445cb988c60e9acd154804d40d103e43d42cd5ca173614044da1528566249df607d75f758b5e859854a3c2973a983855e8b19cd63e57e51f0a816662c863a191a3860dd9b1607081c619592be89da1f28a3)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x6fa1bf7147851f1081013272c9c2140a37b8055be96fd0f585169a7f6dadadd6b793954931b6c714145b6fc51db4771abd6afa3f63b71be7a0f5bf350e5491834e1539b25f478c849cc45ad15b25350f22cb971b2556772a3f278f8c7e0027c0249ba1319c184321097d523238161ff9 else 0x5b98d9e08890ff43f84125b293c78ac9f588c08f437fdcbac65c5c32498e97c3145db4336e9668ad10f026c43af4141107146450a4f5626e8d868490535ccd98beb2927910448c891ab46a9fe04c85bec72d9bf672b1f5b436ab2d60d53406bd9ccc3769be27c0e197acc18753d5dbe5) else (if page < 12 then 0x6a696be954a06d98209313d74df0a6a84e47c1210665b43f3a20c6376fca8ac3e508e00e4cb213afcd78427109d94e219689b15d513fce149dc57252ec10248c6e7745ca6773103cc4075f0b8f8fd054e56a21746d5d10a7ca052924dd3c89924f5e13a842205fa472a5389e037157fa else (if page < 13 then 0x94e626b65d23017ec5d98457456441657304a749c7813dffa85b5de4871a19c89d595e3fde8723ff5dfb7779d4781f9e0279a61cf50f1f9781f5f95799de3922e21cd773e03f86221b3a25cb41157e6c65f49151720617a85599833e616ae5aa66c36179f6c27120b82c9a86e865278a else 0x3c423147a284df0a442c88a1e170922d7ec51f9170a07e3317749fdd6cc42c692b4a2e0eb21877f8602a190a94b06c6348a1c286d8d2a38a753e0e23d0a0600a7ddf1ac9808a2f38fc52ef1b4c03de52a3c596947968edf52001f73a816c85b192aa95249c60dba01130f9b7f853cf99))) else (if page < 16 then (if page < 15 then 0x5aad3a8a2851e6ac552945c8a35377c1f537e5a5037cd5f34872a7315742a1e6cc292296ba330a179b386c7e18a191e2d68b2a16b862619394129939a5a97398d601da5f9d6da7ba974a69e98fa7b5608accd01b3fd65127fa5f2b97f27c7385e61e5c7a7d76091cd14d152f67c3185a else 0x3289db38addd18a0d57263e70f9b6fe9afe7cdd87c932d6b26c967d574f673210ea3494df27c82f2e07a14a97215cb5cba3d227c94a695d247ea7a3954dbfc247d9c07f8de848881c17573d9c425ad056844a5273cec3e581b0ed7a3f9b53672e0369ded95a9dd511f5a424d4574d5d4) else (if page < 17 then 0x65c1b456d0d6f2a0fa07801949db6200089800ca3540711037e75fdc5ff1de38f3a36281f21c18aea3ab913e2a32f36777495677f37bc990919638805f43ec8e7db3a4b2ca5b52996d58ef2933830a8479daa5b31444b9366440b98bccf7036e904e5ff434535f5cb4574515272d6661 else (if page < 18 then 0x3609beb8aa8c2b3628d892864b8c3630dd93b2417554a0d813beca3a2f6cd883614da92e8d52f65999523f0e2ac365cf3996c8d8642fe7cd41896e85b8a2f1549e42f4ec13b149ddf3d7fe1fe696d170a7cf19ca5a3d9690bb96fc110a2c381adf9c8c78f767f891753fedb4ea419b15 else 0xacd96de7d9d9d651a410560ce3cc324d4df655d96465954e2658d9d76771b3954ba994656546a6654fad54923826779810994230d8fbe31a8c1cbd052ca3356774d8b75ccd8d3bf146c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x24beb4ead3ab4e9f86b4ead3ab4ead3ab4ead3ab4e34a2b4e2bcab4e416ab4e9e35991ad38d90ad3ab4e1116b4ead3ab4e3192b4ead3ab4ead38db0ad39536ad3ab4ead3ab4ead39535956eb4e5b26b4ead3ab4ead3ab4e7f199a0811e1040005df1551800067b136b5bc59e867a99e9 else 0x6798fc6667999267aeb4ead3ab4e99aeb4ead39c2bad3ab4e3671541847ab4ead3ab4ead3ab4e13b2b4ead383e6917ab4ead3ab4e81eeb4ead3ab4ead389bb1501f75ad3ab4ead384d9ad3ab4e3fcd995ad3ab4e3196b4e8cfeb4ead39e81ad3ab4ead3999bad3a45d36343f9866eb4e) else (if page < 3 then 0xad3ab4ead3ab4e8caab4e958eb4ead3ab4ead3ab4e26c2b4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead39534a2f2b4ead3ab4e9f9661bad3ab4ead3ab4ead3ab4ead3a3297909b34ad3ab4ead3ab4e3eaeb4ead3999aad39e44ad3ab4ead3ab4e65d2b4e679eb4e3f1de43 else 0xad3ab4e8ca2b4ead394e7ad3ab4ead3ab4e54b6b4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead38506)) else (if page < 6 then (if page < 5 then 0xad3939dad3ab4ead394faad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e7a32b4ead3ab4ead3ab4ead3ab4ead394e254cd99d7a46b4e8d02b4ead3ab4ead3ab4ead3ab4e else 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e6672b4e458915ea292b4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3a341ad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e847eb4e5c96b4e) else (if page < 7 then 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead399edad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e else (if page < 8 then 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e89eeb4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead39964ad3ab4e else 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e4beab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xad3ab4ead3ab4ead3ab4ead3ab4e3deab4ead3ab4e7166b4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e else 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e5beeb4ead3ab4ead3ab4ead3ab4e8112b4ead3ab4ead3ab4ead3ab4e) else (if page < 12 then 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e else (if page < 13 then 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e else 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3a65dad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e))) else (if page < 16 then (if page < 15 then 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e else 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e) else (if page < 17 then 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e else (if page < 18 then 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e else 0xad3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xc90548244113920990488226a4132091044cc8244112085c9048822410f32091044821efe141be8507f81ec0d603bbc8507c81dc0ce037fe07903b80deda10db68427e81b409a02df206902480a7c81a40ce029b08507f817c09e01ffe06102f813fe817409a01dfa06102e80770817409a01dfa06102e8136e816c09a01df206102c81270814409a049c205102781368813c09a049a68507081740a204dda0510268037c81a40b2049c205902881268213ba084de8212fa084b682129a0847e8211da08466ec0f603b00ddd81ec07602bbb01d80ac0376e07701b805edc0ee037013db80dc04e0178203101780a6080c405e02dd603b01780afb01780b40576c07601f00df601f00d802fb00f80740375c06e01f00bcf017807c01f7807c01e0079e01f007802ee813403a00d9a02d00e80366807401a0059a01d006802f48124052009,0xa2009f109c2099309640935090608f008da08ac08960868083a0824080e07e007b20784076e0740071206e406b60688065a062c05fe05d005a20574055e0530050204d404a60490047a0464044e04380422040c03f603c703980369033a030b02dc02ae02800252022501f701ca019d016f0141011400e600b8008a005c002e0000) else (0x35419a0c5042f2832418a085d5064831410bca0d50648317341920c5042f283341920c5d5066832418bf40be05e02ec1640aa04d7d82ec13603bfb05d82ac077760ab04d80efec17e0bb01ddf82ec13603bbf05d82ac077f60bd05d80eef417609b01dde82ec15603bf605f02e016e0b2053025bdc16e09701bfb82dc14e037b7053825c06fee0bf05b80defc16e09701bdf82dc14e037f705c82dc06f720b704b80dee416e0a701bf882c4152091f105882b41235a0ab0528237ac1760ab045f582ec15a0abe705b829c10f6e0a9053821f84142099048f0828413a091dd0508274137b60bb04e826eec13a09b045ec8284132095d9050826412f4209904b82575c16e09904bdb826412e087f106882c4123c20d10508246c4142091044d8828412208dd104882341136209104682268412208d044d8828412208fd1048823c113a20910478236c412208f046d0824411e08d9104782341134209d04882373415a091046e6827412208dcd048823410b5a09104682173412208d045d08264122089,0xc0e0bdf0bb00b810b520b230af40ac50a6f0a400a1109e209b309840955092608f708c808720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 3 then (0x1e20e906482a7c41d20e5064f883a41ce0a9f1074839c193010708364143010708374143c20dd06c8286020e106f8287f41ba0cd04efe83741aa0cde106e833413bfa0e106e8337f41ba0db04efe83741b60cde106c8324133b20d50648267641ae0c904cf883841a2091f10688324123e20d10668247c41a20cf048f703781a00cf065031811ddc0de068033c1940c60276f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777837c19e08fef067831c11fbe0cf063823fbc1be0cf063f7833c19608fdf067832c11f9e0cb063823f7c19e0cb063f6833418a08ddd066831411bda0dd0668317b419a0cb046e6832c18a08ded066832c18bd60cf065822f6c19e0cb045f5836c19e0cbeb066832c117d60db066832f3c19a0cb045f5833c19a0cbdb0678334197d20c90628227a41b20c9062e4831c18a089e9064831c18bb20c906383179c19e0c7043eb833c18e087e7064831c10fae0c9063821f9c1ae0c9063e7832418e087e7067832418fae0cf064831f941aa0c5042f2833418a085,0xcad0c7e0c4f0c200bf10bc10b910b620b320b030ad40aa50a760a470a1809e909ba098b095c092d08fe08cf0879082307cd0777072106cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7781bfb40dbd606be9034f28197840c3be05fdd02eed816f640b3ae057d502ae881473409b9604bc9024d880c6b405b5602ba9014d3809e9404b3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c28016020fd0788386020ff0788386020ff07b837e020fd07a8376020fd07d8376020fd07d83d7fc1f60db05dff83ec1d60bbfd07d836c177fa0fb07582effc1ee0d705bff83dc1ce0b78083c41d20b18083c41d20d18083c41da0b18083c41da0d18083c41da0e98083c41de0b18083c41de0d18083c41de0e98083c41de0ed8083fc1e20efff07883bc19f0107e83c41dbe20ed06682b7f41e20ed066f883b41ca0adf1076839419be20ed07582b7c41da0eb066fe83c41da0eb,0x8770862084d08380823080e07f907e407cf07ba07a50790077b07660751073c0727071206fd06e806d306be06a90694067f066a06550640062b0616060105ec05d705c2059205620532050204d204a204730444041503e603b703880358032802f802c8029802680238020801d801a801790149011a00eb00bc008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x4a823410b8a089042c5821e2c10b0e085f2075032fd03c81d7d81cf781ac057bc0da06bde067013ed03481975808f3808f2808ef81740b7cc0ab6c0ab04072037ea015ea0259402b9405a025ca029012d2025002da029012d6023940475403a015e805400b900a8017a01900ad600d005f8034017a009002ec2357fe03e01c007c03c0183f81980c803f0130091f80c805701f009002ec805601cc09002cfc07c02a00f80780147e038015007c03000a3e01c00a803c0180051c00ce054018009c028e006602a00c004c01467033015004e02600a3f01900a803e0120051f80ae05401f005c028ae05602a005c02c0147e02b00f802c011fe03e013807c03c0073e013c09c03c0078039f80ae04c01f005c018f805702600f002e00c5602a013002c0140062a013c09801400780315009c04c00a0038018808207fc0fffa07dfb03dfb81dfd40ebe2071,0xa4f0a2d0a0b09f609e109cc09ab098a097609550934091308f208de08ca08b608950881086d084c08380824081107f007cf07af078f077c076907480729070a06eb06cb06ad068f0677062e05e5059c0560051704ce0485043c03f303aa0361031802cf0293024a020101b8016f012600dd0094007e00690054003f002a00150000) else (0xe9073829fdc1d20e7e50628297d41ca0c5ed0728317a41ca0a5e90728317ac1cfd60e5e7072ed832c137ba0db04dfd83741b7ba0db065ef83741b7ee0d7063ef835c12fbe0d7063fb83641afb20d7063ef83641afaa0c504afa835418bba0d5062ec835418bba0d906aed835f6c1abae0d5e406a03301900c50227203301900c50420113901a80c80628210089fa0bd05dde82ec13b7a0bb056dc82dc133720b7054fa02f01700b20520253d412bea0a5a504ade8296e414b7a0b9e505282179415a0a5ad0528216a414a085d504c82566412a085cb047822eac11e08b9b047822f2c11a08bab046822e6c11a08b8f046822f1c11e087a7047821e5c11e087c505282171412a085c504682169411a085,0x880085e083c081a07f807d607b40792077d076807530731070f06ed06cb06a9068706650643062105ff05dd05bb0599057705550533051e050904f404ab0462041903f703d503b30391036f0326031102fc02e702d202bd02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 7 then (0xf106682b412e091043c20090018008002400c004aa8084027807c01e004e0068030016009e04e024411c08c0107883b01ce0d006782c0153f80e006e83681a809ce006f83681ac0ce04f7303381900c704375036819c0cb04575036819c0cc065ed03381980cb04573035819c0c8063ff03e01ee0e606b7202d01580a8022009002800c004c6c5f905700bafd174415802cbf45d105400a3811bb41c0060d60687067013ad415fc13801cdb46b106a0153581a1c19804cd1065d0640123b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807ce046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57fe606b032018e086ea067033019608adc05c827413408c9d01e807c03c01d80a8035f80ed07383301591e02780f804001f00d005a3c05902b80f804001f00d4780bc05b01f00ec04001f00b4780bc03e010007c0340169701b807c03001780a804d7e04001fc0f407602f00fb981ac0ce063821bf41ea0d5fd07a8397bc1d60cbed07582afb41d60cbe7063829fbc1ce0a7ef073831fdc1de0e7,0xcdc0c930c3c0bf00b730b1d0ad40a8b0a4f0a1309d7099b095f092308b408820850081e07ec07ba07880756072406f206b3068e06780662064c0636061105ec05d405bc05a4058c0574055c0544052c051404fc04e404cc04900454041803c10385032e02d70273021c01c5016e0132011000ee00cc00aa00880066004400220000) else (if page < 8 then (0x4001fa0fa07a0370179f00e006c83581a80c8bc02000f20760340163801ba0da06a0330139f80e006e83681a80ccfc07003741a80cc04e6802c012208e0460222000f107703b01d00b08003c41dc0ec0740343c41dc0ec0740340161fc0df06d035819c09ee806c03401920c40447403601a00c906302236017009904b0250111a00b0050024411c088d0050024411c08c0446802c01400910460222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c3601700a004c82501110007f83e81ec0de05f63029812c08e044021fe01d20e60720320151d80bc05802b414808cec05e02c015a0aa0526602b013808d04502138808003f81e80dc05e0208082000f107083701b00a0048df810007f03b01840b603e01dc7007601f00e8064019d00e072c02680f006002d0150093c41d60bb05802b4149b00b8050026412c094e202cef008003e81e40ec06801c60010407c03c01c00c005e02a013008001dea0dc0500274119fa0f5066032018a0848003fc1c20d5068033c18b0007e83d01e20dc056c001c20de06a834018b0007883b81ca0c50584b807c03701800bc05402900771008203fe046b1e2031408b2e03700f806e03001780a805369813801cd604f026012e086dc05e028013a09a0467883841bc0dc06c0282f00ec06e01f00e8064019980ac04e023c11a084b905802b415409d048e803201600a8050026012208c0426803141600a00488217f41aa0bc05c02c8148099be02000fa0740360170079d58e0606a03301925c06e01f00c005e023dd86af,0x122711dd1194114a110110b8106f10260fdc0f920f490f000eb70e6e0e250ddc0d930d4a0d000cb60c6c0c220bd90b8f0b460afd0ab40a6b0a2209be0967090308b908a1084a080107b807a2074b06c10685063c05e5059b0551050704a304800468044503e103bc0380033702ee0299025002070197014e00f800a1006200180000) else (0x1760a004e825012208bf106682b412208e04450017608002080ec041c20cd05e0274134091f107282f015a0aa048f0832417009904b02479815c0a8053821ba815c0ac055822b901580a80528213f81f80fb075036b6813c09c04d822b5013809804a8213f01f00f50720353880cf027e001b008203b01c00bc05a0240105e010007903b01740aa0388003f41e20ee074033c19b4c02e014009a04a0220032f008003c81d80e805801c5f810007f03d01d80dc03ebe02000fa07a03a01b00796c03e01c00da06a03201325c06e01f00c005e02600743009801c0080034014004b002000c205e02c01400416004001840bc05c02c00825006801c00c00520260124a00700300148098048008bc02000f207403401600717804001e40ec07403400e23c05e01f008003e01a00747807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a3005801c008003201600a6e031417809d04d0217141780a004e826810b8a0bc05802b41540858003841bc0cd04e8246000fd07a03b01b80bbdc05e02741340940467b03781b00d7063025a000e106f03701a00a08003841bc0dc06c0343701780a004e82501190107f03f01f00e00607f03bc1d40e606702bb801800a104f02701319c0ae04f023c114086c40520250118088042f402e01600a90520223d81dc0e8073831814dd80d0066832818808cec06e034019a0c40467603701a00cd06503132815409a0470230117f40ee07603ac1940aad8068032418c0c40447403401920c60620223b01b80d00668328119f40de06e036c19409aff07d03d81dc0de05f7e83e81e80ec06e02f2000ff07d03d81dc0be,0x130512bc1273122911e01197114e111210d6109a105e10220fe60faa0f870f170ec00e690e120dbb0d640d0d0cb60c5f0c080bb10b5a0b030aac0a5509fe09a7095008f908a2084b080207b90770072606dc0693064a060005b6056d052304da0491044803ff03b6036d032402db02920249020001b7016e012500dc0093004a0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x6b102d01580a9ac40fe06102f81523c05b02780f807602000f803a3c06102d80f807602000f803b8814104001f40c202000e8032c008003e81840aa05002480823c06102d80f807602000f805a3c05e01f00ec04001f00e805a3c07f03080f804001f00d003b841b60bb0500274129c20b00488238118088dd805a02b015358835c0b4054c680c005702b00d804101d80e0048020bf60ae01765f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04edb60da02d63405700bb5883581a805602a5d105602a0058028bf40ac05400b0051a1c19c0cc027013358033819804e0267c03801b60d904c7102fc11e04001fc0ae02000ff0235781680ac054fd07d03e01e80f107003701800bbe046af06b81680a9ac019c0ae02700bafc08003f81d80bc04f01b80bfb415c0ac055822b8417809d04d0250119960ae05602af141700a004c825810b0007883ac1d00e105482463c07f02d80ec04001f00b4b809e03e01800bc0540269401a00ca03801800a404d1c02680f004001d00d00525004901c00c005202601247809e04101b807c034019bc02000f207603a01240711c02e00ec04001f00e8052000f1072833c18a0b0ff07883841aa0cf062f883b81d80e807082c2000f10770324152091e805c02c01520a4043f101a80cc0640314109aa0c505e028013a09afd07a03c41c20cd05dff03f01f00e00408106ec1600ad0520244117a00b0050026c12208bd806282e0140099042f883341780ad05502479c1700b005482901116e0b00548290132087,0x11d711a511661102109e103a0fd60f720f0e0eaa0e610e180de60db40d340d0f0cea0cc50ca00c7b0c560c310c0c0be70bc20b830b440b050ac60a870a4b09e709a8093808f908ba0856081a07d107a20759070206ab065405fd05a6054f04f804a1044a040003b7036e032402db0291024801ff01b6016d012400db009200490000) else (0x3a01b00b705802a413208801bf10282055020809003e01d9400dc060029012006400f2803400dc06002f01480925004901b80c005e0290124700b803b010007c03a00cbc02000fa07902c015c06fc40a082000fa06501800b7f419a0a004e8268123e80bc05902a4132085f106682ec15a0a4048eaf07001fc0be05400fec032416e0a004c821e3006102a80dc03e019bc01f40f207602c0106f007f03c81a00c20579401a006e02f01680a7fc1e20ec074038419f1c03e815404001d00d73f07f03f00fc07cba409e04e0078039fa0fa078838419bfa0d504e8268123c0c0477c08c02000fa07a02a80f007002000c805a7412c03d00f80760300168090017c00d806002f413c09c04c82580410007d03c819c06e03001480938814103d80c005e02000f803a3c05e01f00ec04001f00e803af808003e81e40d603b016f0833417809d04a0247880f9048fe83d01d60dc06682ee5003801800a404c00d002eb103501980c98e0ae054029fab9ac788136097019c07003001780a802dc403f81f4041e20cd05d82b4154091c680ae05400dc04f8d8ba20ae05400dc04fb00b70500264122087c680ae05600ec057b68d5e0e106c82640ac054d620e003070235781fc0c205f02a70235783b01ac0d40678334118060f406282f01700b204c8217b501680ac054011f3e376df010007d03d01a40ca03cc680ec05d82a405c02ceac70303e81b40cc04ded46af03501980c96004001fc0c205b02c008003babc1c006002d01580a9c407203501900c50427883ac1b80cf0668233b51c0efc08003f81cc09e03ea082000c205e02a80f00700320120083b501c80d406603201680ac054,0x130e12ab125411fd11a6114f10f810a1104a10010fb80f6f0f230eda0e900e460dfc0db20d690d1f0ce00ca10c650c290c110b860b150aa50a4209de097a092308da08b7086e081707e507b6079e072d06fd06b40675062905e005a10548052304d70464040e03cf03b70360031402c80289022501d9018f0146012e00e400660000)) else (if page < 12 then (0xd6207903501a4093ac428207d03c81840b404101bff03801be0ce04f7883941700b005482239018a0ac05402963004901b808003e01900a6001b008203b01780b40520209601f409a03001680a803bfc0f807b83a41adabc23c0e006a015009e03e010007c02c00ee203901a80cc0628213880fa05f02f011e08bc005f81840aa0418e017008202000e8050019c405f82f7880ae04f01e005c01e0086b107c01840b405902a7101fe0bff206102f01600a004101f00f0060020c0040013c08203e01e00e004001f009c7807602f010007c02c00bba009800c5d004f007ae80270039740b4e022ba45a90114001fa0f4078833413bfa0ec06d834019e0cd0467e833414009d04a0246fc02b0150041018c780c204f01f008003e01a0075f010007d03a01b009a01d8003c41dc0ec06483141617804001f40f206802b80e35704600c205500f80675885801f80f8070033019009804001500a004f0107283241600a9048c001e20e506803141617804001f40f206802c00e3c41dc0e506803141611c02e008003a01a0066b103c81680b2019ed610007d03b017607903ac600f205501b808003e019f807003641900989700f807603001780b404c00ece05702b015004e02080c6ec1600ad0550290119dc0e606f03581a00cf065032009d28037819c07003001480934018a0b0048823810bc08d5e1c408f01840b4054010007c01dc08d5e118030816806e01f00c8053ab1c0c38814104001f40cc030016fa035419a0c505e02e01640ac0547102000f1068010405e02d0148082e00f807803700f807403401900740010407603801780b404802000671025811c01800b404001d002f101e80cc06403141780b804cc001fc0e106c03541a00ce066f1010007903a019c07c02900b5f023808003e816c07602000ef603701760b0056827411803b,0x150814c91463142713de13a2134b12e81291125511c8117e113410f810a1107e10270fdb0fb80f3c0ebf0e680e430e1e0df90dd40daf0d650d0f0cc60c870c230bcc0b750b1e0ad20a2b09ef09a5094e090508bb087c082307cc0790072c06d6068d061d05c6057d04fd048a041703a7033602c7025701f3018f012b00c700630000) else (if page < 13 then (0x10007e83d01e20cd04eee02b414009d04a0246f807d03c81b00b8041fd07882b41540a4048f883341760b0056821b9f83f81f007e03c6002000f2076034010407c03c01800a404d2e03f813c07c03001780a801ddac3880fe07e0082f008003c81d80da06501c5e025008003c819c06e030014dd02aa84e823c05b01f00f007602000f805bc41700a90530290111d00d8068033c192099043ea83141780a004e8233401980b0050027012e0910440213c419a0b0050026412208ed805c02801320940478237581a00b00500278130097048e5f0a082000bc05402781072f81780a804f0208083f41f40e506e0334179ac43880810208083a018a0b705802a412208a0426783341400910460220109ac438807c03c01c32412208a044e8033c1600a004882301099e0c905802b41400910426803241600ad050024411d5c09e03f81840be05401756824411a086c50548244114089ec05d82c015a08c04378833c19a0a905002441099e0910478212bf1554025a00cd05802a4140091047450218109b00a004c8258111fa0fa07603701600ad0467782b81580ab046c001fe0f607703581a80bebc04901d80dc03e01d00ccb80ce04f01f00c005e0290077d03b81d80eb067833415574023809e04e02600b804101ddfa2e882b0150025d5e0e003501980c8060f107582f01600ad05202336c1780a004e82501197804001e40e6068020f1028004101e00c00417e03f81e80f206102f00f806f7e04001fc0f407902780f806ffa0ee07603ac1940bb0555f80fe07a03c81d80dc04101f6282e01600a90530217811abc23c06102a00f807601f00e805b880de068033c1980c604e826c11c08a8e013407602000e80680330007e83941b80c505e7e83b01aa0d00668324119fa0f107703a01a00b0,0x146d142313da1390134712fe12bf123511d11192113b10d7104a10010fab0f620ef20e9c0e460de30d8a0d3e0cf50cb60c530bfd0bbe0b8f0b390ae30a8d0a370a0809cc0983092d08fe08d908830861082507cf0793073c06e70683062d05c70588053c04e6049d0453040903a5034102eb0287023e01be014000e9009f00490000) else (0x2fc07f03d01e40c203e01b807f880ad0548247880f405c029013c09c04d825c1091e01f00ec04001f00e805801d8008002080f006e01f00c80500117402300bc050027813409804600e006e02000471013a099048f101fe0fa072033c19a0a004e8233681b20c904cf0303e81ec0cc06401df40376871025c07903b81b80c8030017f1025c06e01800bc05a026ff07c03bc19e0c005cf101cc0cd05802b4123a00cf058028013a0910430213401600a004b824410fdc0e406e835019e0cd062823809d74013c09c04c020008203e01c00dc0600200047f83e81dc0de06e03501940be05b826ae8027813003700bc780b604f01b808003e00be506282f01600ad0465c02dc1600a9052024410fe20cf058028013a0910447101f809e03e01e003c0108083ec1c00dd06a0332aa071025011801c00c005202000c802800d0007e83c41dc0e406483141600918003f41f40e506282f2000fd07d035418a0bc8003c41dc0e706482c0123ca0c505e02e0164094d621c403f01f00e1b80bc05d827412808c045f003380fe05f02a007fa01600a90530222e8046013809801c008002c008c8054029c13008904276a3a09abeaa04780bc03b01b808003e00e0026002000f205702080f80780370100067000fe079037017808203c01b8082a00fe07902481040600290100066000ee070836c19e0c9062828009d55038814101e00c005e02000f8013f81fa0fa07c03d01c00cd0600276fc08003f81e40dc06101b807efc08003f81e40b604f01d80df3c19a0cb06282801320910427102fc11e04001fc0b602000ff102fc12e04001fc0ce030017ca006e030014809001e0079e04c01e40c205a02c807af008003f81e40c205501bde010007f03c81600aa037e202000f206502080c00530007f03841aa0c5050027a3c07f03080ec03e01d00b71023c02000f806401c00bcf066828012208b0446af07001e40b405900ceaf07f01840be054027fe83c415a0aa04882338814002080f0060020,0x16ba1656162615b5155114e11447141713a61377132b12ab1254120b11c1115e111510a5100b0f8e0f4f0ef80eaf0e590e030dac0d620cd50c640c1a0bd00b790b300af10a9b0a520a1609b00967094208cf085207e207720701068e061e05ba055604f3048f042b03d4037e032702d00279022201cb0174012b00df0093004a0000)))) else (if page < 16 then (if page < 15 then (0x6b10bf02000fe07a03c81840a803e01beb10e202000fe06402080bc05bfe0fa07b03c41bc0bebf45d10e203c4058028ed46af2e815571a07102580ae056013405e029bc02000f20760308154071c40788304123900a804c025c112084d706282e0140099042e2827412208d0434001c20d4068033c1920a004ee8033818a0ae0500278122085ce06282c015c0a004f024410bc80d406803141600a004e824411de20e5068033818a0b00576362e8871016009102080c7880ff07e83c7c41da0e9072033c1920c5047013a000fc07083781b40d406803301930007e83841a80cf0648314141c4076039819a0b00568246000fd07d03d01e20e605df703901bc0d4068033c19208e0277703901bc0d406783241220840277101fa0e605802b411974038809d00f0042000e106682ec13a091d606682ec14009d048ee03581760a004e8233880ec07302c015a08cec073037019e0cd0648232000e106f03501a00c90500277fc1c20df06a4001e20ee072034019a0b0054f0837c1a80cfea07202dc1520a7ec074034019a0c90620264118088f1077839019fd5c0e5fe0f10778393fc1be0d4067fe83841ba0d6da06b0353a81cc0e4e200cfb41cfec008003c81840aa05002680832f858010006102f014009e0410107101fa0cd05802b413bc407b02f8152096043e702b813c08f042fe83981c80bb05802b4149fe0eb072035c19e0be05d82df5783800fa05d02b015003be20e505c02c01520a6eac6b10e205f02f013a04001e40e807002c01500710007f83e81c20d705f02def808003e81e80f204d01e6b10e201ec0e00660326362e887101e202e0165fa2e884b01580a802680f006002af106682c014009104402178803d,0x139f131f12b91270122411f2118c1135110510bc107310370fd30f700f0d0e9d0e470dee0dbe0d4e0cdd0c790c220bcb0b5b0aeb0aa10a620a1809cf0986093c08e60882085307ef07c00784071406e506cd069e066f0640061e05fc05e605ce056a04f704ad0463042703d1036e031502cc022501ce0177012b00df006c00160000) else (0x1c40a082000fe076035806bb587101e80e103f01f32e07102800f10600278138091e0610007e83e81e20bb03c81d40e406aff07b03c41c20d606a02f8177ac438817804001e40e006802c00e2000fe07903b01b80bc04902080f80600208003f81e40ec06f035817809204101f00c0041c08d5e0ce04f01fc0be054e006702780fe05f02a013b3c18a0b0050024410bcfcd5e17e07f03f01f007803701900c205401f75033019609bd6214104001fc0f206e032018407c037de06b034019e0ca064023810c04e8003fc1dc0e406f035017c0b7e821c403e01e00e40708003f81e20e506282c015d2c03600ec06002f0168033c41dc0e50678314160091aaa0ce05601380590007f83b81bc0d405f02ec16f7e015008003c812406002000cf883a01c20d70648318111c08d5e1c408f01840a802000f803af008003c81a00c205501c5e01000790398160071c08d5e1c40be05e010007d03c81b00c3c08d5e0e002f815003f0007f83b81c80de05f02ec16fabc2f012807e03e010007c035019006e030014e362e88710122041018e362e8871016002e0147e83d01d80e807303701b00d505d82e0165fc0e006f835413dc08d5e1c40be05e010007d03c81840a9da8b4e013dda1c40788380102041d806482e013209604a021f880d406603141780b804a0213880ee06f034019e0c60476b10e205e01c007903b01572e071015c09102080c77687101f00e00408106e8047013c09c02680ec040014cb81c408003c41a00c005702b0150020dc06682f017609d04a022e000fd07d035417809de046c3070017c09e01f8e00f004001d00980339418a0b805802a4111c08d5e16004001840b8050022808003f0007883b81ca0d0062ff83ec1c80d4068033c1980c9063013b9f83f81f80f80408107e01c00d406402e014009904a0222000fd078839019e0cd0587e03e01c00ce04081380830007f83c41d80d006282c25806f03580f006002d0126b10a081f40f206102080ec06f0007e83941c00d4066031417809cc6c0ae05602a0082031bf45d105602a0082031,0x17a5174e1702169c161c15b9154614bc142513cc1376132d1293126411e41174111010c4106d10160fc00f810f1d0eb70e610dee0d970d4d0ccd0c810c1d0b830b370aeb0a610a2509a50980093408de087a082307ca077e073206cc064c05f605ac0560051604cd044d04030386033a02ca0273021d01c6016f01090098004c0000)) else (if page < 17 then (0x7102f007f03c81d00b0041f5078839c19e0c9048813bb81d40e806a034019e0cc064831816209b048813bc41ce0cf06482e416e0378083f81f40f807a03c41c00dc06002efa01aa0d006483181117403880c0048808802e00a00276b0e204d81fc0f801f009802dac438817e04001fc0f207003481900c205e01f5d00e2050407c030017808003e00e0027101ce0d705f02e014c087ba01c407b02f814c09e00beb10b003e010007f03c81840b405002680825004902080dc05e0290127602ec1600ad048821adc14009904a024410fd80bb05802b414009d04880ef841a00cc05c02c014009c04c82501220880427101dc0e8073835819c0c804c825f841b40b7050026412c094990488228113a00b005682801320910477101e20e1056828013c09d048ea83141700a004c825a000e106f034019a0a004cf283141600a904c8246e8030013c09804001840a004f024810407c03801b8080033fa0f1077039c19a0c90584b80dc03e01b80c005e02a014ff83c41d80e80680334161c40be01f40f206101480778811e08e01c80c205c02d015809803e016008803e01d00d005802bc4072835415a099e506a82f01700b205682538814103a00e004001f00e80178811c010007c03a0140067101c80cc0628257fc1c80d4068033c19208e0276b10e205f82f007f03c81c00c205e01f00a6e8071012201c00c7030e205f82f00fe07c01e40b004902080bfb585e01fc0f804001d00b0037fd07b03d41d40e905f02dc164096e106d0364193fa0da066032c17c0bb05902681150007e83b01c20de06e03401920bbfd07883841a00cd05d82c2000ff07083601a00c50506af08f03800a804f02080ec03e01d00771018008003f81e40b0041010007c0330207f020e362aa02b813c04f0078012000fd078838419a0bb05002478806c032810405e02d0106342aa050415c0ac03700f8076037018008003b97038810007883401800b105702440410007e83c41c20bb04e824407755038812808c00e0060029010006401555038814101c00c005e029010007c03babcba055507001832e07101e209102080c71b174438812e078813c07c030014009bb51740aaa0e00307883b81ce0d006602c01580a9,0x194718f0189a17f617a0172216d91673160d157314f3149c144313b6135f131612cd126a11d31162110c10dd108710230fda0f830f3a0e790e230dbf0d690d120c390bfc0ba60b420aeb0aae0a4b09be097f08f2088c081c07ed077d070c06b6065f05df0561053f04e60482042b0391031102ad022d01ad016e012200a200630000) else (if page < 18 then (0x1da8388141064024409003801800bc04001f00eeda35783f41d00d8067832417609d04882200ac054e106d032416e099048f02357871028208003c8168082019e046af0a083800b403e01d80dc04001f00ef0235785040c205a01f00ec06e02000f80775785041c00b704001e40c005a01d80e006e02000f807402f4105e0274122080030815c07c037010007c0334106482e0132088030816c07c03b010007c03bc40a082000fa0550100076e807102820cf048823c07c030017808003fc40a082000e804100f806400b7e038809104001f40f206502080c2e807102820e0064030015c09102400f805c02000f8077811a20ba01c4064024409e04101800bc03f74838809e0488078038018e205041000790340124040019e046af0a082000c205801f00ec06e02000f8076bf071028205c01800bc04001f00ef023578710100061028010406001f00ef102820f8070032015c080024010405c01f00ce5d2e8071019009e04e02601000410185d00e2047813c09c04c013c08374038809e04e026009e049020e3408f02b813c09c04c013c07c03b01b8082000e106a033c19a099048d80100061027813404001f00eec307f03800be04f00fff83841aa0d006282835784781c005402780f807602f010007c03b2e09402b815004f02480f8070030011c001fe0e406a033c1760b782021f106802dc1600a90500264122037f105b82a4140099048821406fc4078834019c0cc06403141600ae0500247b59d04d5e6362e887102f817809704a01e20e005b82b815008003c8180082030f107083541a00ce062828013c099c6c5d109704b02500f1068032416e0ae056028012203e01e00ec06e030016e362e884b825812806802b81580a8050024407c03b01b80c005bac438814104001e40e004101f00c005a029f106482dc152091042ed03501920a004c821f681920a004c825810fe20e106f035418a0a0ed665f0e205041e20de05002000f806501f00e3c41d40b705802a4122085ed61c407c03c4102041cbe0fe07e03e019005e02080ec06f97c2820ce04001780a8041c6c5d109402b81580a801b80c0011abc2f817807f03f01f007e03201700b004101e00e31b17442580ae05602a007600cf106782a414009d048f503a01c80b805b82c0152088e106b031417609d048821bc41ce0c905b82a4123c0cc681c40a083f81e20ee074034015c09103f81e40d406602080f006002f0107101d00e406803301920c6048821fb587102820fe07c02000dc03e01800bc04dac438814108083f01e20790208082e887102580ce06602b81580a80277101d00e406c03501a00cc064831b8812c07f03381980ae05602a00fc04e,0x1e711dd71d301ce71c741be71b5a1a991a01196919121885182117ae16fa166d161415b0151614a31423138b130b12a5123f11b2115b10f710ab10620fd50f570f000eec0e7c0e190d8e0c8c0c1c0b270a5909cc0983093a08f108a8080e07b8076c06f906a0062d0586052004d70474041e03d502d3026201d5016200ef007e0000) else (0x6362fd17442500ae05602a00d004101c009bb585e01fc0f804001d00d0037e204041f80f807703901c00d4068033c1900c5060028413c085e406a032018a0b1057028413c09104281075787101fc0fc04001e40c204902080c005fda8d5e12e08f03f81c00ae05602a013c04f01f00ec06e0300100013b585f01f80f804001e80b803ce203e81a80cb05e02a8132097ba011e04e826012205e020806b4304a01900ae05602a00700370186703201620ae05602441000780270106020fc070032018a0b105702b014209e048821409e041ed610107e02c415c0ac04f0264128091044013c0838d8ba212e05702b015004f01f00ec06e030d5e6362e803801a80c805882b813a09804882000f204f020f203841a80c5057028413c0910428106000e407083501980c905882b81500a104f0244083e20e407083501a00cf064823809dda8d5e0e1066032415c0ac05402781380980488200082030e204001fe0f107203841a9da8d5e0e1066032415c0ac05402781380910400138083da8d5e5d0070832413c09c048820009c04101800bf4417e43880c805702b015009e04e0260100041ed46af2fc07102820c005602a013c09c04880f8060020c6c1c4097047815c0ac05402781380980278104061c407a02fc148094e282440838d82800c005702b013008002080f8079f00e9072032018e0a88003f41e20cf06282b01520918003e01c20de06b03501a00cd0640263f81f00f107703801a00c906002c0152091f106482a414c091d5e5d02bf15542300e003c80e0040019d5e0fe037819009e02ffd078838419e0c50568247c0122041e046af0a082000fa07901f00ec06e02000f8076e815540e71e07083341920b704c824407c03b010007c03b7e0aa81c4048810406002f00ff6a357871010007f032010406002f,0x14b7142a13c412f8126e11e1110610a0103c0fd60f630ee60e340d8d0d000c3f0bc20b1d0aad09ec099508e1083a07a006ec0645060805e50565051c04b8043a03b0037402f402a8025202300196017100d900730000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1194 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11062 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x40000000000000040000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000051000000000000000100000000020100004000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11063 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11063 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11063 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11063 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11063 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11063 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11063 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11063 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11063 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11063 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11063 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11063 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11063 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11063 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11063 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11063 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11063 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11063 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 42, refAt (1152+i.val)<11063 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1194) : refAt i<11063 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11063, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1194) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11063, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1194
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7815a802de10f200b78393802de035600b7843b802de016e05e780b38179e0e5205e784138179e020a014e8256c242c095b091f0256c1dc4095b034b0256c0d1c095b08bf0256c174c095b05d50256c1b64095b04ad02f3c1a1c1039010b848f8042e0de6010b81a68042e057e010b84858042e0eba010b80d08042e034a010b80cd8042e041a010b80638042e117e010b83808042e03be010b830b8042e006a010b83588042e00da010b801b8042e0062010b80ad8042e068e010b812d8042e0a7e010b81d18042e0696010b82328042e1292010b81a78042e068a010b82f38042e00d2010b81018042e036e010b80d98042e08b6010b82178042e03da010b805a8042e01d6010b84418042e0e52010b81b58042e0216074b820781c9a0d1b00f70346c00d40d1b06b10346c0e040d1b00730346c01b40d1b00390346c00dc0d1b00310346c0a140d1b027d0346c06fc0d1b053f0346c1c040d1b03b70346c0d2c0d1b03490346c10840d1b02b90346c14740d1b02030346c1a840d1b068d03a5c141c0e97092503a5c0e840e97035d03a5c0cc40e97033f03a5c0cd40e97033b03a5c0ce40e97033703a5c0d540e97033303a5c0d8c0e9706cd03a5c1c140e97001901b041b36069206cd815c81b36039e06cd81a581b36068e06cd82e981b36106206cd8477823d20d1b03490346c0ae40d1b01cf0346c14fc0d1b03470346c0d3c0d1b03450346c20b40d1b00690346c07b40d1b03e50346c07340d1b00ab0346c21c40d1b07290346c14b40d1b01ef0346c0cd40d1b03390346c1a340d9b052b0366c0cdc0d9b033b0366c0cfc0d9b05230366c1eb40bbd068d81a581a360ba6068d841881a360d1a06cd827881b360a4606cd80f981b360ea2035a8350c0d240d4302b90350c0d340d43034b0350c0d1c0d4309490350c0d3c0d4303450350c20b40d4300690350c184c0d4306a10366c07b40d9b002b0366c0f940d9b01cd0366c0c7c0d9b05d30366c24e40d9b03370366c0cec0d9b033f0366c148c0d9b07ad02ef41ac6067a06b1826d81ac6067206b1819a81ac6066206b1826881ac60eea04d682f3c247c0bcf090b02f3c1d740bcf020d02f3c22fc0bcf070102f3c077c0bcf061702f3c01cc0bcf006d02f3c00dc0bcf003102f3c031c0bcf053f02f3c0e8c0bcf077102f3c0d340bcf034b02f3c0d1c0bcf034f02f3c0d140bcf006902f3c184c0bcf06a102f3c081c0bcf002b02f3c21dc0bcf016702f3c1ca40bcf04e702f3c0cfc0bcf033b02f3c0cdc0bcf093902f3c174c0bcf005b04a14139e0f5a04e68287c242c0a1f01a50287c066c0a1f08bf0287c247c0a1f07010287c077c0a1f06170287c00d40a1f00990287c031c0a1f015b0287c14fc0a1f03a30287c1dc40a1f04670287c10940a1f02e30287c10840a1f01cf0287c13a40a1f08350287c22140a1f04d50287c137c0a1f05d30287c20c40a1f033b0287c0cdc0a1f05090287c1ddc0a1f09250287c1a9c06c50509810681426117e0509848f814260e02050980ef814260c2e0509803881426121605098063814260a7e050981a7814260686050984438142604e605098263814260976050982e0814260d4e0509803181f5a09d3091f0274c0d2409d302b90274c073c09d3020d0274c22fc09d307010274c077c09d306170274c017409d300370274c00c409d3002f0274c242c09d300c70274c0e8c09d3034b0274c0d1c09d3093b0274c141c09d303a10274c0cfc09d3033b0274c0cdc09d309390274c174c09d308310274c004c09d3031f0274c073409d300110274c0f9409d306ef0274c07bc09d308f70274c136c09d308cb0274c1e9c09d3035d0274c091c09d102e3849080b8e076e02e381a680b8e069602e381a480b8e068e02e3815e80b8e056a02e3806780b8e05b602e3821780b8e016a02e3807780b8e0e5202e3820280b8e05ae02e3816e8220a05b703f7016dc1b3405b702e30202404fe126a013f8143804fe037e013f848f804fe073e013f81a3804fe04b6013f829f804fe1216013f83b8804fe069a013f81a5804fe0692013f845f804fe058a013f80ac804fe0ad6013f84a6804fe0b36013f80e3804fe0e32013f8232804fe0e66013f809f80b6e118202db83c780b6e0e7602db81ec80b6e07ae02db833780b6e091a02db848d80b6e0f4a02db809780b6e03f202db823d80b6e067202db80a980b6e006202db801980b6e067a02db80f980b6e113e02db819b80b6e0f0602db810c80b6e0ba602db83bb81ac204330333010cc14ac0433035f010cc18840895013f8485804fe123e013f81cf804fe058a013f80ac804fe129a013f82cd804fe0e32013f8399804fe038e013f81a6804fe050e013f82b5804fe126a013f8142804fe04fa013f8141804fe068e013f812d804fe0a7e013f83b8804fe076e013f81a5804fe0692013f845f804fe041a013f823d804fe0062013f8019804fe00ba013f8036804fe129e013f83ae804fe057e013f80c5804fe0c02013f82e4804fe03f2013f8394804fe03d6013f809f808660de60219815c808660a3a02198055808660406021980db8086607ca021984a8808660a12021980f68086605b60219828380866114602198223808661056021981d080866067e0219819d80866066e021983c18086612820219819e8086607020219828c8086606ba0219833a808660bce02198260808660f9e0219828780862027f090b009fc0564027f0719009fc1ccc027f0601009fc07e4027f018b009fc247c027f034d009fc0afc027f075d009fc0d2c027f08bf009fc11ec027f006d009fc00cc027f0031009fc071c027f0347009fc096c027f053f009fc0e8c027f0771009fc0d24027f01c9009fc1084027f05a7009fc05bc027f0409009fc1424027f042f009fc04f4027f013f03a5c1c9c0e9708a303a5c07440e9700ef03a5c0bf40e9706a503a5c10b40e97020303a5c07340e97044103a5c1d2c12a7095104a9c141c12a703a104a9c0cfc12a7033b04a9c0cdc12a7033304a9c14ac12a5) (ReplayFast.packedGroup 3 0x1b700f5c10bc03d701d100f5c02d403d7094300f5c1ca403d7062100f5c07ac0a0702d70281c140c11f905e782838179e074205e7801a8179e0d6205e783808179e110a05e7825d8179e0ba605e783bb81a9a05bb091f016ec1bcc05bb034d016ec0afc05bb090b016ec1d7405bb01a5016ec066c05bb020d016ec031c05bb08bf016ec1c0405bb01df016ec185c05bb0035016ec1ac405bb006d016ec00c405bb0099016ec056c05bb053f016ec1dc405bb0347016ec0d3c05bb0345016ec12b405bb0885016ec1d4405bb00b7016ec080c05bb01b7016ec20b405bb042f016ec07b405bb00b5016ec220c05bb02dd0394402de069a00b7815f802de0eba00b781db802de069200b781a3802de1242))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x283005bc06fc016f0279005bc0d1c016f025b005bc14fc016f03a3005bc1dc4016f0725005bc0d34016f020d005bc066c016f01a5005bc143c016f075d005bc0afc016f068d005bc1bcc016f010b005bc0b74016f0507005bc0d04016f03a1005bc0d74016f033f005bc0cec016f0337005bc0ccc016f05e7005bc1d44016f00b700f5c07cc03d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8ad005bc031c016f08bf005bc1c04016f01df005bc185c016f0035005bc1ac4016f0381005bc00c4016f0099005bc056c016f0935005bc0a14016f0287005bc09f4016f) (ReplayFast.packedGroup 0 0x5bc247c016f013f005bc03dc016f0349005bc242c016f))))))
def a0 : List (Nat × Nat) := [(91,0x4041c80d406282c415c0a104f024410a041), (159,0x1c80d4064031415c0a104f024410a041), (268,0xc6c5d109402b81580a803400e006e030), (365,0x2020ff07e03d81dc0e006e83501980be), (369,0x1c408083fc1f80f407703a01c80e006a03401980c9052027412808c), (598,0x1abcba011e070027813009104001fc0f2041), (627,0x35887102f00e006b81e40ec05a), (628,0x8083f01c00cc06482c415c0a804f0270132094048822009e041), (644,0x76b08083f019c0cc05882b812204e020807c03a004), (755,0x76a0e2050419c0cc05702b015009e02700c0040004), (838,0x1c40a083f81dc0e407003501a00c906283001780ae05602a014209e04e024411c08504000f8060020), (848,0x1abc38817e0bc04b823c0fe07c038015c0ac054027813209404402000e804f01f00c0040004), (856,0x1ab838812c06602b81580a8), (870,0x70235797403881410648278132091044018407c020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8910287c04140fa101f5848f807d6121601f581a4807d6069a01f5805b807d602ba01f583b3807d6027e01f5845f807d6037a01f58337807d60a0e01f581c5807d6034201f58106807d60e0201f580ef807d60c2e01f58019807d6019201f58063807d603ea050f81428143e0506050f81cf8143e068e050f812d8143e058a050f84a08143e067a050f828f8143e0776050f81718143e0572076c81ddc0af40a8102e3848f80b8e068e02e3812d80b8e03be02e3848580b8e018e02e3806480b8e117e02e3838080b8e0c2e02e3801980b8e128202e3819e80b8e0a0e02e381d080b8e067e02e381d180b8e0ee202e3849382492027f01bb0460402de050e00b7813e802de123e00b7829f802de121600b783b8802de069a00b781a5802de069200b7845f802de126a00b7809f802de02b600b78456802de016e02e382cd80b8e0e3202e3839980b8e05c603bb828780eee0ac603bb836180eee0d9203bb839380eee0cde03bb824680eee0776059182838164608f6059183d28164609820591819e80ce20ac7091f02b1c0d240ac702b902b1c242c0ac708ad02b1c03dc0ac7015b02b1c09f40ac7027702b1c0d1c0ac7025b02b1c14fc0ac703a302b1c1dc40ac703b702b1c0d340ac7034b02b1c22fc0ac7020d02b1c10940ac7047b02b1c0afc0ac7060102b1c063c0ac7003302b1c00d40ac7006d02b1c14740ac701f902b1c218c0ac706b102b1c080c0ac7038102b1c25440ac7050702b1c0e840ac7035d02b1c0cfc0ac706cd02b1c0cec0ac7033702b1c1e0c0431050f84858143e123e050f83b88143e0a7e050f849a8143e027e050f80ad8143e016e050f82cd8143e0e32050f81718143e0e66050f81a48143e115a050f807b8143e050e050f813e8143e0506050f813b8143e069a050f81a58143e117e050f82108143e057a050f82878158e0d86056383648158e0e4e056383378158e091a0563830e8158e0a0e0563823d8158e0f4a056382608158e067a03388287c242c0a1f015b0287c247c0a1f03470287c096c0a1f053f0287c0e8c0a1f07710287c0d340a1f034b0287c08040a1f08bf0287c08340a1f04250287c11ec0a1f02090287c18040a1f018f0287c00d40a1f006d0287c01cc0a1f01f90287c05e40a1f08630287c1ac40a1f07270287c06ac0a1f05030287c1e0c0a1f03370287c0cec0a1f033f0287c148c0a1f06bf0287c19340a1f07f50287c1a540a1f00690287c0f0c0bbd050381c08140e123e050381a58140e117e050381a68140e041a0503823d8140e00660503815e8140e068e0503812d8140e0746050382818143e0a0e050f81d08143e06ba050f819f8143e05ba050f819d8143e066e02188281c247c0a07034b0281c22fc0a07034d0281c08340a07047b0281c01cc0a07006d0281c00cc0a0700310281c242c0a0707710281c14fc0a0704250281c0d1c0a07025b0281c0e8c0a07034f0281c0d140a0709510281c01a40a0704ad0281c080c0a0702190281c21dc0a0703370281c059c0a07033b0281c1ca40a07033f0281c148c0a0703c3027340b8e0e6602e3807b80b8e076e02e381a680b8e069602e381a480b8e0bba02e383ae80b8e0e5a02e3823380b8e03d602e3821080b8e07ea02e3815c80b8e0a3a02e3807080b8e01c602e383bd80b8e0db602e380d480b8e034e02e3839480b8e0252072680f5c1cb403d7034d00f5c0d2403d708c100f5c177403d7046500f5c03dc03d7028500f5c0a1c03d7028300f5c0edc03d7034700f5c0af403d702e300f5c0ad403d7011700f5c033c03d707950202402de123e00b781a4802de121600b7809f802de115a00b7807b802de02b600b7849a802de050a00b7813e802de037e00b7829f802de074600b783b8802de0e0200b781db802de069a00b781a3802de117e00b780ef802de018e00b7804c802de0c2e00b78018802de006a00b7801b802de00da00b78039802de0d6200b781c0802de016e01eb83d4807ae102201eb819c807ae03d6050382608140e0a0e050381a78140e0cde050381a28140e057e050381298140e0ba6050382568140e0de60503815c8140e0a3a050383468140e0406050380ff8140e0e66050383508140e0d460503829180d6a04a7091f0129c0d1c04a700690129c14fc04a708bf0129c1c0404a706170129c00d404a706b10129c0e0404a707a90129c01cc04a7006d0129c0e8c04a7034d0129c0d2c04a7090b0129c080404a703410129c0cdc04a7033b0129c0cfc04a704dd0129c148c04a707ad0129c13f404a708330129c1dfc04a7035f0129c133404a700290129c138c04a703bd0129c094c0ef904c1848f813060a7e04c181c0813060f5204c184858130602b604c181d1813060ee204c181a681306069604c181a381306117e04c181d08130606ba04c1819f81306067604c1819b81306068204c1836681306084204c1815e80b720683033301a0c247c0683090b01a0c22fc0683032d01a0c0d7c0683036101a0c164406c502dd801880b76005a02dd82e980b760baa02dd836c80b7609e602dd82b280b7611e204c080f5c242c03d708bf00f5c247c03d7077100f5c04fc03d7015b00f5c02dc03d7081100f5c0ce403d700c700f5c077c03d7034900f5c22b403d700f700f5c24d403d7028500f5c0a1c03d7053f00f5c0edc03d7034d00f5c0d2c03d7034700f5c177403d7075d00f5c230403d7072f00f5c1f8403d7046700f5c07cc03d701eb016ec108405bb02bd016ec0ad405bb00cf016ec18ac05bb0401016ec0b2c05bb00ef016ec0fdc087101eb848f807ae121601eb83ae807ae0bba01eb829f807ae117e01eb8380807ae0c2e01eb801a807ae0d6201eb81c0807ae0f5201eb8036807ae00ba01eb8142807ae04fa01eb80df807ae076e01eb81a6807ae069601eb81a4807ae068e01eb815c807ae0a3a01eb8071807ae080201eb8102807ae01b601eb81f2807ae03da01eb8085807ae0a0e01eb81d0807ae06ba01eb81aa807ae089e01eb80248179a0217034f0085c158c0685) (ReplayFast.packedGroup 3 0x61e80fac02dc03eb091f00fac242c03eb015d00fac1d9c03eb038b00fac119403eb073300fac1ce403eb01f50219c0f74086704330287c1aa4105104338485810ce117e0433848f810ce0ee2043380ae810ce10220433819c810ce067a043381c0810ce0a32043381a4810ce069a0433809f810ce0e72043381cf810ce0a7e04338162810ce102e043382198143e119a050f83378143e0f2602e280fac242c03eb091f00fac0d2403eb034d00fac02dc03eb015d00fac1d9c03eb013f00fac22fc03eb070100fac0e2c03eb01df00fac185c03eb003500fac032403eb00c700fac119403eb027d00fac09dc03eb020d00fac06f403eb01a500fac19bc03eb01f50287c03dc0a1f06b10287c24ac0a1f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38b812d80e2e03be038b848580e2e018e038b806480e2e0696038b845f80e2e069a038b810680e2e08f6038b801980e2e1282038b819e80e2e00e2038b829f80e2e0746038b817180e2e069e038b81a180e2e110e038b813980e2e067e038b849380e2e065a038b826c80e2e09ae038b847380e2e0db2038b82e880e2e0a86038b82c280e2e1086) (ReplayFast.packedGroup 0 0x38b848f80e2e068e))))
def a1 : List (Nat × Nat) := [(91,0xe406a031415c0a104f024410a041), (133,0x1dac2f00fc07c01d80b0041), (159,0x7f83c41c80e106a033c1760b7), (245,0x3880ff07e03d01dc0e407003501a00cf064831413a085), (250,0xe4070835018a0ae04f024410a041), (297,0x5d108003801a00cc05702b015009103f81e4082030), (366,0x1c08d5e5d00a082f013c09d04c024410006101f00ec06e020), (369,0xed40c805882b813c09c04c0244100041), (416,0x6362e884001a00ae05602a0122041), (453,0x4041f80e006402c415c09e04e0260122041), (477,0x1c20cd05d8274128091), (608,0xe046af0a084001c00c905702b01500a104f0244110041), (641,0x35784041fc0fa070035015c0ac054027813a09804881a0082030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df007bc031c01ef00c9007bc029c01ef0129007bc185c01ef0767007bc0f8401ef0811007bc230401ef005d007bc119401ef0733007bc071c01ef0339007bc0cf401ef0381007bc1ea401ef0275007bc03dc022b02c5008ac0ae4022b0487008ac12c4022b01ed008ac045402a7011b00a9c035c02a700db00a9c0fbc02a7041900a9c1c9c02a7018100a9c0c2402a7066f00a9c054c070b050701c2c07cc070b03a101c2c0d74070b044f01c2c0d54070b0043022640b16070202c5845f80b16123e02c5838080b160c2e02c5801880b16005a02c581d180b16069602c581a380b1604a602c5828380b16074202c581ae80b16067e02c5819d80b16066e02c581a080b160ba602c582ea80b1609f202c582b28166204a7091f0129c14fc04a703810129c1ea404a708bf0129c1c0404a706170129c00c404a7034f0129c0d1404a702530256409d603ea0275848f809d60a7e02758485809d6016e0275809e809d6117e027583b8809d6014e02758094809d610220275819c809d6067a027581c0809d60f52027583b3809d60e6602758380809d603be0275830b809d60066027581a6809d6069202758460809d6019202758063809d6050a0275813e809d60506027581cf809d6068e0275812d809d60746027581a5809d6058a02758287809d604ea038582e380e16057a0385821380e160cde0385809a80e160a0e038581f780e160742038581ae80e1603f20385819f80e1605ba0385810c80e1606760336813ac247c04eb053f013ac0ce404eb033d013ac0e0404eb07a9013ac22fc04eb0701013ac077c04eb0617013ac01cc04eb006d013ac242c04eb00a7013ac032404eb00c7013ac0e8c04eb034b013ac0d1c04eb08d5013ac0b8c04eb032d013ac07ac04eb034f013ac19bc04eb0345013ac249c04eb0069013ac062c04eb05c9013ac0cfc04eb03c3013ac139c0e51013d83f581d920253091f0094c0d2c025308bf0094c0d340253020d0094c11ec0253006d0094c00d4025301f50094c02dc0253027d0094c0a0c0253053f0094c0e8c0253090b0094c1dc4025307010094c0edc025303490094c0d1c025301df0094c031c025300c90094c029c0253019b0094c0694025301a10094c1d9c025303e10094c1194025304330094c03dc025306b10094c0e040253013d0094c1094025302bf0094c09d4025302b90094c121c0253051d0094c1bbc025301ed0094c080c025301b30094c21f40253082d0094c1c9c025305070094c04a4070b03a101c2c0d74070b040f01c2c1b34070b01db0233409d6123e027581a6809d61216027583b8809d603ea0275829f809d6016e02758053809d60336027580d2809d60ece0275813e809d60506027581f0809d608660275809e809d6084a0275815f809d606960275845f809d6041a0275823d809d6006a02758064809d6018e0275807b809d60d62027581c0809d608ca027580d0809d603be0275801b809d6006602758142809d6050e027581d1809d60e02027581a4809d6068e02758262809d60c3602758213809d6086e02758394809d603e202758082809d611060275843d809d603da027580fd809d604ea0385828380e160742038581ae80e16067e0385816e80e1606760385819b80e1606660385845980d8204eb091f013ac0d2c04eb08bf013ac0d3404eb047b013ac01cc04eb006d013ac017404eb0037013ac00c404eb0347013ac096c04eb053f013ac0d3c04eb0345013ac20b404eb07cb013ac1a4c04eb04ad013ac09d4070b073101c2c07ac070b044d01c2c1484070b064301c2c1a6c070904c5848f81316069604c5845f81316069a04c581068131608f604c5801a813160d6204c580e381316006e04c5801981316074604c58485813160ee204c5838081316069204c581a381316098a0541828381506124a054181d081506067e0541819d81506066e054181998150606c60541827781506116603608277c23ac0ba504c5848f81316069604c5845f81316069a04c581068131608f604c5801a813160d6204c580398131600da04c5802e81316006204c581a38131604b604c5829f81316074604c58485813160ee204c5838081316076e04c581a481316069e04c581a28131600d204c582568131603d604c583b981316098a04ef81e1813be040604ef8416813be0d2e04ef837f813be005604ee8262c1094098b02bf0262c0834098b02b50262c21e4098b07270262c06ac098b08770262c07c4098b03f90262c07bc098b02e50262c103c098b01db0262c119c098b05df0262c13f40899046781968119e06620467819a8119e06720467819f8119e06aa0467819d8119e0e0a0467819b80cca03d7091f00f5c14fc03d7034f00f5c0e0403d7034b00f5c22fc03d7034d00f5c11ec03d7007100f5c01b403d7003700f5c00cc03d7034900f5c242c03d7052300f5c0d7403d7033f00f5c0efc03d7033b00f5c0cdc116d013d807b804f6050a013d8143804f6076e013d81a6804f60696013d81a4804f6068e013d82ee804f60eba013d8396804f608ce013d80f5804f607ea013d828f804f6056a013d8070804f601c6013d83bd804f60db6013d80d4804f601b6013d809e813160e5204c5844181316096204c4828fc033c0a3f0879028fc10140a3f01af0393410ce016e04338485810ce014e043383b3810ce034204338064810ce018e043380ef810ce123e043381a5810ce117e043381a6810ce041a0433823d810ce00e604338036810ce006604338018810ce03ea04338142810ce04fa04338141810ce073e043381a3810ce04b60433829f810ce0746043383b8810ce069204338162810ce12820433819e810ce0a1e043382198147e084a051f82e38147e0b92051f81718147e0e52051f81a78147e068a051f80348147e095a051f81968147e124e051f819f8147e0a46051f81e18139a0867090b0219c029c086707670219c247c0867075d0219c10cc0715050f815c81e42086702830219c0d340867034b0219c1bc4086702bd0219c03bc086d) (ReplayFast.packedGroup 3 0x328808ac02dc022b00fd008ac03dc022b090b008ac031c022b091f008ac1d74022b093d008ac066c022b00c9008ac0d2c022b08bf008ac0d34022b020d008ac11ec022b0035008ac00c4022b0287008ac0a14022b02f9008ac2484022b0101008ac0a0c022b0771008ac0edc022b0349008ac0d1c022b0421008ac0af4022b06c1008ac033c022b02db008ac10bc022b01d1008ac03bc022b077b008ac07cc022b072d008ac2214128500f78106803de123e00f78485803de117e00f7805c803de017600f780de803de037600f7833780b8a016f027d005bc0a0c016f091f005bc14fc016f090b005bc1dc4016f0701005bc0d34016f0349005bc0d1c016f08bf005bc02dc01ef01f5007bc04f401ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc9008ac0d2c022b08bf008ac0d34022b020d008ac11ec022b0033008ac077c022b0941008ac066c022b00a7008ac0a1c022b0285008ac0be4022b0921008ac0404022b02ed008ac09dc022b0349008ac1d74022b093d008ac0454029702b900a5c1624029700e300a5c04a40297035b00a5c221c127d01298396804a6029601298202804a605c2) (ReplayFast.packedGroup 1 0x8ac02dc022b00fd008ac03dc022b0099008ac247c022b0347008ac096c022b090b008ac031c022b))))
def a2 : List (Nat × Nat) := [(91,0x72035018a0ae04f024410a041), (123,0x10107083201620ae0508278122041), (138,0x4041fe0d406282c415c0a104f024410a041), (148,0x7f83e81dc0e606a034019e0c805f023810c04e), (158,0x3141600ae0500278122085), (245,0x1dacd5e5d107002b81500910400180082030), (297,0x1dacd5e10007f03801a00cc05702b015009e04c0244082030), (354,0x1abc2000fe07003401980ae05602a013c098048810406000e), (563,0x6b02e884b01980ac05400f006002a), (631,0x1740388141067827812208f01f00c005e020), (647,0xf807003501900b70500264128088), (655,0x7f83c41dc0e406f033c1920be05d82e416e037)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a9000ac22fc002b0701000ac077c002b0617000ac00cc002b0031000ac00b4002b090b000ac0324002b0347000ac096c002b03a3000ac1dc4002b034b000ac0cfc002b035b000ac0d54002b033b000ac0d4c002b04a3000ac0cdc002b0047000ac212c002b00150115c24dc045708090115c203404550327848580c9e117e0327848f80c9e0ee20327805380c9e10220327819c80c9e067a032781c080c9e0a320327838080c9e03be0327830b80c9e005e0327806480c9e018e0327817b80c9e05e6032780fb80c9e0a7e032781a680c9e06960327805c80c9e064e037180a380dc60ca6037183c980dc6067e0371815f80dc60c0a0371819d80dc603e20371819b80dc60682062280a3c242c028f00a700a3c1e5c028f01ff00a3c22fc028f091f00a3c1c04028f01df00a3c185c028f007300a3c07dc028f053f00a3c0e8c028f034d00a3c0d1c028f02e300a3c051c06e3034f01b8c0d1406e302bf01b8c1b1c06e3006901b8c081c08b10327845f80c9e123e0327838080c9e03be0327830b80c9e006e0327801880c9e1216032783b880c9e014e0327840880c9e06720327806480c9e018e032783ae80c9e0aba032780a380c9e0ca60327819f80c9e06b60327819d80c9e066e092280a3c22fc028f091f00a3c1c04028f01df00a3c185c028f007100a3c01b4028f090b00a3c1dc4028f00a700a3c2044028f00c900a3c031c028f034700a3c096c028f053f00a3c0d2c028f02e300a3c2354028f034f00a3c0d0c028f032d00a3c0d04028f027300a3c249c028f033700a3c0cfc028f04dd00a3c1384028f03a100a3c1c2c028f04a100a3c01ac0dd90115848f80456050e0115814280456016e0115817c8045612420115817b8045602020115807e8045605de011581768045605060115813c8045604ee0115829f80456074601158485804560ee2011581db80456069a011581a5804560692011581a380456117e011581068045608f60115801880456006a0115801b8045600ba0115808a8051e027a014783a18051e1146014782398051e028e032780e780c9e0de60327815c80c9e0176032782c480c9e01c20327815f80c9e01c60327821280c9e07ea032780c980c9e0b62032783ec80c9e03ce0327819380dc60db6037180f980dc603720371806e80dc6039a037180b380dc6110a037181c280dc6066e037183c1824e202cf034b00b3c174c02cf04f104184051e123e0147805b8051e0202014781a48051e05de014784858051e022a014784518051e06960147845f8051e069a014781068051e08f60147801a8051e05da014781418051e05ee014783a18051e0d620147809e8051e01fa014781428051e04ee0147829f8051e0ee2014781db8051e068e014781848051e0842014782d38051e057a014783608051e019e014780668051e07de014782128051e016a014783948051e028e016780ab8059e0bf6016781b8810b2028f076100a3c16c4028f059b00a3c051c02cf01490216402d6057a00b5805a8059e02ce043881f7c247c07df034701f7c0d2407df028501f7c0edc07df034d01f7c0af407df06c101f7c033c07df02ef01f7c242c07df08a301f7c0bb407df028301f7c0bdc07df074301f7c0d2c07df08bf01f7c083407df047b01f7c017407df003701f7c00d407df003101f7c0a1c07df02f901f7c248407df010101f7c0e8c07df075d01f7c064c07df02db01f7c16c407df07d901f7c10bc07df01e701f7c074407df00ef01f7c1dec07df01f301f7c250c07df088501f7c0e1407df033701f7c1e0c12710385845f80e1606760385838f80e160a46033e8184c247c0613034b0184c22fc0613034d0184c08340613047b0184c0e8c0613090b0184c1dc4061300b90184c06f4061301bb0184c19bc061305070184c0e840613033f0184c249c061305c5049240456123e011581a580456117e011581a680456041a0115823d80456006a0115805b8045602020115807e8045603ee011581428045604fa01158141804560a7e011581d1804560692011581a3804561216011580ef80456018e0115806480456014e011583588045607020115808a80c260ece030981f080c2604ea0309828780c260612038583ae80e16057e038580a980e160a0e0385817180e160742038581ae80e16067e0385816e80e1606760385819b807d20613091f0184c0d340613038b0184c0af40613061b0184c0fdc084d027580e3809d60062027583b8809d6069a027581a5809d6068e027580de809d6037602758337809d60a0e027581d0809d6067e0275819d809d6066e027580fa809d60ba602758475809d606c602758492809d60de60275815e809d6096a027580e88060203eb033300fac00dc03eb003500fac00cc03eb08b101b0406060ba60181836c81102022b091f008ac02dc022b0101008ac242c022b00c9008ac0d2c022b08bf008ac0d34022b020d008ac11ec022b0035008ac031c022b06b1008ac0e04022b01df008ac03f4022b01f7008ac0a14022b053f008ac0e8c022b0771008ac1c04022b03b7008ac0d24022b0347008ac03dc022b011500c0c1094030302bf00c0c1b04030302b900c0c10840303015300c0c141c030303a100c0c0d740303033f00c0c0b740303033b00c0c0cb40303046700c0c0cdc0303033300c0c0d8c0303001901b04054e123e015384858054e0192015381a58054e117e015381a68054e08f60153801a8054e018e015383588054e03be015380398054e00da015380188054e068e0153812d8054e0a7e015381d18054e0402015381a78054e068a015380348054e095a015380f58054e0ee6015381e18054e0296015382ef8054e09fa0153843781fd20297032d00a5c0cc40297033500a5c247c0297090b00a5c03240297003500a5c031c029706b100a5c077c0297007300a5c01b40297053f00a5c0e8c0297070100a5c0d340297034b00a5c0d1c0297033f00a5c119c0297033b00a5c0d4c0297002900a5c0cdc0297004d00a5c18540297036300a5c20bc0a41) (ReplayFast.packedGroup 3 0x340800ac242c002b08bf000ac247c002b0771000ac029c002b0811000ac0ce4002b033d000ac0e04002b053f000ac1ea4002b0701000ac077c002b0617000ac0174002b0035000ac0324002b00c7000ac0804002b020b000ac1d74002b06e7000ac0054008f03410023c2214008f03370023c0cec008f04e10023c0cfc008f04dd0023c011c045705230115c1afc045704f502dc40056117e0015848f800560e02001580ef800560c2e00158018800560a7e001581d1800560696001581a380056121600158100800560ba60015836c80056002a022b81d0808ae0a46022b835f808ae0a0e022b8279808ae0bfa034e800ac1754002b05d3000ac0ce4002b033d000ac0e04002b091f000ac14fc002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x158485800560ee20015838080056076e001581a6800560696001581a380056117e001580ef80056018e0015806480056014e00158408800560c2e001583cb8005606720015819e80056070200158193800560842001583d480056057a0015836080056002a004781298011e0a0e004781d08011e06ba0047819f8011e05ba0047819d8011e066e) (ReplayFast.packedGroup 0 0x56123e0015829f800560746))))
def a3 : List (Nat × Nat) := [(10,0x2000e506a03301900c505882b814209e04c0250122041), (90,0x1fa0db06282ec13a085), (138,0x80835018a0ae04f024410a041), (163,0x2000fe07283301900c505882b813c09c04c0244100041), (165,0xd605d10a083f81980c805882b812207f03c81840a8041), (169,0x76b07f03801980c805882b813c09804882000c8041), (179,0xba01c408f027812205e01f0080030016), (192,0x5d008f027813003e01b808003400e), (250,0x6362e885041a00ae05602a014009101f00ec06e030), (314,0x357871028210107883841a00cf05702b01500a004f025012208f04600f8060020), (388,0x35784041c20c805702b01500a104f0260122041), (403,0x10007283841980c806282c415c0a104f0260122041), (450,0x32f85801c008002f014009e041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1158104804560eba0115819b804560f76011584528054a0203091f0080c0d2c020308bf0080c0d340203020d0080c11ec020300330080c00c4020302870080c0a14020300150080c0b4c020309210080c0b44020300fb0080c0a0c020303470080c096c0203053f0080c242c020307710080c0edc020303490080c011c02030101008ac1084022b02bd008ac10bc022b02b5008ac0744022b00eb008ac03bc022b02b7008ac033c022b038f008ac21dc022b077b008ac082c022b01f3008ac0294022b0943008ac0cfc022b032d008ac0cec022b0331008ac0cdc022b0335008ac0ccc022b0783008ac226c022b0353008ac0d7c022b0001010c4040605060101814380406050a0101800a8040601f6010181688040605a60101802380406123e010181a580406117e010181a680406041a0101823d80406006e010180188040604fa010181d180406068e01018485804060172010180de80406037601018275804060cde010180e3804060a0e010181d080406067e0101819d80406066e0101805b80406065a010183e08040601fa010182958040606c60101849380406087e0101815d8040603b60434807ec0ccc01fb034b007ec0d2401fb01d9007ec1bf401fb02b7007ec183401fb01d7007ec0d8401fb05a503df402de0ba600b7836c802de0df205d08023c247c008f034b0023c22fc008f034d0023c0834008f047b0023c00cc008f00310023c2484008f053f0023c242c008f07710023c0edc008f03490023c0d1c008f01df0023c031c008f00c90023c03dc008f04210023c0af4008f042f0023c0ad4008f01d10023c03bc008f00cf0023c21dc008f077b0023c082c008f01f30023c0294008f09430023c0cfc008f032d0023c0cec008f03310023c0cdc008f03350023c0ccc008f03630023c0d4c008f035f0023c18840aed0015848f80056068e0015812d800560a7e001581d1800561216001583b8800560e02001581a68005606920015845f80056016e001580fb8005601fa001580808005605f20015808a80056002a004783798011e0572004782c48011e05760047815f8011e008e014780ae8051e0176014782da8051e0f2e014783b38051e090e0147845d8051e03be014784088051e03220147839c8051e03da0147830b8051e0672014783378051e0856014780368051e00e20147819e8051e0a0e014784928051e03e2014781d08051e11320147819f8051e1036014784808051e06760147819b80d8a008f091f0023c0d34008f00b70023c0404008f00fd0023c0be4008f03490023c0054008f02b90023c1624008f02bf0023c0aec008f06f30023c073c008f01150023c0bdc008f02f30023c0bbc008f01bf0023c242c008f07710023c051c008f08a30023c0fc4008f049d0023c1f74008f01ff0023c082c008f004700f3c1ed403cf038100f3c0cf403cf06b100f3c0ce403cf003503fd4011e123e004781a38011e04b6004781d18011e1216004783b88011e069a004781a58011e117e0047823d8011e005e004780188011e00660047801a8011e006e0047802e8011e014a004783588011e067e0047819d8011e066e004783c18011e1282004781ad8011e06aa0047849c8011e0ba6004784188011e1196004780238079e101201e7819a8204a028f091f00a3c0e8c028f090b00a3c1dc4028f070100a3c22fc028f01df00a3c0324028f00a700a3c2044028f061700a3c1e5c028f033900a3c0cf4028f014700f3c19bc03cf050700f3c249403cf03a100f3c0cfc03cf033b00f3c0cdc03cf034100f3c0d8c03cf05d300f3c1ddc0d4d0147848f8051e0a7e0147819c8051e067a014781c08051e0f520147845f8051e0e020147830b8051e00ba0147801b8051e0066014780188051e005e014781a38051e04b6014781d18051e1216014783b88051e0416014780c88051e014a0147819f8051e06760147819b8051e068201478023820c2014b091f0052c14fc014b034b0052c0d1c014b090b0052c0804014b03a10052c148c014b06bf0052c141c014b078701a74011e0ba6004781a58011e00260047819c8011e067a004781a38011e067e004781ad8011e06aa004781a98011e063e004784658011e0f4e004784618011e0022004784398011e048e0047836b81432002b0115000ac02dc002b0101000ac03f4002b01f7000ac09f4002b0283000ac247c002b0347000ac096c002b053f000ac242c002b0771000ac1c04002b034d000ac0d2c002b08bf000ac0054008f013d0023c077c008f00c70023c0324008f00a70023c2044008f06170023c1e5c008f07670023c0f84008f03390023c01b4008f00710023c0644008f01c70023c0524008f033d0023c0b14008f042b0023c0f74008f03810023c07c4008f01ed0023c1464008f07230023c011c014b080f0052c19bc014b07930052c2264014b05310052c2404014b03510052c08cc014b02170052c1aac04410047845f8011e123e004783808011e03be0047830b8011e005e004784858011e014e004780648011e018e004781a58011e028e004783118011e0ca6004781a08011e067e0047819d80cda002b0115000ac247c002b0287000ac0a14002b00b7000ac0be4002b0921000ac0bdc002b02f3000ac0404002b00fd000ac0bbc002b02ed000ac0a0c002b0279000ac242c002b0771000ac1c04002b03b7000ac0d34002b034b000ac0d24002b0347000ac22fc002b00150023c1d0c008f08a30023c0f6c008f049d0023c1f74008f04710023c079c008f00a50023c1d74008f04210023c0af4008f06c10023c033c008f00470115c0744045700ef0115c0f4c045701f30115c08ac05cf06530173c1ed405cf033f0173c0e0405cf033b0173c1ac405cf03370173c00d405cf07830340408ae123e022b81d1808ae069a022b81a5808ae068e022b845f808ae08f6022b8018808ae006a022b801b808ae00ba022b84a1808ae110a022b81c2808ae066e022b83c1824e2008f034d0023c0af4008f03b70023c10e4008f00f10023c0b9c07ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x487008ac0f94022b02bb008ac0afc022b00e3008ac02ec022b01cd008ac035c022b00db008ac1094022b0667008ac1dec022b020b008ac07cc022b00a5008ac059c022b033f008ac0cb4022b033b008ac0cc4022b0337008ac0cd4022b0333008ac1e0c022b089b008ac0864022b0353008ac000406bd0101848f8040606960101845f80406069a010181068040608f60101801a8040600620101800a8040605a20101807d8040601fe0101816380406050a0101813e804060506010181a38040604b6010181d18040612160101808080456027a011583a28045603be01158063804560192011580538045605c601158358804560ece011581f080456038e0115813a80456016e011581c58045603ea) (ReplayFast.packedGroup 2 0x203091f0080c0a1c020302850080c0054020302d30080c2484020302cf0080c03ec020300ff0080c09f4020303470080c096c0203053f0080c0e8c0203090b0080c1dc40203034d0080c0d2c020303490080c22fc0203020d0080c11ec020300310080c00cc02030101008ac073c022b02b9008ac1624022b))))
def a4 : List (Nat × Nat) := [(10,0x35018a0ae04f024410a041), (35,0x2020f406e03201620ae052028413c09804a0244118041), (82,0xd6214107002440fc041), (91,0xba011e04f027013003e01d80dc04000e), (126,0x31b174438812e06282c015209104280f806000e), (128,0x40418a0ae04f024410a041)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d007dc1c3401f70207007dc03ec01fb0653007ec0cfc01fb035b007ec0cec01fb03370491403ee117e00fb848f803ee0e0200fb80ef803ee0c2e00fb8038803ee00da00fb801d803ee005a00fb8485803ee037600fb83b8803ee02ba00fb8408803ee019200fb8063803ee0eba00fb8105803ee068e00fb812d803ee0a7e00fb81a4803ee040200fb8171803ee11aa00fb81a7803ee0ffa00fb84a3803ee065a00fb81a0803ee04e600fb80f8803ee124e00fb819b803ee085200fb819f803ee09c200fb80f6803ee0a6a00fb8250803ee0b6600fb8387803ee004a00fb8030803ee11da00fb82a78083a002b091f000ac0d1c002b025b000ac14fc002b03a3000ac242c002b0771000ac0d34002b034b000ac0d24002b08bf000ac06fc002b027d000ac0a1c002b0285000ac005401f700ff007dc03ec01fb0103007ec0b3c01fb02d3007ec248401fb0101007ec03f4027b01cf009ec1bcc027b02b9009ec1624027b0487009ec0f94027b02bb009ec0afc027b00e3009ec02ec027b00d7009ec036c027b0667009ec051c027b048d009ec19bc027b047b009ec141c027b0031009ec00cc027b0035009ec00dc027b03a1009ec1ac4027b033f009ec0e04027b033b009ec0d74027b0337009ec1e0c027b0941009ec2524027b0925009ec0d54027b05e7009ec0cc4027b0157009ec0cd4027b0341009ec0d4c027b05d3009ec20c4027b004b046c403f6020200fd800a803f6059e00fd8168803f601f600fd807f803f6058e00fd813e803f6050600fd848f803f60a7e00fd81d1803f6121600fd83b8803f60e0200fd81a6803f6069600fd81a3803f6117e00fd807e804f6027a014981e2805260e8a014980ef80526018e0149806480526014e01498408805260c2e014981f08052606720149801880526038e0149819e80526058a0149805b8052607020149810580526065a014983d480526014a0149819f8249a01fb0101007ec247c01fb0287007ec0a1401fb0015007ec0b4c01fb0921007ec0b4401fb0103007ec03ec01fb00ff007ec0b1c01fb0283007ec06fc01fb0279007ec09dc01fb053f007ec0e8c01fb090b007ec1dc401fb03b7007ec0d3401fb034b007ec0d2401fb0347007ec22fc01fb00fd00a4c1084029302bd00a4c10bc029302b500a4c03ac029300ef00a4c0adc029300cf00a4c1e840293014700a4c1eec0293014900a9c123402a7066f00a9c0e3c02a7047b00a9c141c02a7003500a9c00dc02a703a100a9c1ac402a7033f00a9c0e0402a7033b00a9c0d7402a7033700a9c0b7402a7078300a9c24e402a7034100a9c055c0bcd0149848580526123e014983b8805260842014981d1805260e02014981a580526068e0149845f8052603be0149806380526014e014984088052601320149830b8052606720149801880526006e0149819e8052604a6014984a4805260bce014983f1805260c12014983f38052605e2032880a3c1cbc080100fd813b803f6002a00fd8163803f6073200fd8080803f6123e00fd8143803f6050a00fd8169803f6124200fd8081803f601f600fd807f803f60a7e00fd81d1803f60e0200fd81db803f6069600fd81a4803f6068e00fd8485803f6117e00fd80ae803f6017200fd81d4803f603e600fd80a3803f60b3600fd80e3803f60e3200fd80a4803f6075a00fd81eb803f60bde00fd807e8054e079e0153817f8054e01ba015381548054e03ce0153840d8054e0ca60153819f8054e06760153819b8054e042e015380a980d02042f05d3010bc1754042f05d1010bc004c042f0629010bc163c042f0393010bc0024046901e7848f8079e076e01e781438079e050a01e7800a8079e05a601e784908079e069201e7813b8079e058e01e781cc8079e121601e780ae8079e020201e780a38079e0b3601e7838c8079e075a01e7829f8079e075201e780a48079e07ae01e782f78079e01f601e780818079e03e601e780e38079e01fa01e781e78079e05fe01e7806e8079e055201e781ec8079e059201e7813c8079e08d601e7807f8079e074601e781a68079e069601e781a38079e040201e7845f8079e08f601e780188079e00e601e7805b8079e065a01e780a98079e096e01e781908079e124e01e780788079e041201e7819f8079e040e01e7835f8079e0c9a01e7803480c5202a7032d00a9c242c02a7015d00a9c166c02a701c700a9c247c02a7034700a9c096c02a7053f00a9c0e8c02a7077100a9c1c0402a7034b00a9c22fc02a7090d00a9c10d402a7089f00a9c076c02a7033700a9c14ac02a707c100a9c0ecc06c500fd8080803f6002a00fd807d803f6123e00fd829f803f6074600fd8485803f60ee200fd8380803f6069600fd81a3803f60dfa00fd848c803f6113e00fd819b803f601fa015383fd8054e123a0153819c8054e0f260153819e8054e0a320380807ec247c01fb03a3007ec0d2c01fb0347007ec22fc01fb0031007ec00dc01fb00b7007ec1f0401f9014784858051e02ba0147800a8051e0202014781d48051e03e60147807d8051e03d2014780df8051e123e0147829f8051e0746014783b88051e0e020147845f8051e03be014780638051e0192014784088051e0c2e0147819c8051e067a0147808a8051e075a014780a38054e0ca6015384508054e067e015384928054e06760153819b8054e0682015381b18054e0ba6015383bb81a9a028f08bf00a3c247c028f070100a3c077c028f061700a3c01cc028f010100a3c0054028f00fb00a3c14fc028f03a300a3c0d34028f034700a3c0b8c028f034f00a3c19bc028f034500a3c0afc028f06c500a3c01a4028f0207018a40456117e0115848f804560e02011580ef804560c2e0115801b80456006201158485804560ee2011584088045606720115806480456018e0115808a8051e0ca60147819f8051e06b60147819d8051e066e0922808ac22fc022b091f008ac1c04022b01df008ac185c022b090b008ac1dc4022b0811008ac0324022b00c7008ac2354022b089d008ac0cdc0681) (ReplayFast.packedGroup 4 0x2fc242c00bf01bb002fc22fc00bf091f002fc1dc400bf015d002fc204400bf0339002fc0cf400bf0701002fc077c00bf0617002fc01c400bf006d002fc00d400bf002f002fc032400bf00c7002fc1d7400bf020b002fc0d1c00bf025b002fc14fc00bf034d002fc0d2c00bf0201002fc24bc00bf034f002fc1ff400bf010b002fc16ac00bf0445002fc07b400bf0429002fc07c400bf0623002fc251c00bf0387002fc0d0400bf0029002fc0cdc00bf0467002fc0cec00bf0709002fc16b400bf04dd002fc017c01fb00630109403ee121600fb80dd803ee02ba00fb800a803ee123e00fb81cf803ee0ee200fb845f803ee01f600fd82da803f60f1600fd8285803f60e5e00fd8161803f6031a00fd80f4803f6093600fd81d4803f60e7600fd83d2803f603e600fd819c803f601fa00ff8329803fe067e00ff81ad803fe067600ff81a9803fe066e00ff81a08234201fb090b007ec247c01fb0771007ec22fc01fb07a5007ec0d3401fb034b007ec11ec01fb089d007ec0cdc01fb0783007ec0d0411a900fb8485803ee037600fb80ae803ee01f600fd80f4803f6093600fd81d4803f603e60114807dc22fc01f7091f007dc1c0401f701df007dc185c01f70037007dc00c401f7090b007dc06ec01f70771007dc057401f70811007dc0ce401f700c9007dc031c01f705dd007dc005401f7039f007dc14fc01f70349007dc0b0401f7073d007dc124c01f702f3007dc0be401f702f7007dc245c01f7))
def a5 : List (Nat × Nat) := [(10,0x18a0ae04f024410a041), (47,0x3fc1f40f407603841bc0cc06482c415c09e04e026012208003b01900b4041), (125,0x1fe0e1064031415c09e04e0260122041), (163,0x4001fe0fa07b03c41c80be)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22b80e3808ae0516022b8146808ae0302022b8489808ae07ce022b83e0808ae03f2022b80ce808ae0b0202188110c242c0443015b0110c16c40443020b0110c247c0443034b0110c22fc0443034d0110c11ec044300a50110c0cfc0443033b0110c0cdc044300370110c1d74044300150110c0e8c044303490110c0d1c044305eb0110c07ec0443020f0110c1e0c044302130110c085c0443032d0110c24e4044303310110c0d6c04430339019a4085e123e021781a58085e117e021781a68085e08f60217801b8085e0062021781d18085e068e021782e98085e0baa021780a48085e067a0217826a8085e0672021782518085e066a021780138085e09a202178296812aa04270639008a4083e02b6020f80c68083e0dca020f80bc80fb203f7015b00fdc0adc03f7017f00fdc01fc03f703ed00fdc060c112501e7848f8079e069a01e7815e8079e0bba01e7800a8079e073e01e781db8079e069601e781a48079e068e01e784858079e02a601e781638079e059201e781688079e05aa01e782178079e01de01e780f3807ee02ae01fb80ac807ee06e601fb8161807ee0ef601fb806781b0203cf091f00f3c0d3403cf034b00f3c242c03cf001500f3c054c03cf02d100f3c0af403cf02d500f3c10bc03cf00ef00f3c03ac03cf01d100f3c1af403cf02d300f3c0b2403cf02c700f3c082c03cf08bf00f3c11ec03cf00a500f3c0cfc03cf033b00f3c0cdc03cf003300f3c00c403cf01d300f3c1d7403cf05dd00f3c0e7c03cf03b700f3c0d2403cf034700f3c16c403cf02c300f3c121403cf01bf00f3c164c03cf078300f3c033c03cf040500f3c07cc03cf037300f3c250c03cf063900f3c226c03cf01c101f9406fe067601bf819b806fe066601bf8197806fe123e01bf81a5806fe117e01bf81a6806fe08f601bf801d806fe006e01bf8018806fe0a7e01bf81d1806fe0e0201bf81a4806fe068e01bf8485806fe039201bf80ec806fe0ca201bf80bd806fe0c7e01bf80fc806fe0e4e01bf81f9806fe03f601bf80e3806fe030201bf8196806fe0f8201bf81b0806fe0f7e01bf8198806fe003201bf82d2806fe066a01bf8191806fe087a01bf8135806fe067201bf81a9806fe0a8e01bf819e806fe11c201bf846f806fe069e01bf8367806fe0ae2051080a9c0e7c02a702c100a9c124c02a7015902d84047e1216011f80c98047e123e011f83b88047e01fe011f82108047e011a011f81a68047e057a011f82ee8047e002a011f81db8047e0696011f81a48047e068e011f80638047e0192011f80538047e0146011f804c8047e034a011f809e8047e023e015380a9806fe058e01bf8164806fe05a201bf816a806fe05a601bf843a806fe0d7a01bf8217806fe056a01bf8319806fe01de01bf8067806fe021201bf81b98101202a7090b00a9c029c02a700c900a9c031c02a701df00a9c082c02a7091f00a9c0d2c02a708bf00a9c0d3402a7020d00a9c11ec02a700a500a9c0cfc02a7033b00a9c0cdc02a7003700a9c064c02a7075d00a9c0e8c02a7034700a9c04ac02a7015300dfc0cb4037f093900dfc0cc4037f035b00dfc0ce40669015384858054e0192015380ef8054e123e015381a58054e117e015381a68054e08f60153801b8054e0062015381d18054e068e015382e98054e0baa015380a48054e067a0153826a8054e0672015382518054e066a015380138054e09a201538296812aa0293091f00a4c0d1c029306d900a4c1754029305d300a4c0d2c029308bf00a4c0d340293047b00a4c00c40293002d00a4c0af40293025b00a4c14fc029303a300a4c1c040293010300a4c15440293050700a4c173c0293034f00a4c0d0c0293032b00a4c16a40293027300a4c2444029308e900a4c1a9c029304bb00a4c0dec0bd9012b8232804ae0e5a012b83d7804ae029a012b8084804ae020a012b8319804ae02560728808fc242c023f00c7008fc0324023f013d008fc0264023f091f008fc1dc4023f00ff008fc1084023f008d008fc047c029302d100a4c0b54029302d30023404f605f605f6808fc247c023f0347008fc096c023f01df008fc242c023f00c7008fc0324023f034b008fc22fc023f034d008fc0834023f047b008fc00cc023f0941008fc0cf4023f00a7008fc082c023f00a5008fc0cfc023f033b008fc0cdc023f0037008fc064c023f02bd008fc0054023f053f008fc0e8c023f0493008fc0454023f035b008fc24e4023f0937008fc040c023f034f0283404560e5a01008081c0e04020702dd01ae4040608ca010183d780406029a0101809180406023e010183198040602220728807fc247c01ff05dd007fc242c01ff0771007fc1c0401ff034d007fc0d2401ff08bf007fc057401ff00b9007fc06ec01ff00fb007fc017c01ff05b5007fc1e2c01ff072f007fc24b401ff0497007fc1f1401ff06c3007fc07a401ff049b007fc07cc01ff0727007fc061401ff07a5007fc0ce401ff00ff0080c194c0203033f0080c0d6c0203033b0080c0cdc020307830080c0d04020306170080c00c411a500ff848f803fe074600ff81a6803fe069600ff81a3803fe117e00ff823d803fe113a00ff8018803fe066e00ff81a0803f200bf00fb002fc242c00bf01bb002fc057400bf091f002fc0e8c00bf0701002fc0d2c00bf0347002fc22fc00bf01df002fc031c00bf00c9002fc185c00bf0031002fc00d400bf005f007fc07a401ff049b007fc0ea401ff00f3007fc07cc01ff00fd007fc0d0401ff0885007fc195c066d00fd82e9803f60db200fd82788174200bf08bf002fc247c00bf0701002fc077c00bf0617002fc00dc00bf0031002fc242c00bf01bb002fc1dc400bf015d002fc204400bf0339002fc032400bf00c7002fc03ec00bf075d002fc177400bf034d002fc0d2400bf073d002fc24b400bf07d5002fc07dc00bf02f9002fc0bdc00bf00f5002fc064400bf0759002fc07bc00bf02cb002fc06c400bf07f7002fc081400bf005f007ec194c01fb033f007ec0d6c01fb033b007ec0cdc1245) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa700f3c204403cf061700f3c0ce403cf002d00f3c029403cf033d00f3c0cfc03cf038100f3c0cec03cf035300f3c1ea403cf033700f3c0d0403cf05d300f3c175403cf010300f3c17d403cf055100f3c141c03cf024300f3c173c03cf034f00f3c0cac03cf07d300f3c244403cf06a701b14047e1216011f848f8047e0ee2011f807f8047e0842011f80468047e069a011f815e8047e0416011f800a8047e068e011f812d8047e0746011f81a58047e117e011f81068047e0326011f823d8047e0062011f80198047e014a011f819f8047e0676011f819b8047e023e01e780f3808ae02b6022b8110808ae05a2022b816a808ae059e022b835e808ae085e022b8319808ae0c96022b80e8808ae07e6) (ReplayFast.packedGroup 2 0x46705b50119c1e2c046702c30119c051c046701830119c069c0e4d022b81cf808ae0582022b8249808ae02b205b480f3c247c03cf034d00f3c0af403cf034700f3c096c03cf053f00f3c0e8c03cf090b00f3c1dc403cf070100f3c0d2c03cf08bf00f3c077c03cf00c700f3c032403cf))))
def a6 : List (Nat × Nat) := [(47,0x1fe0e106282c415c09e04e0260122041), (126,0xba011e04f027013005e01f00ec06e020), (127,0xff070831415c0a104f0260122041), (128,0x1c407703781a80d0067833411c084), (129,0x1c08d5e5d00a0838017809e04e826012208001f00ec06e020), (138,0x1c407f83b81a80d0067833411c084), (143,0x10107f831415c0a104f0260122041), (149,0x1c407f83b81a80d0067832411c084), (158,0x6282b01500a5), (164,0x3581abcba00fc070035019c0ae04f02741300910420200082030), (169,0x1c407883b81a80c806282c0122084), (223,0x1a201f80e4068032018a0b005602a413c0980488230114084040010403801a), (243,0x4001c00c805882b813c09d04c02440fc041), (253,0xf1077039019a0c905b82c0152091), (263,0xe203c41dc0cd06482c015a091), (265,0x1c407f83b81a80d00678334122084), (267,0x35817401f80e006a033815c0a804f02741300910420200082030), (272,0x1fe0ee07003501920c505802b813c09d04c0244100041), (277,0x1c408003c41a80c806282c0122084), (281,0x8003fc1f40f1068032018a0be05b82c0108044)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39f0128c0d1c04a3025b0128c14fc04a3090b0128c09d404a3032d0128c14ac04a3035f0128c0cc404a309270128c0d8c04a303350128c0ce404a303530128c0cf404a304a50128c0e0404a306b30128c075404a302510142c1464050b056b0142c2404050b02c30142c19d4050b02830142c16c4050b01ff0375409e6123e0279845f809e60cde02798283809e607420279819f809e606760279819b809e60696027981a6809e608f602798018809e6002a027981cf809e61216027980ec809e60dfa02798135809e605860279813c80a16050a0287840380a1e0ebe0287819c80a1e11a6035a8142c247c050b08bf0142c19bc050b05070142c0e84050b033f0142c0cec050b03370142c0ccc050b034b0142c0d34050b047b0142c01cc050b006d0142c00dc050b03470142c096c050b053f0142c0e8c050b03490142c09d4050b032d0142c0d84050b07bf0142c0cc4050b00190142c0cd4050b03390142c0a1406a502798399809e2050b033d0142c0e04050b05190142c0e84050b035b0142c12ac050b00230142c0a0c050b07ef025c40a0e0cea028382ac80a0e04e604a0813ec247c04fb0349013ec0d1c04fb034b013ec006404fb08bf013ec0d3404fb047b013ec00dc04fb03a3013ec12ac04fb0023013ec075c04fb0381013ec146404fb02b7013ec01b404fb025b013ec14fc04fb090b013ec1dc404fb03f3013ec199c04fb01c7013ec075404fb043d013ec19c404fb0463013ec243c04fb066d033a409e608ca0279831c809e6029a02798097809e60242027981bb81c9a04eb091f013ac0d2c04eb08bf013ac0d3404eb047b013ac00b404eb0347013ac096c04eb05d3013ac175404eb08d5013ac174404eb0241013ac17d404eb0335013ac23fc09a1026b848f809ae0692026b815b809ae0dfa026b80ec809ae0696026b845f809ae069a026b823d809ae005a026b81a3809ae04b6026b8485809ae0b62026b8388809ae0f36026b80ff809ae03ae026b80e0809ae04d6027583af809d60db206b68135c0ccc04d7034b0135c22fc04d7034d0135c11ec04d700370135c0d1c04d7025b0135c0e8c04d706dd0135c0d8404d706e903df4090e123e0243807f8090e117e024384858090e037a024383378090e0a0e024381d08090e067e0243819d8090e066e024380ba8090e02ba024380238090e0696024381a68090e041a0243823d8090e00660243800a8090e073e024381a38090e04b6024381a48090e0582024382498090e05da024381798090e05f60243817b8090e0ec2024383aa8090e023e024381848090e0f060243819e82502023f02b7008fc106c023f0651008fc026c023f012302044011e1216004780638011e0192004780508011e027a0047808f8011e05a20047816a8011e05a60046808fc03fc023f091f008fc0d2c023f08bf008fc0d34023f020d008fc11ec023f01df008fc242c023f00c7008fc0324023f00f7008fc1dc4023f0421008fc0d1c023f025b008fc00cc023f0941008fc0cf4023f0215008fc079c023f053f008fc1094023f0209008fc04f4023f01a1008fc0264023f019b008fc028c023f00a1008fc029c023f0073008fc0054023f039f008fc0e8c023f0201008fc0b04023f0493008fc07dc023f02f9008fc05bc023f06a5008fc1024023f0047008fc081c023f01ad008fc072c023f0729008fc047c048702350121c0cdc0487033b0121c0cfc048704df0121c184c0c990235848f808d6068e0235812d808d6121602358063808d60192023581a5808d6117e023581a6808d608f602358019808d603be023584a0808d6006e023581d1808d6040202358199808d61272023581af808d606c2023581ad808d6115e093e810ac247c042b034d010ac0af4042b034b010ac22fc042b047b010ac00c4042b053f010ac0e8c042b0347010ac040c042b0507010ac0d3c042b04ad01a24047e123e011f81a38047e04b6011f81a58047e117e011f81a68047e08f6011f80198047e1282011f819e8047e0702011f80398047e0062011f80168047e0a7e011f81d18047e0692011f80e48047e0202011f80918047e03e6011f809d8047e05be011f83198047e07a2011f80eb8047e023e021580f380856062a0215803480856004a021581a7808560a0e021584808085606ba021582f080856042a0235818d8165a03cf032d00f3c0cc403cf033500f3c247c03cf034700f3c096c03cf003300f3c250403cf033d00f3c0e0403cf051900f3c14fc03cf067500f3c029403cf033f00f3c0cec03cf035300f3c0cdc03cf033300f3c086403cf006101af4047e069a011f815e8047e0072011f829f8047e0696011f81a38047e0db2011f80818047e10e20506807fc005401ff090b007fc247c01ff0771007fc0d3401ff0349007fc082c01ff05dd007fc1d7401ff00ff008fc1084023f008d008fc047c03cf01e7011ac056c046b02350121c16d40487078b0121c1cbc048707c50121c0f5c048706c30121c0474048707270121c0fcc048701830121c18e4048705eb0121c0b1c048702c901b9408d61216023580ad808d6123e023581a3808d604b60235829f808d60746023583b8808d60e02023581a5808d6117e023580ef808d6018e02358064808d6014602358408808d60c2e0235819c808d6005a02358019808d6006a0235801d808d6014a0235819e808d6067e023581c0808d609820235819d808d60f52023582a8808d60a0e0235819b808d6069e023581a1808d6068202358139808d60ba6023582ea808d60db2023582e7808d611d202358195808d6122202358353808d606c60235826c808d609ae02358473808d6049a023582bd808d60d96023582c2808d60dda054c80f3c247c03cf034d00f3c0af403cf05dd00f3c082c03cf001500f3c0e7c03cf03b700f3c0d2c03cf034900f3c0d1c03cf090b00f3c079c046b022b011ac0b1c046b02c9011ac0b44046b02d5011ac10bc046b00ef011ac08cc046b0157011ac0564046b0373011ac0b0c046b03d3011ac033c0d81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x53f0023c242c008f07710023c0d34008f034b0023c011c023f0241008fc02e4023f0425008fc063c023f0243008fc124c023f0159008fc0054023f091f008fc124c023f016f008fc0234023f034d008fc0d2c023f039f008fc0b04023f02f9008fc14fc023f00b9008fc242c023f0771008fc03fc023f06a5008fc03bc023f0325008fc03a4023f0207008fc054c023f01ff008fc0af4023f06d5008fc22fc023f047b008fc01cc023f0033008fc0d1c023f025b008fc0e8c023f03b7008fc0d24023f011f013ac1d8404eb0639013ac0fcc04eb01c1013ac1ad404eb076f013ac037404eb0205013ac116404eb00a5013ac0cfc04eb033b013ac0cdc04eb0783013ac226c04eb0941013ac08540679024382128090e05a2024381698090e0aa602438077821da023f039f008fc0d24023f02c1008fc124c023f02f3008fc0bec023f0761008fc05bc023d0241802380906123e024181a580906117e024181a680906041a0241823d80906005a0241807f809061216024183b880906068e024182108090602ba024180de8090602e202418337809060a0e024181d080906067e0241819d80906066e024181218090603d20241813c8090604a202418403809060ebe024181a9809060ba6024182ea809060ba202418120817d204a3091f0128c22fc04a3066f0128c141c04a303a10128c0cfc04a3033b0128c0cdc04a303330128c0d2c04a3034d0128c11ec04a3006d0128c00dc04a300330128c005404a3) (ReplayFast.packedGroup 0 0x8f020d0023c03fc008f00150023c247c008f))))
def a7 : List (Nat × Nat) := [(35,0x101064031415c0a104f0260122041), (127,0x7f831415c0a104f0260122041), (243,0x2e885041fc0e006402b81580a804881f8082030), (266,0xd5e5d007f038013c09d04c0244100041), (282,0x6362e883381900b10570244100041), (289,0x8083f81f00f1070035418a0c005d827412203b), (296,0x3f81f80d006403141600ae05402781380980488200082030), (309,0x31b03941a00c505802a413c09c04c0244100041), (316,0x7f03f01bc0d006403141600ae054827813809804882000a8041), (318,0xd5e0fe06802c0152091046022010004f02080c005e02d), (321,0xe7e17807f03f01f008003f01d8092038)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67001c4007e0412001f848f8007e0696001f845f8007e069a001f823d8007e00e6001f80368007e0746001f81a38007e1216001f81008007e0676001f819f8007e0a46001f835f8007e0c9a001f834a8007e00d2001f827e8007e06ae001f81e18007e113a001f82e48134a003b091f000ec0d34003b02bd000ec242c003b034b000ec1dc4003b053f000ec090c003b08bf000ec0834003b047b000ec00d4003b0015000ec17ac003b06d5000ec0a14003b06b1000ec0854003b0781000ec138c003b001f000ec00740999017180ad805c6069a017181a4805c6068e0171815b805c602fe01718489805c600fe017182db805c6112601718328805c601a2017181f9805c6035605e880a6c08f4029b004700a6c247c029b034b00a6c22fc029b034d00a6c0834029b047b00a6c00d4029b00ff00a6c0054029b090b00a6c02e4029b01bd00a6c05c4029b017500a6c05dc029b066f00a6c141c029b03a100a6c0cfc029b033b00a6c0cdc029b012d00a6c0534060b00f90182c03cc060b01190182c1e0c060b092f035840466123e0119845f804660cde011982838046607420119819f8046606760119819b804660666011981a580466069a0119823d80466002a011981a3804661216011980ee8046602320305815580c16065a0305829580c1606be0305838380c1606620305819a80c1606720305819e80c1606b6030583e080b9e070202e7828c80b9e0e4602e7848f80b9e117e02e7833780b9e069602e781a680b9e08f602e7803680b9e006e02e7801980b9e0a7e02e781d180b9e068e02e7825580b9e005202e7800d80b9e05be02e7828880b9e120202e78335819d205bf091f016fc0d2c05bf08bf016fc0d3405bf047b016fc01c405bf0033016fc0d1c05bf025b016fc14fc05bf0701016fc1a4405bf04a9016fc145c06a102dd824c80b76079602dd80fc80b7603aa044a8155c00c40557002f0155c0d2c055708bf0155c174c055708d30155c1754055705d10155c004c0557060702634046602b601198399804660c72011983d780466023202ab808480aae0c8203f280a6c242c029b091f00a6c0054029b004700a6c08f4029b017100a6c05d4029b017700a6c04b4029b00ff00a6c22fc029b01bd00a6c19bc029b050700a6c0e84029b033f00a6c0cec029b033700a6c02e4029b034b00a6c0d34029b020d00a6c11ec029b003700a6c00c4029b03a300a6c1dc4029b014d0155c03d4055702a90155c1e0c055709230155c047c0557073303a740aa6076e02a981a680aa6069602a981a480aa6041e02a980c680aa60eaa02a9829780aa60cee02a982b580aa6060a02a9818080aa601ca02a981bf80aa6055600dc80a6c02e4029b090b00a6c056c029b091f00a6c0d2c029b08bf00a6c0d34029b047b00a6c00d4029b001500a6c17ac029b076100a6c1194029b009b00a6c24ac0d61009b817b8026e05e6009b815d8026e0daa009b84318026e0136014d808480f9a025b015b0096c0d24025b02b70096c05fc025b09130096c01fc025b088f0096c16dc025b08930096c1944025b03e70096c02f4025b02870096c17ac025b02c70096c0c4c025b04650096c1ccc025b06390096c04b40299028780c180a1e01060287809381022047b090b011ec011c047b015b011ec247c047b034b011ec22fc047b034d011ec0834047b047b011ec01cc047b006d011ec03fc047b053f011ec0e8c047b0771011ec0d1c047b0201011ec077c047b00c7011ec0324047b00a1011ec0684047b0107011ec1084047b0425011ec090c047b01d3011ec0824047b0285011ec0794047b0039011ec019c047b0337011ec0cec047b033f011ec148c047b06bf011ec1934047b0695011ec01a4047b04fd011ec0d5c047b03c3011ec2274047b05c902694019e065a0067801b8019e006a006780198019e123e006781a38019e04b6006781d18019e1216006783b88019e0e02006781a58019e0402006780e48019e117e006781998019e0a560067810c8019e112e0067844d8019e06be006781b08019e0c42006781b18019e0476006782d28019e0dd2006782f98019e0f120067811e8019e04d20067822a8019e00ce0450801cc247c0073034d001cc0af40073034b001cc22fc0073047b001cc00ec007300390143c00dc050f00350143c00cc050f00310143c00b4050f03470143c096c050f053f0143c0e8c050f090b0143c1dc4050f07010143c174c050f05d50143c1b64050f02150143c0cf4050f03390143c0cd4050f03310143c1344050f05270143c14b4050f04d90143c135c050f09030143c14cc050f03170143c21c4050f024d0143c157c050f05f30143c241c050f08030143c19a4050f07890143c09a4050f05bb0143c23c40a010285848580a16123e028583b880a160a7e0285821280a160412028581a580a16069a0285812180a16117e0285810680a1608f60285803980a1600da0285801a80a16002a028581a380a1604b6028581d180a160402028582f580a160d62028580fb80a16042a0285813a80a16066e0285819d80a16067e0285829180a160d7e0285832680a160d2a028583bf80a1609fa0285810380a1610de0502813ac0cb404eb0037013ac00d404eb0033013ac1c0404eb034b013ac0d1c04eb0333013ac14ac04eb0363013ac0d7c04eb0361013ac188404eb0019013ac1ba404eb0789013ac119c04eb059d029c4041e1216010780d08041e034a010780518041e0142010780648041e018e010780ef8041e02b60107848f8041e06960107845f8041e069a010781068041e08f60107801b8041e0062010781d18041e0ee20107805c8041e037a010780ba8041e02ee010783378041e07ce010782838041e07420107819f8041e06760107819b8041e12460107808f8041e020e027583a08090612160241806480906018e024180ef80906123e024181a580906117e024181a68090608f60241801a80906125e06b0808fc141c023f03a1008fc0d6c023f04d5008fc0ce4023f0925008fc0cd40661) (ReplayFast.packedGroup 3 0x75300bac081c08b10047805c8011e12160047800e8011e117e0047848f8011e0ee2004780538011e10220047819c8011e067a004781c08011e0a320047807f8011e002a004781a68011e008e017580a6805d6091e01758187805d60622050a80a6c247c029b053f00a6c22fc029b066f00a6c1e4c05c50047800e8011e002a0047848f8011e073e0047819380b0a003b00ff000ec0054003b091f000ec14fc003b090b000ec1dc4003b034d000ec0d2c003b08bf000ec0834003b047b000ec011c003b015b000ec08f4003b014d000ec1084003b0425000ec090c003b01d3000ec0af4003b008d000ec0824003b018f000ec05c4003b001d00bac079402eb071d00bac007c02eb033700bac1e0c02eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1738211805ce03fe017380ba805ce0f2601738218805ce02e601778395805de020a03e680bac242c02eb08bf00bac247c02eb077100bac029c02eb081100bac0ce402eb033d00bac1c0402eb01df00bac185c02eb007300bac032402eb00c700bac14fc02eb03a300bac0d3402eb034700bac24bc02eb034f00bac19bc02eb034500bac01a402eb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1738053805ce10220173819c805ce067a017381c0805ce0a3201738051805ce01fe0173829f805ce069a01738176805ce05de01738179805ce05f20173817b805ce0f2e) (ReplayFast.packedGroup 0 0x5ce008e0173805c805ce12160173800e805ce117e0173848f805ce0ee2))))))
def a8 : List (Nat × Nat) := [(14,0x80831415c0a104f0260122041), (15,0x197c1fa0ec07003501a00cd0488230100041), (28,0x5d007f038015c0ac054027813a0980488200082030), (35,0x1c20c806282c415c0a104f0260122041), (51,0x31b17442820ae05602a012207c026010406001c), (77,0x3941b00d0067832418a0bb05802b4142091), (131,0x4041fc0e106482c415c0a104f0260122041), (140,0xfe07e03901bc0cc06483141600ae05682a013c09c04c0244100041), (143,0xed41c40a083381800ac054027813809102700f8060020), (150,0x7101e20de06e03601920c505802a4122084), (166,0x1cfc1fc0fc06402c415c09e04e0260122041), (184,0x7101fa0f106483141780b00548244118084), (185,0x3941c20cc06282c415c0a104f0260122041), (288,0x3b503841980c905882b813c09c04c0244100041), (314,0x18d8ba21c40a0833015c0ac0540190070030), (322,0x2020fe070033018a0ae05602a013c09d04c0244082030), (323,0x3c41d60dc068033412208b), (340,0x7101e20cd06482c015a091), (341,0xd605d00e2050419c0cc04f0270130041), (366,0x12807883b81d80e105e02c015a0aa01c00c0052026), (367,0xed20fc04882000f406502080c0052026), (371,0x1abc1fc0fc048820009e04101800bc052026)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1784858005e018e001780648005e014e0017800e8005e0376001780de8005e0cde001782838005e07420017819f8005e06760017819b8005e03ea001782ea8005e034a001781068005e006a001780188005e0a7e001783588005e0482001781c08005e0eee001780238005e0a32001783918005e002e002b8394800ae03de002b847c800ae0cea002b829880d42002f08bf000bc247c002f0701000bc077c002f0617000bc00b4002f090b000bc029c002f0347000bc096c002f034d000bc005c005701c70015c00ac0167009d0059c1dac0167010d03e8400ae057a002b81f0800ae0382002b8325800ae016606f4800bc247c002f0347000bc1b64002f05d5000bc174c002f08bf000bc1c04002f01df000bc185c002f0071000bc00cc002f0031000bc00b4002f090b000bc0324002f025b000bc14fc002f03a3000bc0d34002f034b000bc0604002f068b000bc005c0057002b007fc203401ff04bd007fc23e401ff054f0117402e603da00b98414802e6087600b980e5813b2011b091f0046c0d1c011b034b0046c0e8c011b08bf0046c1c04011b01df0046c185c011b090b0046c031c011b00c90046c029c011b001d0046c06ec011b01bd0046c19bc011b05070046c0e84011b033f0046c0cec011b03370046c07d4011b05d50046c174c011b01a10046c0834011b00310046c0054011b039f0046c1dc4011b034d0046c0b8c011b02bd0046c011c011b02c10046c124c011b02ef0046c0eec011b00890046c1d1c011b016b0046c11e4011b01cb0046c0b2c011b04090046c02cc011b06f70046c0dbc011b01c103274011e123e004781a68011e057a004784858011e114e004782488011e03e6004780e88250a003b0015000ec247c003b053f000ec242c003b0771000ec0d34003b034b000ec0d24003b0347000ec22fc003b00ff000ec0074008f00470046c1f74011b00b90046c1084011b01bf0046c056c011b01690046c023403a702a900e9c04b403a707a500e9c0ce403a7033d00e9c0e0403a707a900e9c11ec03a7021500e9c01b403a7034100e9c0cdc03a7033b00e9c0cfc03a704df00e9c0e8403a7052300e9c029403a7005900e9c141c03a7089d00e9c1a54069d012d80ad804b6056e012d80bf804b600fe012d8449804b6030603da8046c242c011b091f0046c0054011b07dd0046c056c011b01690046c17ec011b008d0096c0d34025b02bd0096c14fc025b03b70096c0d2c025b03490096c22fc025b05eb0096c20dc025b02c70096c0b44025b02cf0096c10bc025b06bd0096c04b403a700e700e9c03ac03a700ef00e9c18cc03a7064b00e9c1e8403a703f300e9c19bc03a7048d00e9c0a3403a7028900e9c0a2c03a7050700e9c11ec03a703e700e9c00d403a705ef00e9c037403a7038f00e9c13040d6101bf8485806fe123e01bf83b8806fe017201bf8210806fe011a01bf81a6806fe057a01bf80e9806fe01fe01bf800e806fe008e01bf83ee806fe002a01bf81cf806fe0a7e01bf81a5806fe117e01bf8285806fe058601bf8168806fe05aa01bf8169806fe02b201bf83d1806fe085e01bf82e5806fe03a201bf8075806fe0cde01bf8246806fe090a01bf8283806fe074201bf819f806fe067601bf80df808f6066e023d81a0808f60f060038805cc03fc0173090b005cc007401730047005cc1f7401730015005cc247c017303a3005cc1dc401730701005cc0d340173034b005cc0d2401730347005cc22fc0173015d005cc02e4047b012f011ec05a4047b0173011ec17ac047b0823011ec0aa4047b066f011ec141c047b03a1011ec0cfc047b033b011ec0cdc047b0177011ec0d04047b0783011ec174c047b05d5011ec1744047b0617011ec047c047b0013011ec00c409450177815b805de02fe0177803f805de095e089280b9c0b1c02e702c900b9c0fac075101698232805a60e660169831c805a607ae016983ad816fa025f015d0097c0e7c025f053f0097c142c025f02c30097c0b3c025f05870097c1194025f07330097c18e4025f03d70097c0f64025f073b0097c246c025f012f00a74011e003a0047807f8011e123e0047829f8011e1216004783b88011e117e004780ef8011e018e004780648011e014e004780508011e10220047819c8011e067a004781c08011e008e01698210805a60f520169810a805a606820169819b805a606760169819f805a6074201698283805a60cde01698129805a60cfe016980c5805a60622001e8023c242c008f001d0023c22fc008f091f0023c1dc4008f00a70023c2044008f03390023c0cf4008f03810023c1464008f07010023c077c008f06170023c00c4008f00c90023c031c008f00ff0023c14fc008f03a30023c0d34008f034b0023c0d1c008f00b90023c011c02d3017300b4c05d402d3065300b4c1e4c02d3033f00b4c05a402ef018b00bbc0cec02ef082500bbc0cdc02ef01f300bbc0d0401f90175845f805d6123e01758380805d603be0175830b805d600e601758485805d6014e0175829f805d60746017581a6805d6068e017580ba805de069e01778337805de068a01778034805de02d2017782aa805de031601778412805de040e017780f980c5202eb090b00bac22fc02eb091f00bac1dc402eb00a700bac204402eb033900bac0cf402eb070100bac077c02eb061700bac00dc02eb003100bac032402eb00c700bac0e8c02eb050700bac249402eb03a100bac0cfc02eb033b00bac0cdc02eb034100bac248c02eb092901b1405ce02ea01738023805ce121601738064805ce003a017380b9824ca02eb00b900bac22fc02eb091f00bac1c0402eb01df00bac185c02eb007300bac00c402eb090b00bac029c02eb00c900bac031c02eb001d00bac03fc02eb053f00bac0e8c02eb034d00bac0d2c02eb034700bac0b4402eb02d300bac0ea402eb01f300bac03f402eb034100bac0cdc02eb033b00bac0cfc02eb03a100bac194c02eb050700bac0d3c02eb066f00bac0d1402eb006900bac0afc02eb03ff00bac081c0629) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17800e8005e068e0017812d8005e0746001781a68005e0696001780dd8005e037a001783378005e0a0e001781d08005e067e0017819d8005e066e001780fa8005e0ba6001782ea8005e0db2001780468005e002e002b807a800ae01e6002b8015802ce057a00b3805c802ce02d600b3823c802ce072a00b380e8802ce03e603188015c141c005703a10015c0cfc0057033b0015c0cdc005708bf0015c247c005707010015c077c005706170015c00dc005700310015c242c005700a70015c0324005700c70015c0e8c005707710015c0d2c005703470015c248c005700b70015c047c005701c704984005e011a0017848f8005e068e001781a58005e07460017845f8005e0e02001780ef8005e0c2e) (ReplayFast.packedGroup 2 0x8d800e802361216008d805380236002e008d801580236117e008d848f802360ee2008d8408802360672008d819e802360702008d828c80236002a008d81a6802360926008d840b802360e92008d807d80532005708c703474005e117e0017848f8005e0e02001780ef8005e0c2e001780188005e005a001784858005e014e001780648005e018e))))
def a9 : List (Nat × Nat) := [(11,0x10107083141620ae04f0260122041), (14,0x31415c0a104f0260122041), (21,0x4001c20d5068031414009e), (35,0xba011e070835418a0a004e8260122041), (70,0xe106403141620ae04f0260122041), (92,0x4601c20d906482ec14009d01c0080032016), (150,0x100078839019a0c905b82c0152091), (151,0x7102000fe07883901c20c806282c0122084), (180,0x7102000f1072034019e0c906282c0122084), (185,0x8003f81c20d5068033818a09e), (186,0x10007f038419a0c905882b813c09c04c0244100041), (187,0x10007883901c20c905b82c0152091)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f83a48017e0552005f83d28017e021a005f819c8017e0f26005f819e8017e0a3203808023c242c008f015d0023c005c008f001d0023c0054008f091f0023c0e8c008f034d0023c0d2c008f03470023c22fc008f020d0023c06ec008f01bd0023c11ec008f066f0023c00c4008f05070023c0e84008f033f0023c0cec008f03370023c017c008f010d0023c214c008f02bd0023c1e0c008f01f50023c011c00ef014d003bc01dc02d7076100b5c1d8c02d705eb00b5c071c02d7047900b5c0744030100778371801de00ee06d080a6c0e34029b0089024940436123e010d845f804360cde010d8283804360742010d819f804360676010d819b80436002e010d800e80436021a011983c180466123e011981a580466117e011981a68046608f60119801880466068e0119812d804660746011980fa80466016e0119836e80466038e011980e080f8a021b010d008cc005c0233001d008cc00540233091f008cc242c02330647008cc0aa402330761008cc17ac0233011900a6c0b1c029b02c901f540436123e010d845f804360cde010d8283804360742010d819f804360676010d819b804360696010d81a68043608f6010d801780436002e010d800e80436002a010d812880436071a010d83af80436038a010d82e9804360baa010d81e08174200bf091f002fc242c00bf01bb002fc22fc00bf01bd002fc19bc00bf0507002fc0e8400bf033f002fc0cec00bf0337002fc083400bf015d002fc005c00bf001d002fc005400bf0349002fc0adc00bf007f002fc017c021b02f30086c0bec021b07610086c09ac021b04950371401fe02fe007f803f804360ca2010d81ef80436051e03e2802fc0e7c00bf050b002fc0b0c00bf02c7002fc0b2400bf08a7002fc18ec07d50017800e8005e123e0017829f8005e0746001784858005e0ee2001783808005e0696001781a38005e117e001780ef8005e018e001780648005e014e0017830b8005e002e005f802f804361022010d819c80436067a010d81c0804360f52010d807f8043601f6010d819f804360676010d819b8043603ea010d801c8023201f7091f007dc22fc01f700a5007dc14c401f500ff848f803fe0a7e00ff81c0803fe0f5200ff845f803fe0e0200ff80ef803fe0c2e00ff8485803fe014e00ff8064803fe018e00ff81d1803fe069600ff81a3803fe041600ff83ae803fe014a00ff819f803fe067600ff819b803fe03ea00ff80168023200bf0017002fc22fc00bf091f002fc1c0400bf01df002fc185c00bf090b002fc029c00bf00c9002fc031c00bf001d002fc14fc00bf03a3002fc1dc400bf034b002fc0d1c00bf020d002fc017c01ff0425007fc082401ff00fb007fc0cfc01ff033b007fc0cdc01ff01f5007fc00e4011900fb8039803ee00da00fb8018803ee123e00fb81d1803ee121600fb83b8803ee0e0200fb81a5803ee068e00fb8100803ee117e00fb8291803ee014a00fb8326803ee0d2a00fb8034803ee09fa00fb81e1803ee106600fb827f803ee098600fb83578084200bf005f007dc242c01f7019b007dc083401f70017007dc22fc01f7091f007dc1c0401f701df007dc185c01f70035007dc029c01f700c9007dc031c01f7001d007dc005401f703a3007dc0d2c01f70347007dc082c01f7075d007dc029401f7033f007dc0cec01f70337007dc07d401f7008d007dc00b401f706b1007dc03cc01f70213010b400b6123e002d81a6800b6057a002d82ea800b60ba6002d845f800b60e02002d830b800b600da002d801d800b6006a002d8019800b6005a00fb81a3803ee04b600fb829f803ee074600fb81a5803ee020600fb82a8803ee0a0e00fb82e7803ee069e00fb81a1803ee065600fb8139803ee122200fb8474803ee0d4e00fb81b1803ee09b200fb826b803ee11ce00fb8126803ee0cd600fb82bd803ee0d9600fb837681532011b05d50046c174c011b08bf0046c247c011b07010046c077c011b06170046c00c4011b002f0046c242c011b00a70046c0d1c011b025b0046c0e8c011b034b0046c02dc011b05d10046c1b74011b01c70046c0f04011b01c10046c071407c1005f81068017e002e005f84858017e0192005f80638017e03be005f800e8017e123e005f829f8017e0ee2005f81a68017e0696005f802f80236084a008d8046803ee050a00fb80b7803ee0ade00fb8044803ee076200fb8077821da011b091f0046c0d1c011b025b0046c077c011b090b0046c031c011b00c90046c22fc011b07010046c185c011b00330046c2504011b033d0046c01cc011b006d0046c00c4011b00a70046c14fc011b03a30046c0d2c011b02e30046c0d3c011b03450046c01a4011b04ad0046c0cb4011b01f50046c07ac011b09270046c0cdc011b06950046c0f0c011b033f0046c1384011b04fd0046c13fc011b07f30046c1fc4011b05ff02b04017e123e005f81a38017e04b6005f80ef8017e1216005f80638017e0192005f845f8017e0e02005f830b8017e0066005f84a08017e067a005f81068017e005a005f80538017e0a7e005f81d18017e069a005f81a58017e0416005f83ae8017e014a005f81c58017e067e005f815e8017e0676005f819b8017e03ea005f82e98017e0baa005f80818017e0aa2005f82838017e0b9e005f81a78017e0686005f81958017e04e6005f84888017e11d2005f83538017e11ae005f81b181f4a002f090b000bc029c002f001d000bc247c002f053f000bc1dc4002f034d000bc22fc002f0017002fc204400bf0339002fc0cf400bf0381002fc146400bf008d002fc017c01f700b3007dc205c01f70749007dc1e4c02e900b38485802ce014e00b38015802ce117e00b3848f802ce0ee200b38408802ce067200b3819e802ce070200b3828c802ce019200b38063802ce002a00b3829f802ce0bd600b38176802ce05de00b383cb802ce084600b38232802ce0eae00b383b4802ce0cde00b383c9824aa00bf008d002fc007400bf090b002fc029c00bf0017002fc00ac00bf005f0059c1cf40e7d) (ReplayFast.packedGroup 3 0x410802fc0ccc00bf091f002fc177400bf0349002fc0adc00bf06fd002fc076400bf034b002fc22fc00bf034d002fc11ec00bf0037002fc00c400bf039f002fc0d1c00bf025b002fc0e8c00bf03b7002fc242c00bf007f002fc16c400bf0153002fc0b0c00bf02c7002fc0b4400bf0635002fc196c00bf01c7002fc02dc00bf07c1002fc0d8400bf07bf002fc169400bf01d7002fc037400bf01a7002fc1c9c00bf0287002fc18cc00bf063f002fc1b4c00bf03df002fc075400bf01c502c64011e002e0047800e8011e002a0047848f8011e0a7e004784858011e0ee2004781a68011e06920047845f8011e02ba004780238017e0056005f82da8017e0456005f84968017e0bd6005f80bb8017e102e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34d002fc083400bf047b002fc082c00bf0193002fc029400bf005f00a6c0cfc029b033b019b401de06920077815b801de073e007781db801de069a007781a5801de02ae007780ac801de02b6007780d1801de092600778161801de0ca200778164801de05aa00778177801de0bf200778360801de06da0077804b801de013e0077806f801de01c2) (ReplayFast.packedGroup 0 0x2fc242c00bf091f002fc01dc00bf034b002fc22fc00bf))))
def a10 : List (Nat × Nat) := [(11,0x3141620ae04f0260122041), (22,0x1abcc6c5d007e038015c0ac054027813a0980488200082030), (35,0x38418a0ae04f0260122041), (47,0x10107f838018a0b0054828013c09c04c0244108041), (59,0x1c408083c41a20c505802a4122084), (63,0x1e20d0064831416e0b00548280122084), (70,0x5d0058828013c09c04c0244100041), (89,0x8003f81c20cc06483141620ae0500278122041), (125,0x6b10a0838015009e04c0244100041), (127,0xd5e0ff07002c415c0a004f0260122041), (134,0x7f03f01a00c505702a013c09c04c0244100041), (140,0x63606802c015c0ac054028013c09c04c0244100041)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b004bc22fc012f047b004bc03ec012f0037004bc0aac012f033f004bc0cb4012f033b004bc249c012f0337004bc0774012f02bb004bc11dc012f0333004bc1f04012f0363004bc1de4012f01db0423401fe00be007f800d801fe008e007f800b801fe003a007f800a801fe123e007f829f801fe1216007f83b8801fe069a007f81a5801fe117e007f82da801fe00fe0097804b8027e0bd6009f81548027e0f4a009f819c8027e067a009f81c08027e0f52009f823d8027e01f6009f808c8027e067e009f819d80cda012f090b004bc0054012f001d004bc005c012f001b004bc01fc012f0097004fc017c013f0047004fc247c013f053f004fc1dc4013f08bf004fc0b44013f02d3004fc027c019707b50065c1234019703810065c0eac0197033d0065c0ce40f49009f81698027e05a2009f84858027e002a009f800e8027e002e009f800d8027e00fe009f804b8027e00be009f80238027e123e009f81a68027e0696009f845f8027e08f6009f80868027e01f6009f81d58027e067e009f808c8027e06760336804bc16d4012f072f004bc1e2c012f03d7004bc1b0c012f011d004bc1c9c012f03df004bc0f8c012f0185004bc060c0721007f800b801fe0036007f8485801fe0b6a007f802f801fe008e007f800e801fe002a007f848f801fe073e007f829f801fe069a007f8115801fe071a007f8161801fe05a2007f8169801fe0272007f8218801fe0f16007f82468043200bf001b002fc005c00bf001d002fc005400bf091f002fc0e7c00bf034d002fc0d2400bf090b002fc025400bf007f002fc16d400bf005f004bc08ac012f02c3004bc0af4012f008903314025606920095815b80256073e009581db80256069a009581a58025602ae009580ac8025602b600958249802560586009581648025605aa009581778025605e6009582fc802560d82009581b6802560ca20095804b80256013e0095806f8025601c20410802fc006c00bf0047002fc005c00bf001d002fc005400bf091f002fc0e7c00bf053f002fc0d2400bf090b002fc01fc00bf05b5002fc08ac00bf014d002fc0b0c00bf02c7002fc0b2400bf01e9002fc18ec00bf073b002fc0dcc00bf072f002fc123404f1001b80238006e002e001b800e8006e002a001b848f8006e073e001b81a38006e04b6001b829f8006e1216001b83b88006e069a001b81a58006e117e001b81068006e08f6001b801a8006e00be001b807d8006e067e001b819d8006e066e001b800d80256012a00cb80ac8032e02b600cb80cf8032e092600cb81618032e10be00cb81218032e03ee00cb83c18032e0d6200cb83ae8032e04ea002c804ac006c012b020d004ac247c012b034b004ac22fc012b034d004ac11ec012b0047004ac017c012b00fb004ac0cfc012b033b004ac0cdc012b0017004ac0074012b053f004ac0e8c012b090b004ac1dc4012b0347004ac0254019704250065c063c0197085f0065c1e0c019701f5001c40256123e009581a68025600360095815e80256041a009581a580256117e0095823d80256008e0095802f8025601f60095819f8025606760095819b80256006a0095800b80256003a0095800a80256073e00958485802560eba009580c9802560b620095803b802560442009581688025605aa00958079802560cc60095833e80256038a009583c1802560d620095844b800b200ef038d003bc02240585001b81068006e123e001b81a58006e117e001b81a68006e08f6001b80238006e00be001b807d8006e067e001b800b8006e002a001b81cf8006e076e001b81a48006e068e001b84858006e0036007780ab801de02b2007780ad801de033e00778249801de058600778155801de058e0077816a801de05da00778196801de06d200778493801de057600778431801de0daa0077841e801de013e0077804a801de019a0077806580f420037020d000dc247c0037034b000dc22fc0037034d000dc11ec00370047000dc017c003700fb000dc0cfc0037033b000dc0cdc00370333000dc00dc00370017000dc007400370015000dc14fc003703a3000dc242c00370771000dc0d1c00370119000dc07740037001b003bc109400ef018f003bc218c00ef027b003bc01dc02d7064700b5c191402d702a900b5c1d8402d701c700b5c0a3402d702ab00b5c17ac02d7088b00b5c1f0402d7035f00b5c1c1c02d702c900b5c065c02d7017900b5c0e9402d7036b00b5c1c9c02d701db0308401de069a0077815d801de073e0077829f801de0ee2007781a5801de071a0077803b805ae0116016b817c805ae08ee016b8249805ae01da016b8168821da0037001d000dc005c0037020d000dc247c0037034b000dc22fc0037034d000dc11ec00370047000dc017c003700fb000dc0cfc0037033b000dc0cdc00370119000dc077400370333000dc01c40037006d000dc00dc00370033000dc00540037039f000dc14fc003703a3000dc1c0400370347000dc242c0037075d000dc064c003705b1000dc01dc00370647000dc1914003702a9000dc071c003702ab000dc0cb4003707c1000dc14ac0037035f000dc1c1c00370331000dc0e9400370335000dc00a40037001b00b5c0ce402d7033d00b5c0d6c02d7035500b5c0e0402d7062700b5c146402d7072300b5c0b7c02d707c300b5c144402d7070b01a7401de071a0077804580b0a00bf0047002fc005c00bf001d002fc005400bf091f002fc0d3400bf0349002fc242c00bf0077002fc01fc00bf005f00b5c225402d702bd00b5c22e402d7076100b5c022402d7066302854017e1216005f848f8017e00ee005f81a48017e056e005f829f8017e0ee2005f81db8017e069a005f802f805ae084a016b815f805ae029a016b8360805ae05aa046880a6c0d24029b007f00a6c0adc029b039f00a6c14fc029b077100a6c0edc029b034d00a6c0d2c029b050b00a6c0b0c029b02c700a6c0b44029b02d300a6c196c029b04bf00a6c14f4029b00e900a6c1c9c029b073700a6c05ec029b00dd00a6c0c040c01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47f004bc19f4012f00e7004bc03bc012f064b004bc04f4012f07a5004bc1e84012f03e3004bc0ad4012f0339004bc071c012f00cf004bc0cf4012f0147004bc0b14012f048d004bc1e0c012f047b004bc03ec012f0337004bc0cfc0675007f802f801fe0036007f8023801fe002e007f800a801fe123e007f81cf801fe0a7e007f81d1801fe1216007f83b8801fe069a007f81a5801fe068e007f845f801fe00fe009780ab8025e02b2009780ad8025e0926009781618025e05a2009781698025e05ee009781d38025e0862009780ff8025e012e009f83da8027e0f1a009f81c08027e067a009f819c8027e066a009f83fd8027e006208ce804bc247c012f03a3004bc0d34012f034b004bc0d1c012f) (ReplayFast.packedGroup 2 0x12f091f004bc0e7c012f0015004bc0074012f0017004bc017c012f007f004bc006c012f090b004bc16d4012f0077004bc0d34012f02bd004bc011c012f053f004bc1dc4012f03b7004bc0d2c012f0349004bc0d1c012f08bf004bc17ac012f0837004bc0b44012f02d3004bc1244012f))))
def a11 : List (Nat × Nat) := [(13,0x40418a0ae04f0260122041), (47,0x31415c0a904f0260122041), (59,0x7203401900c505802a014009d04c0244108044), (63,0x31415c09e04e0260122041), (74,0xe203c41a20c505802a4122084), (75,0x68033018a0ae04f0260122041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5581958015600aa08da8044c0ae4011302c70044c0b24011302d10044c0b54011302cf0044c0b4c011304090044c0ad4011303e50044c038c011300a90044c036c011306330044c1dec0113012301b940076006a001d8019800760062001d8017800760de6001d80e7800760ee2001d8380800760696001d81a480076068e001d805d8007600be001d8283800760742001d819f800760676001d819b800760666001d80fa800760ba6001d841880076120a001d84a080076067a001d8492800760eee001d81b1800761016001d8353800760b1604ca800dc0834003708bf000dc247c00370701000dc077c00370617000dc01cc0037006d000dc00d40037090b000dc0324003700c7000dc04f4003700a7000dc0d2400370017000dc0ae4003701cf000dc005400370347000dc096c0037053f000dc0e8c00370771000dc0edc0037034d000dc0d2c00370201000dc1ac40037001b000ec07dc003b02f9000ec0074011300490044c0d3c0113005f0044c0224013f0425004fc0d14013f02bf004fc01a4013f02b5004fc0e24013f01cb004fc025c013f0275004fc07ac013f0337004fc0f0c013f0695004fc0cec013f033f004fc139c013f04cf004fc13f4013f086f02b04025e068e009780348025e041a009780398025e00da009780188025e005e0097829f8025e0ee2009781a68025e0ba60097803f8025e09860097834e8025e03e2009782308025e0a1a0097843b8025e040e06fe8044c22fc0113090b0044c247c011307710044c0e8c011300170044c077c011300c70044c0324011300a70044c1c04011306170044c0074011300490044c017c0113053f0044c0d3c011300150044c006c011301f70044c00d4011306b10044c066c0113020d0044c00dc011300330044c00c4011301cf0044c0d1c0113025b0044c0d2c011303490044c082c0113075d0044c0294011303430044c0cfc0113033b0044c0cdc011301f50044c174c011308310044c004c011309090044c1544011305cf0044c0cac01130089004bc0d54012f0047004bc2504012f0639004bc03e40255008981398022600e20089803680226006600898380802260696008981a3802260e160089802b802260b82008983768022611b600898031802260cd6021e802fc06ec00bf01bd033740126006a0049835880126005e0049837980126039e00498380801260696004981a3801260a0e004984928012607420049819880126067e0049819a8012606760049819c80126066e004981aa8012603ea004981b1801260ba600498418801260f4e004983bb80126048a06a6800ec242c003b091f000ec0054003b0017000ec006c003b02f9000ec07dc003b02ed000ec0694003b020d000ec22fc003b0701000ec077c003b0617000ec0174003b0035000ec00bc003b00c9000ec031c003b013d000ec029c003b0349000ec0ae4003b06f3000ec073c003b0347000ec096c003b053f000ec1dc4003b03b7000ec0d34003b034b000ec0804003b0081000ec02ec003b00a1000ec0264003b001d0024c03e40093005f0024c1094009302090024c0afc009302b50024c072c009300ad0024c02c4009303e70024c14dc009300770024c21dc009301f10024c0fe4009301ef0024c0b2c009302e50024c0ba4009303670024c0374009300e50024c1044009306330024c19940093007f0024c2214009302750024c0cdc0093033b0024c0cfc009304dd0024c148c009300a50024c1934009300490433401fe0696007f82e9801fe093e0830803bc0edc00ef034d003bc0d2c00ef0349003bc06b400ef00e9003bc1ca400ef02e1006e4017e1216005f848f8017e002a005f800b8017e0036005f800e8017e01f2005f804c8017e0176005f80408017e03ee005f80cd8017e117e005f83808017e03be005f830b8017e006e005f80188017e005e005f80538017e0192005f80638017e0de6005f80e78017e068e005f812d8017e0746005f81a58017e0692005f81058017e0eba005f80958017e014a005f819f8017e0676005f819b8017e04ea005f82e98017e1062005f80098017e008e005f83d38017e0396005f81228017e09d2005f82848179a008f03550023c131c008f03390023c0c7c008f03350023c0084008f04d10023c149c0955001d800b800760176001d8040800761216001d848f80076002a001d800d8007605f2001d80fb8007605da001d80d080076034a001d845f800760e02001d80ef800760c2e001d8018800760192001d8063800760692001d815c80076039e001d81a38007604b6001d829f800760746001d83b880076076e001d81a6800760696001d8249800760b12001d81688007605aa001d8167800760f7a001d82f18007601c6001d81f280076084a001d80e68007601b6001d8105800760ef6001d80528007603e6001d819f8007602ce001d819d80076066e0274800dc0694003700c9000dc031c0037013d000dc029c00370349000dc0ae4003706f3000dc0e7c0037053f000dc1dc4003703b7000dc0d340037034b000dc0d1c003702c3000dc20dc003705eb000dc01f400370875000dc0b1c003702c9000dc0b3c003702d3000dc23ec003703e5000dc0f5400370921000dc0ad4003706fb000dc02a4003700db000dc028400370099000dc037c003702bf000dc038c00370633000dc109400370411000dc1dec0037013b01b94005e002a0017848f8005e073e001781db8005e069a001781a58005e0692001781a38005e12160017800e8005e002e001b80238006e0036005f803f8017e057a005f802f801de02ae007780ac801de02b600778249801de058600778163801de05920077816a801de05a600778248801de05f6007783ee801de06e600778360801de124200778077801de019e077a802fc247c00bf034d002fc01fc00bf02bd002fc017c00ef001b003bc005c00ef001d003bc005400ef039f003bc242c00ef05b5003bc01dc011300970044c0224013f03df004fc192c013f011d004fc1224013f03db004fc04d4072d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9f0065c0154019701cb0065c02b4019700b10065c01fc019703e70065c07c4019705370065c1024019700dd0065c06a4019701a70065c1ca40197012503934027e067a009f826a8027e0672009f818f8027e066a009f80108027e09a2009f8293812aa00ab08bf002ac247c00ab0701002ac077c00ab0617002ac0e8c00ab0381002ac0154013f0507004fc1b3406b90055848f80156039e00558418801560ba60055845f801560e02005580ef801560c2e0055810580156014a00558485801560eba0055810680156018e005581a38015604b60055829f801560746005581a580156069e005581a1801561276005581398015612120055825d801561076005582a8801560d4e005582e7801561012) (ReplayFast.packedGroup 2 0x65c247c019705dd0065c0284019700810065c22fc0197090b0065c0e8c019703470065c096c019701df0065c031c019700c90065c029c019707010065c185c0197001d0065c0684019701a50065c00dc019700310065c00bc019703490065c0ae4019701cf0065c0edc0197034b0065c174c019708310065c004c0197))))
def a12 : List (Nat × Nat) := [(11,0x18a0ae04f0260122041), (13,0x80833018a0b10570278122041), (14,0x1c40a084041e20e1068033415c0ac054027813209101f00e0060020), (35,0x35804b823c0ce06602dc15c0ac02600f8076037018008003e01a), (36,0x3b507102820d0066030015c0ac054028013c09904880f8060020), (42,0x1abcba010107f838019c0c905882b813c09904a0244110041), (47,0xed61c408083c41c2020), (59,0xe203f41f60d406382e014c096), (63,0x5d00e2047013c09102e0080030014), (68,0x7f83c41d80e006a834019a0c505f02ec16e0b2052027813208c0440210076037), (75,0xd5e5d00e205042020fe07a03c41c009e04881fc0f203e01c0080030014), (79,0xd5c12e08f033816e0ae05600f8076037018008003e01a), (101,0x17402020ff072035019c0cd06482c415c0a104f0264122041)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110065c06840197020d0065c01b40197003b0065c00d4019700310065c00bc019701cf0065c0d2c019705d30065c20c40197007f0065c004c019708390065c07c4019701c50065c21dc019704090065c007c019702070065c06b4019700e90065c1a7c019703370065c0c8c019707290065c0dbc019703330065c092c0197023f0065c02ac0197027b0065c032c01df04730077c059c01df031f0077c037401df02610077c0d6c01df093f0077c081409cd0055800880156117e0055848580156123e005581d180156068e0055812d80156002e005580ef80156018e0055806480156014e00558380801560c2e0055800d80156003a005580d0801560336005581068015600da0055801b80156006200558017801560de6005580e780156002a0055829f801560696005581a4801560416005583ae80156014a0055819f8015606760055819b8015603ea005582e98015610620055800980156019e0055810980156019a0055804f8015600fa0055802a803be039600ef803f803be107200ef80f8803be038a00ef81f0803be081200ef80e3803be053600ef82a2803be0df200ef8319803be04c200ef8012803be0ace00ef847b803be03da00ef80858141a019b091f0066c0d2c019b05d30066c004c019b033f0066c22fc019b07010066c077c019b06170066c01b4019b00330066c00c4019b002f0066c242c019b00c90066c031c019b03470066c096c019b053f0066c0e8c019b07710066c0d24019b09410066c0cf4019b035b0066c0c7c019b00cd0077c009401df034f0077c0d0c01df010b0077c156c01df03b50077c00fc01df08c504724033e0bba00cf81a48033e057200cf80e78033e076e00cf81a68033e069600cf81a38033e05a600cf84288033e0b2600cf80e68033e01b600cf80718033e02ce00cf80f981dea002308bf0008c242c0023091f0008c0e8c002303470008c096c002300170008c077c002300c70008c0324002300a70008c1c04002306170008c006c0023001d0008c0684002301a50008c0834002300330008c04f4002303490008c0ae4002300150008c14fc002307710008c0edc0023034d0008c0284002300110067c1094019f02bf0067c0e24019f001f0067c0cdc019f03330067c0194019f050b0067c07dc019f00cf0077c0cb401df01e70077c226c01df02190077c0d7c01df03610077c0cc401df03630077c000401df03350077c1df401df033f01a94033e123e00cf81a68033e121600cf83b88033e117e00cf81d18033e068e00cf812d8033e002e00cf80ef8033e018e00cf80648033e014e00cf83808033e0c2e00cf800d8033e003a00cf829f8033e002200cf82128033e057e00cf81a48033e057200cf81db8033e002a00cf809e8033e071200cf80d28033e034200cf80508033e00ca00cf82858033e0d8200cf80e58033e05f200cf80198033e128200cf819e8033e041a00cf800f8033e066e00cf81998033e013200cf80cd8033e007600cf801a8033e006200cf80178033e039e00cf81a58033e0ba600cf84188033e00fe00cf80098033e107200cf80f88033e10ee00cf81038033e064600cf81258033e047e00cf80658033e02ce00cf818f8033e03e600cf80808033e06b600cf849f8033e012e00a48065c0d24019703470065c0084019708730065c162c0197053b026540196041a0065845f8019612160065848f801960746006581a38019604b600658380801960c2e0065800e801960ee20065829f80196084a006581db8019606920065815c80196069a0065815f8019607120065800f80196066e00658199801960412006580f280196006e0065801a801960066006580e780196069600658100801960392006580f08019601960065819680196112e0065844d801960432006582958019606be006581b0801960c42006581b1801960476006582f9801960b4a006583748019604da006581348019608aa0065834c8019600ca037c8065c1dc40197053f0065c1094019703b70065c0d24019702b90065c0d34019702bf0065c0e24019700810065c00bc019701cf0065c174c019708310065c0224019701cb0065c0acc019700ad0065c02c40197007f0065c0f9c019701f10065c14dc01970077043b4022606960089800980226076e008981a4802260572008981a680226057e008981c480226041a0089803680226006e0089801880226068e0089815a802260406008980db80226036600898204802260966008984a28022607ca008980f6802260dde008984168022603de008982e4802260a0e0089847b8027a002300a10008c005c002300810008c22fc0023090b0008c247c002303a30008c0d1c0023025b0008c077c002300c70008c0324002300a70008c1c04002306170008c006c0023001d0008c06840023019b0008c0834002300330008c00c40023002f0008c04f4002306f30008c073c002300150008c0edc0023034d0008c0d2c002303490008c082c002305dd0008c1d74002300a50008c0cfc0023033b0008c0cdc002300890008c032c002302130008c03d4002302350008c2504002305d30008c20c40023033d0008c0d6c002300130008c0c7c002300110067c0334019f03430067c24ec019f055b0067c1c4c019f01cb003f40336123e00cd81a38033604b600cd80ef80336121600cd806380336019200cd845f803360e0200cd830b80336006600cd84a080336067a00cd82e980336067600cd819b80336074600cd83b8803360a0e00cd84928033611c603628065c242c0197091f0065c0d1c019703490065c0d2c0197034d0065c0edc019700150065c005c019700a70065c0324019700c70065c04f4019701a10065c006c019708bf0065c0e8c0197025b0065c077c019707010065c185c0197001d0065c0204019700a10065c1774019700890065c082c019700a50065c0cfc0197033b0065c0cdc019700990065c066c019700370065c0e7c019702c10065c04ac019700cb0066c0cb4019b09390066c0cc4019b035b0066c0ce40669) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcb815c8032e069a00cb815f8032e071200cb81048032e002200cb80d08032e041a00cb80398032e00da00cb800a8032e069600cb81008032e0a1600cb817c8032e019600e980f3803a603ea00e9819b803a6067600e9800f803a6067e00e9809b803a60a4600e98326803a610ee00e9834a803a6040e077e8065c247c0197034d0065c242c019707710065c22fc019703a30065c0d1c0197025b0065c005c019701df0065c031c019700c90065c029c019707010065c185c0197001b0065c00740197053f0065c0154019704250065c0afc019703490065c0ae4019703b70065c00540197013d0065c0e240197050b0065c1b04019701cb0065c0be4019702ef0065c0bb4019700330065c25040197) (ReplayFast.packedGroup 2 0x74c01f401d304650074c1a7c01d306390074c1a2401d3014f0074c04240c6500cb84858032e123e00cb83b88032e117e00cb81d18032e068e00cb812d8032e002e00cb80ef8032e018e00cb80648032e014e00cb83808032e0c2e00cb800d8032e003a00cb829f8032e00aa00cb82128032e076e00cb809e8032e0692))))
def a13 : List (Nat × Nat) := [(8,0x8083141620ae0508278122041), (42,0x8083fc18a0b10570278122041), (50,0x2020fe07603a01a00cd06482b81580a8052028413c0990488230082030), (68,0x71028210107f03f41f00ec070034019a0c905702b014809904a023011003e018008003e01d), (101,0x80832018a0b10570278122041), (102,0xd605d007e038019c0c805882b813c09c048820008201d), (103,0x2e8071023c0ff078835419a0c505602a014009e04c824407c020), (116,0x7101dc0d006783341920c50500264122084)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8310065c173c019704c30065c1a740197032b0065c032c01c300df0070c0d6c01c307ad027f4037e123e00df829f8037e0a0e00df81a78037e068e00df80348037e069600df80098037e0ffe00df80398037e006200df812d8037e074600df84858037e0ee200df83808037e069a00df845f8037e0c2600df802d8037e0a0a00df82ec8037e040e00df82218037e0ff200df831b8037e107608188065c062c019700f30065c03d4019704650065c1ccc019706df0065c117c0197017903a04002e123e000b829f8002e069e000b80188002e068e000b812d8002e0746000b84858002e0ee2000b81a68002e0696000b81a48002e117e000b81058002e0bba000b83ae8002e0e5e000b83e28002e1182000b80528002e0686000b80f98002e06b6000b819f8002e04e6000b819d8002e066e000b81a08002e0ba6000b84188002e02ce000b80098002e0886000b841d8002e00160872802ac242c00ab08bf002ac247c00ab0771002ac029c00ab0011002ac204400ab0339002ac0cf400ab0381002ac14fc00ab0017002ac02ec00ab07a9002ac1c0400ab01df002ac185c00ab0073002ac032400ab00c7002ac04f400ab01cf002ac005400ab00550065c02cc019705070065c0e840197033f0065c0cec019703370065c0d04019705d30065c00f4106100b3848f802ce069200b3815c802ce073e00b3829f802ce076e00b381a6802ce117e00b381a7802ce0cde00b381a2802ce057e00b380598032e071202c08059c247c016703470059c01a40167034d0059c0afc016703a30059c242c016707970059c07fc016706c70059c081c0c1d003d819c800f6067a003d81c0800f6117e003d8380800f60c2e003d81d1800f60696003d81a3800f60742003d81ae800f611ba003d819f800f611b2003d801e80d4a00ab090b002ac22fc00ab091f002ac1dc400ab00a7002ac004400ab0811002ac0ce400ab033d002ac0e0400ab053f002ac005c00ab00bb002ac1ea400ab0099002ac020400ab001b002ac1c0400ab01df002ac185c00ab0031002ac032400ab00c7002ac0d2400ab02b9002ac1bcc00ab01cf002ac005400ab03a3002ac0d3400ab020b002ac177400ab075d002ac029400ab033f002ac0cec00ab0337002ac0d0400ab0831002ac033400ab0191002ac045400ab0797002ac0b5400ab02cf002ac1f1400ab03e5002ac07cc00ab01cd00b34006e0022001b84858006e0192001b80638006e027a001b845f8006e123e001b83808006e03be001b830b8006e014e001b81a48006e002e001b815c8006e0de6001b800a8006e0746001b83b88006e076e001b81a68006e0036005580248015600aa00b38065802ce016600df83378037e057e00df81c48037e0f0a05ea8065c005c019708bf0065c242c0197091f0065c0054019700a70065c0324019700c70065c04f4019700110065c006c019707710065c0e8c019701df0065c1c04019706170065c0124019700550065c01f4019708110065c0ce40197033d0065c0e040197020b0065c0224019700290065c02940197035d0065c0cfc019706cd0065c0cec0197033701a04022602c60820802ac0d2400ab02b9002ac0e7c00ab034d002ac0d2c00ab0347002ac0b0c00ab0493002ac0be400ab02f7002ac1e5c00ab02c7002ac0b2400ab02d1002ac0b5400ab002b002ac214400ab0589002ac248400ab0431002ac036c00ab00e3002ac19bc00ab03d3002ac064406e5001b84858006e117e001b848f8006e0ee2001b80538006e0022001b84088006e0672001b819e8006e0192001b80638006e027a001b83808006e03be001b830b8006e0692001b800b8006e0572001b83798006e002a001b81db8006e069a001b80408006e0176001b800d801560982005582838015600520055833780156057e005581c4801560f0a05ea8014c247c0053053f0014c141c0053034f0014c0cf4005303810014c1ea4005308bf0014c1c04005306170014c01c4005300350014c00bc005306f30014c073c0053034d0014c0d2c005303470014c242c0053020b0014c1d74005300a50014c0d0c0053033f0014c0d54005302730014c1c2c0053033b0014c09c400530029002ac0cdc00ab0731002ac119c00ab0333002ac20c400ab07a7002ac170400ab05f1002ac095400ab0513002ac15240995001b84858006e117e001b848f8006e0ee2001b80538006e0022001b84088006e0672001b819e8006e0702001b829f8006e002e001b805d8006e0f52001b804c8006e0142001b80408006e0a32001b83808006e03be001b830b8006e00e6001b80648006e018e001b81a48006e0572001b83798006e002a001b81cf8006e0746001b81a68006e0696001b81618006e0926001b81778006e03ee001b817c8006e05ee001b83cb8006e0592001b80f48006e05a2001b816a8006e059e001b82188006e0b12001b80ff8006e07ca001b806f8006e01c2001b80548006e0c66001b82088006e06da001b80c88006e0cde001b82838006e124a001b81d08006e06ba001b819f8006e0fd2001b819d8006e06a6001b819b8006e129603628008c22fc0023091f0008c1c04002301df0008c185c0023006d0008c242c002300c90008c031c0023013d0008c029c002300170008c0054002303470008c096c0023053f0008c0e8c002307710008c0d2c002302010008c08340023019b0008c06840023001b0008c007400230011002ac0154011304250044c0824011300cb0044c03a4011300890077c07d401df03370077c0cec01df033f0077c137c01df05230077c029401df064d0077c016401df0695044e40226005e008980e7802260692008982e980226106200898044803be038a00ef8041803be107200ef8319803be039608608044c073c011308310044c174c0113007d0044c1dc40113053f0044c1094011300310044c00bc0113034d0044c0d2c011300890077c0f8401df01cb0077c0acc01df01c70077c01fc01df06f90077c07c401df01cd0077c21dc01df06310077c06b40ddd) (ReplayFast.packedGroup 3 0x150067c14fc019f03a30067c082c019f075d0067c032c019f07a90067c0294019f033f0067c0cec019f03370067c0d04019f08310067c033c01c300cd0070c064401c30639008a4032e118e00cb839e8213a00ab001b002ac242c00ab08bf002ac247c00ab0771002ac029c00ab0011002ac204400ab0339002ac0cf400ab0381002ac1c0400ab01df002ac185c00ab0073002ac01b400ab0031002ac032400ab00c7002ac005c00ab01cf002ac14fc00ab0347002ac020400ab00bb002ac028400ab0099002ac1ea400ab00550065c03d4019700f30065c1304019705510065c141c0197034f0065c002c0197066f0065c0d140197018b0065c007c019700690065c0cdc019703410065c174c0197))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe1819b80386066600e181a08038606c600e182e980386106200e183bb803860d4e00e18405803860b1604ca8067c0154019f001b0067c242c019f08bf0067c247c019f07710067c029c019f00110067c2044019f03390067c0cf4019f03810067c1c04019f01df0067c185c019f00310067c0324019f00c70067c005c019f06f30067c073c019f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe18380803860c2e00e1801a80386005e00e1837980386039e00e181a38038604b600e181d180386121600e183b8803860a0e00e1849280386074200e1819f803860676) (ReplayFast.packedGroup 0 0xe1845f80386123e))))))
def a14 : List (Nat × Nat) := [(5,0x76b34385042000ff07203801a80d005702b015009e0488104044018), (8,0x40418a0b10570278122041), (13,0x33018a0b10570278122041), (20,0x3819a1c1fe0e006602b015009e04c8244082030), (30,0xe0465d0e2038019008002080c003e01d), (42,0x3141620ae0508278122041), (68,0x8003fc1c20d00648314140099), (89,0x3b585f82000fe068032018a0a404c8244108041), (101,0x8003fc1c20d00668314140099), (103,0x7f832018a0b10570278122041), (111,0x1c0cc6c57e0a084001fa0ae04f024410007f027810403e01d), (112,0x3b51abc2000d005702b015009e04c8244082030)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x343003bc156c00ef005b003bc07e400ef03ed003bc07f400ef067b003bc1c4c00ef031d02b94016e123e005b81a58016e117e005b81a68016e08f6005b80178016e1062005b80388016e0b06005b82e98016e0026005b82ad8016e0a7e005b82838016e069e005b82a88016e00da005b80188016e068e005b812d8016e0746005b81a48016e076a005b82de8016e0c32005b80358016e004a005b83898016e0a1a005b83988016e0b2a005b8420801fa00ab001b002ac005c00ab00bb002ac020400ab091f002ac0d2400ab02b9002ac002c00ab0015002ac14fc00ab090b002ac1dc400ab03b7002ac0d3400ab0347002ac109400ab02bf002ac015400b706fd002dc213400b7017f002dc244c00b70915002dc05c400b70893002dc194400b700d1002dc18b400b701ab002dc0a4401e10055848580156123e005583b880156002e0055805d801560a7e0055821280156031e005581a680156057e0055800d801560102005581a48015605720055800580156002a005581db8015600aa005b802d801de10c600778054801de00ca007783b0801de0d82007780588026a00cb03490032c0ae400cb08370032c17ac00cb02cf01f24016e00aa005b848f8016e069a005b84858016e0ee2005b800b8016e0176005b829f8016e084a005b815f8016e0412005b800d8016e0102005b81a58016e117e005b81068016e08f6005b801a8016e005e005b81a48016e0572005b83798016e039e005b80058016e002a005b81d18016e076e005b81a38016e0402005b809e8016e0712005b82f58016e0f62005b80fb8016e05e6005b817c8016e0b62005b83b08016e0396005b80568016e0162005b80ff8016e0c72005b81f38016e06f2005b829b8016e038a005b803b8016e10ee005b80f88016e00fe005b844b8016e066e005b819d8016e067e005b82918016e014a005b83f28193200ab090b002ac247c00ab0771002ac005c00ab00bb002ac14fc00ab0425002ac082400ab001b002ac083400ab06f3002ac002c00ab0015002ac22fc00ab02a9002ac04f400ab0055002dc016400b70337002dc1e0c00b70065002d40166123e005981a580166117e005981a68016608f60059803680166068e005984858016604020059819d80166067e0059826f801660a4600598052801660c9a0059802c802ce0d2a06588032c242c00cb091f0032c1dc400cb00bb0032c14fc00cb04250032c063c00cb034b0032c22fc00cb034d0032c083400cb047b0032c00d400cb00330032c0d1c00cb025b0032c086400cb08970032c07e400cb01c500324016e117e005b84858016e123e005b800a8016e0016005b800b8016e0de6005b805d8016e0036005b83b88016e0a7e005b82128016e00aa005b81548016e027a005b80c78016e0102005b81a58016e069a005b81068016e08f6005b80368016e006e005b80188016e005e005b80e78016e068e005b812d8016e0746005b83808016e0692005b82e98016e1062005b80098016e013e005b80538016e0a0e005b81a78016e068a005b804b8016e12a2005b80fc8016e0c02005b80328016e03fe005b80e28016e0d5a005b841c8016e00b600b3812381fb2012f0259004bc080c012d00a781c08029e0d9a035c802ac03d400ab0771002ac119400ab0639002ac1ccc00ab0379002ac180400ab0131002ac045c029d001b800b8006e0176001b80408006e041a001b848f8006e0692001b815c8006e0016001b800a8006e073e001b829f8006e1216001b83b88006e069a001b81a38006e0022001b80cb8006e032a001b80c98006e084a001b815f8006e00360055802a8029e075e0588802ac07fc00ab0017002ac02ec00ab0081002ac247c00ab0349002ac0ae400ab000b002ac0edc00ab034d002ac0d2c00ab090b002ac0154014f08630053c1b94014f052f0053c11f4014f037f0053c0a2c014f03010053c039401b90055848f80156069a0055815f8015606960055845f8015608f60055801a80156005e005581a480156002e0055815c801560de6005580e78015600160055800a801561216005583b880156076e0055809e80156071200558285801560ec2005583608015608ca0055831c801560396005581bc80156038a005580418015602620055809b801560c660055832a80156040e005580d6801560e52005580888015602a2005580f980156078e0055805280156067e0055819d80156066e0055844b801560ba60055841c820c20037084d000dc15fc003702cf01604004606920011815c80046073e001182d88004602a60011816180046058e001181688004605aa001181678004607ca00118054800460c660011804180046050e001181f9800460e4e0011831c8004605360011842d80046033a04088005c005c001701cf0005c00540017091f0005c14fc0017090b0005c1dc4001707010005c0d34001703470005c22fc001701df0005c031c001700c90005c029c001706170005c04f40017006d0005c01cc001700110005c2044001703390005c0cf40017001b0005c0154001700e10005c0d3c001708a10005c002c016700b30067c19bc019f03450067c205c019f00cf0077c037c01df03410077c07ac01df03370077c1a5401df033b0077c227401df0059026f4037e123e00df81a38037e00d200df819e8037e00e600df80368037e006200df81d18037e069600df845f8037e0ba600df84188037e098600df834e8037e11ee00df82a88037e0b9e00df81958037e01d200df819f8037e06b600df819d8037e066e00de8074c1eb409fd00cf807a8033e0e6600e88005c005c001701df0005c242c001700c70005c0324001700a70005c0044001708bf0005c247c001707710005c2044001703390005c0cf4001700e10005c01540017001b0005c1c04001706170005c073c001703a30005c082c001700cb0005c033c001700a50005c01f4001700f50005c03cc0017033f0005c002c01df033b0077c098c01df02650077c099c01df05510077c0cdc01df061f0077c0d040d99) (ReplayFast.packedGroup 4 0x33b004dc0cdc01370333004dc0cbc01370077004dc20dc013705eb004dc0194013702c7004dc0b24013702d3004dc0734013700a9004dc035c013700db004dc18cc01370913004dc026c016701dd0059c0aec016708630059c1904016701fd0059c0fcc016701c70059c17a4016702070059c02b40167032d0059c1de4016707c10059c14ac016707070059c0cc4016703a50059c114c016703350059c009c0167026f0059c0ce4016704410059c0cf4016703550059c2384016703810059c129c016705190059c0964016707230059c115c016702df03e1402b6069600ad82e9802b60df20830804dc177401370035004dc00c4013703b7004dc0d340137034b004dc04f4013702b5004dc038c01370405004dc07cc01370373004dc059c01370639004dc225c013701c501bc401de123e007781a5801de117e007781a6801de08f600778105801de014a0077819f801de06760077819b801de121600778005801de0b62007783ae801de006e0077800a801de0746007781a4801de068e007780f2801de0552007780fd801de01e600778109801de0f060077803b8026e065a009b849c8026e0662009b81ad8026e06720334803bc247c00ef034b003bc22fc00ef034d003bc11ec00ef0071003bc01b400ef0037003bc00c400ef002f003bc005c00ef01cf003bc002c00ef053f003bc0e8c00ef0349003bc0d1c00ef090b003bc174c00ef0831003bc004c00ef009f003bc029c00ef0507003bc0d3c00ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20d000dc11ec00370071000dc01b400370037000dc00cc00370031000dc00bc00370349000dc005c003702b9000dc1bcc003701cf000dc002c00370015000dc14fc003703a3000dc242c00370771000dc1c0400370347000dc0204003700bb000dc006c00ab0055004dc082c013705dd004dc1d7401370193004dc0294013705b1004dc0cfc0137) (ReplayFast.packedGroup 0 0x37091f000dc0d2c003708bf000dc0d340037))))
def a15 : List (Nat × Nat) := [(5,0x18a0b10570278122041), (8,0xe204041e20ee068032018a0b004c8244110084), (13,0x80834018a0ae0508278122041), (44,0x197c1c00ce04882000f8041), (45,0x70335797401c009e04882000fa0680260104060018), (50,0xe203901980c504c8258110084), (59,0xff07703801a00cd064831415c09e0488220100041), (75,0x6af2e8071028210107f03c41c009e04881fc0f207501f00e0040018), (83,0x7023579740388141070032413c099048822007c020), (86,0xba01c408f027812203e010006002c00e), (111,0x1a1cba014108003f41c00ce057027812208003f81e4082018), (116,0x35887102f00e003c81d80b4056)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b002ac0e8c00ab03b7002ac0d2400ab01fb002ac1e0c00ab001b002ac0fb400ab01f9002ac05e400ab0219002ac1c9c00ab05d3002ac20c400ab01af002ac004c00ab0055002dc027c00b70465002dc18e400b70625002dc048400b7014f002dc030c00b7010903194015600fa005580e780156123e005581a580156117e005581a68015608f6005581d180156014e005582838015600b60342800dc0ae40037019d000dc060c003703e9000dc102c00370727000dc02bc00370537000dc069c01b90017815c8005e0e52001783778005e015603e4800ac01f4002b01cf000ac0d1c002b01cb000ac02c4002b03e9000ac07e4002b019d000ac0864002b05d3000ac20c4002b007f000ac20e4002b01f1000ac07140829000b84858002e123e000b83b88002e076e000b81a68002e0696000b81a48002e068e000b845f8002e073e000b800a8002e002e000b80058006e0de6001b815c8006e00360055802a8019602ae006580ae8019602b2006580ad8019609260065816180196058e006581648019605aa006581678019605a60065817d801960fba006581b9801960d82006584908019601c6006582a58019601b603d2802ac006c00ab091f002ac0d2400ab0017002ac0ae400ab000b002ac005400ab039f002ac14fc00ab090b002ac1dc400ab03b7002ac0d3400ab034b002ac22fc00ab05b5002ac015400cb022b0032c0b0c00cb01e90032c0b4c00cb0065004dc04bc0137009b0059c215c016700810059c01d40167007b0059c020c016706490059c19dc016707a50059c164c016703390059c0afc0167033d0059c12340167066f0059c0e04016700e10059c11ec016705070059c0d74016707830059c168c016706850059c1964066d009b84858026e123e009b800a8026e0016009b800d8026e0b6a009b802a8026e0692009b800b8026e0572009b81158026e00ca009b80978026e059e009b816a8026e05a2009b81648026e073e009b81618026e0de6009b80e78026e0a7e009b81d18026e0ee2009b81db8026e069a009b81a58026e068e009b845f8026e07ca009b80e68026e0152009b80698026e0c66009b833b8026e0106009b81438026e06f2009b83938026e038e009b814d8026e0532009b814b8026e0812009b80c58026e091a009b83378026e08da009b823d8026e0a0e009b80788026e0062009b81d08026e055a009b80568026e067e009b82418026e0682009b819d80cda00cb02d30032c0e7c00cb05b50032c0b0c00cb03b70032c0d3400cb034b0032c0d2400cb05dd0032c1e2c00cb02330032c1cbc00cb018d0032c038c00cb073b02c94015600160055800d801561216005582da80156002e0055800a80156123e005581a6801560692005581a38015600fa005580b48015600aa006582f58019600ca009b81638026e0592009b81688026e05a6009b80548026e01a6009b847d8026e06e6009b83198026e00ee009b804d802ce057600b38431802ce030a00b381d5802ce0c8200b38236802ce0bd203f2804dc242c0137091f004dc0d240137034d004dc006c0137000b004dc16d401370347004dc005401370017004dc01f401370055004dc0194013700d3004dc05a4013705eb004dc0b24013708fb004dc0b1c01370373004dc01dc013700d7004dc244c013706f3004dc1984013702d3004dc20dc013702b9004dc14fc01370771004dc0edc0137034b004dc22fc0137013d004dc1e94013702b5004dc0ce4013702bf004dc0cf40137048d004dc19bc0137047b004dc141c09810077839781f1200ab0017002ac01f400ab001b002ac002c00ab0015002ac247c00ab0349002ac242c00ab0055003bc0f7c00ef0139003bc020c00ef03db003bc18cc00ef011b02b34015600aa00778485801de123e007781a4801de003600778005801de0b6a00778096801de0ee20077845f801de0552007783d2801de06720077819e801de07020077800a801de02d20077800b801de00fa007780e7801de0a7e007781a6801de06960077805d801de0f520077823d801de098200778283801de069e007781a2801de0cde00778298801de01be0077802c801de066e0340802ac242c00ab091f002ac0d2400ab001b002ac002c00ab05b5002ac04b400ab0771002ac22fc00ab02a9002ac1e9400ab0339002ac0cf400ab0381002ac03cc00ab0017002ac01f400ab053f002ac1cbc00ab092d002ac1ea400ed001b848f8006e0692001b800b8006e0572001b83798006e002a001b81cf8006e0a7e001b84858006e0ee2001b81db8006e069a001b81a58006e068e001b845f8006e0036005580ab8015602ba005580ac8015602b6005580cc801560346005580cf801560586005582498015605da0055817c8015605f600558163801560592005581688015605aa00558167801560f7a005582c4801561242005581b980156084a00558071801560a960055806d810120037091f000dc0d2c003708bf000dc0d340037020d000dc11ec00370349000dc005c003702b9000dc002c00370015000dc0e7c0037053f000dc0e8c0037090b000dc1dc4003703b7000dc0d1c0037001b002ac22f400ab0055004dc026c016702c30059c124c016702ed0059c0bcc016702f90059c0bdc016705b10059c0b44016702cf0059c20fc016707bd0059c064c016704250059c19bc016708a70059c0124016701f30059c1e0c0167089f019b4026e117a009b815c8026e0cbe009b831c8026e0ec2009b81608026e058e009b81648026e05a2009b816a8026e059e009b81698026e10a2009b845a8026e06e6009b84308026e0cba009b80698026e01b6009b83198026e0cee009b814d8026e0b26009b82048026e057e009b80718026e032a009b82028109200ab053f002ac1dc400ab034d002ac0d2400ab007d002ac0f7c00ab03e3002ac18e400ab028f002ac1d8400ab0633002ac159c00ab06e1002ac22a400ab0861002ac058c00ab011b002ac019400ab02b3002ac04e400ab0137002ac211400ab0877002ac06b40849) (ReplayFast.packedGroup 4 0x37090b000dc06ec0037091f000dc0d2c003708bf000dc0d340037020d000dc11ec0037020b000dc02940037033f000dc0cec00370337000dc073c00370035000dc00bc0037000b000dc0d240037007d000dc006c00ab00c7002ac032400ab01a5002ac068400ab0735002ac071400ab00a1002ac021c00ab0083002ac225c00ab0633002ac174c00ab0831002ac218400ab01cb041c4006e00fa001b84858006e0326001b80dd8006e123e001b82ee8006e0de6001b80058006e0ee2001b81db8006e0692001b845f8006e00b6001b80fd8006e00aa001b80438006e0e06001b81bc8006e00360065838c8019607da0065820b8019602f20065809081c9a00ab090b002ac247c00ab02a9002ac06ec00ab034b002ac22fc00ab034d002ac083400ab047b002ac082c00ab00a5002ac0cfc00ab033b002ac0cdc00ab0349002ac064c00ab005b002ac07ec00ab0783002ac01f400ab01cf002ac00bc00ab03a3002ac0d1c00ab00550032c0f7c00cb01f50032c071400cb00830032c174c00cb08310032c20e400cb06330032c072c10c1005b80be8016e030e03ec802ac242c00ab091f002ac0aa400ab007d002ac06ec00ab034b002ac22fc00ab034d002ac083400ab047b002ac082c00ab00a5002ac0cfc00ab033b002ac0cdc00ab0193002ac1d7400ab05dd002ac079400ab01cf002ac00dc00ab0033002ac00c400ab000b002ac0d1c00ab))
def a16 : List (Nat × Nat) := [(5,0xc50570278122041), (10,0x6360e204a0238101078834019a0c906202b81580a8050827813209504880e0060020), (11,0x3681a80c905b8264128088), (13,0x2020ff06803341920ae04f0264122041), (45,0x3c41dc0e506803341920b0), (59,0x8003fc1e20e406f02f81760b7)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53f000ac1094002b018f000ac0d34002b02bf000ac0824002b02a9000ac01f4002b0349000ac0ae4002b034b000ac22fc002b020d000ac11ec002b0033000ac00bc002b000b000ac0d1c002b025b000ac0edc002b0849000ac016c002b046f000ac1c9c002b0389000ac06ac002b001b000ac0acc002b00b1000ac100c002b040d000ac0594002b0729000ac0414002b0059000ac0cdc002b0783000a4006e076e001b81a68006e057e001b81a48006e0572001b81c48006e056a001b800b8006e036e001b80928104a0003091f0000c1bcc000301cf0000c0d2c000308bf0000c0d340003020d0000c11ec000300710000c00ec000300330000c002c000303470000c096c0003053f0000c0e8c0003090b0000c1dc4000307010000c0edc0003020b0000c17740003075d0000c06ec000301930000c02940003033f0000c0cec000303370000c0ccc0003001b0000c0004019b01df0066c031c019b00c90066c0684019b09410066c0cf4019b00cd006dc037c01b70857006dc036c01c700870071c0a7401c704150071c105c01c7041d0071c07c401c704b30071c0b9401c702ad0071c075401c7046b0071c03c401c702070071c251c01c709250071c0cc401c703630071c0cd401c703530071c219401c704cb0071c0d7c01c700190071c174c01c708310071c004c064500db806f8036e069200db81098036e0c6600db814f8036e01b60860806fc020c01bf0123020b4036e053e00db815c8036e010200db80508036e082a00db820b8036e059a00db80918036e07ca00db8054818ca019b033f0066c0cec019b03370066c247c019b06f30066c073c019b02350066c033410610001800d800061216000180dd80006123e000181a580006117e000181a680006041a0001823d8000604160001805280006067e0001819d80006066e000180c9800060eba000181a4800060572000180e78000600660001801880006068e0001812d800060a7e000181d1800060136000180008036e117a00db832f8036e0f0600db80e38036e128200db80fa8036e015a00db819e8036e0ba600db84188036e00aa00db80698036e06b600db831c8036e00f207028069c004c01a700310069c13ec01a705c304794000612160001848f8000606920001815c8000603260001804d800060036000180dd8000606960001845f80006069a000181068000608f60001810580006014a0001819f8000606760001819b800060eba000180e78000600da0001801980006005e0001800580006068e0001812d800060a7e000181d1800060ee20001804080006000200d381778034e0bf200d380c38034e0f0600d381f68034e128200d380fc8034e05ea00d3819e8034e043200d382e98034e106200d3802a8034e019e00d380438034e053a041c8067c1bcc019f00cf0069c0de401a704150069c105c01a706390069c0b9401a7029b01b74033e069200cf815c8033e038a00cf80418033e107200cf83198033e04b200cf80e58033e015200cf82238033e03da03e4802ac0e0400ab0519002ac1c8c00ab0071002ac00bc00ab034f002ac0d4400ab0507002ac160c11ed0001804080006003600018485800060326000180dd80006123e000181a4800060572000181068000600160001845f800060002005580618015600aa00cf80438033e054200cf814e810720187019d0061c060c1125005581a4801560572005580c9801560136005580dd801560eba005582ee801560de6005583b880156076e005581a68015607da005580bd801560e4e005580d7801560186005580418015600aa00cf83198033e08ca00cf80908033e0e2a00cf80548033e0e3600cf80dc8167a018704150061c105c018704b30061c0b94018701270061c0dd40187046b0061c18cc018702cd0061c03c4018700a902a54019606920065815c80196039e0065801880196005e006580568019600fe006580e680196039603e4802ac020400ab05dd002ac0d2400ab0091002ac020c00ab0633002ac02a400ab00bd002ac1c6c00ab03d1002ac06a406d10001848580006123e000181a48000605720001804d8000606960001845f80006069a0001823d8000604160001805280006067e0001819d80006066e00018199800060de6000180e78000600660001800580006068e0001812d800060746000183b8800060f06000180328000600aa0001804380006053a000181f68000606f20001820e8000603fa0001838c8000603aa0001827280006066a000181a98000601660001844d8000606be0001800080862016701c70059c00cc016700310059c0d24016703470059c13bc016700ad0059c0d8c016700210059c129409ad009b82ee8026e076e009b81a68026e0692009b80c68026e0dca009b833b8026e06fe009b81f68026e034e009b817f8037200cb091f0032c0d2c00cb08bf0032c0d3400cb047b0032c082c00cb00a50032c0cfc00cb033b0032c0cdc00cb05dd0032c1bcc00cb01cf0032c00cc00cb03470032c096c00cb03a30032c242c00cb07710032c0d2400cb07830032c250400cb033d0032c015400cb03ed0032c060c00cb07270032c069c00cb0065004dc0d6c01370639004dc0de401370083004dc04cc01370633004dc044c029d0065811c801960f060065848f801960de6006580e78019606960065845f80196069a0065823d80196006e0065801880196068e0065812d80196074600658485801960ee2006581a48019604020065849c801960ba6006584188019600260065818f8019610d20065805f801960c66006580418019606f2006580e3801960a8a0065840f8019609f6006582e1801960f3e0065812f8019611da00658479801960fbe03be802ac0d1c00ab0033002ac250400ab033f002ac0cec00ab0337002ac177400ab0031002ac14fc00ab034b002ac0d2400ab01f9002ac246c00ab03cf002ac086400ab01a7002ac0bfc00ab05d3002ac20c400ab0869002ac004c00ab0167002ac02b400ab031f002ac07cc00ab01c7002ac1ebc06b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1580008005600160015848f800560a7e00158485800560ee2001581a480056084a001580c780056002a001b80438006e053a001b820a8006e0c06001b80b28005a002b091f000ac0d34002b090b000ac1dc4002b0001000ac14fc002b0425000ac002c002b007d000ac0334002b0849000ac016c002b0727000ac06ac002b0915000ac063c002b02bf000ac0aa4002b0349000ac0ae4002b03b7000ac00540037046f000dc0f7c00370389000dc006c01b70083006dc0acc01b70633006dc100c01b70165045540336031e00cd815f80336032e00cd81f480336081600cd837780336060600cd80b280336035a00cd8209803360caa00cd818681c9a002b090b000ac247c002b0771000ac0004002b) (ReplayFast.packedGroup 2 0xdb819d8036e09c200db819f8036e0a4600db83268036e009a07f48066c174c019b083904184006e1236001b81e78006e05fe03d0800ac247c002b0349000ac0ae4002b090b000ac01f4002b0015000dc02ec00370475000dc0f7c00370703000dc02a40037008303194005600fa))))
def a17 : List (Nat × Nat) := [(0,0x10107f834019a0ae04f0264122041), (10,0x2020d006683241600ae04f0264122041), (13,0xf807483901900a804b0238110087), (42,0x6af0a083f01f00e004001e007c03b01b808003e01d), (50,0x2e807102820d804f026412208802e00f804000e), (77,0x3880ff07883b81a00cd05c02c015a091), (89,0x6362e807102820cf05702a013c091047812407c0380180090040018), (97,0x2020f1076839019a0b805b82c0152088), (102,0x5d00e2047013c091010006002800c), (103,0x7102f011c07603a81c00d006683101800b004f026412208804202000f206801c008003e01d), (105,0x35785041c00b704001e409e03e01d80e006e02000f807402e00e), (109,0xcbe1c40bc038019008003e01c00d0038), (111,0x3b01a00cf066831012208b)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb000fc008c003f0083000fc021c003f029d000fc1054003f0417000fc07c4003f016d000fc0594003f01b5000fc12cc003f0945000fc007c011707910045c1ca4011703e50045c0cdc011700990045c0b5c011702d90045c1ebc01150083848f8020e0692008381a68020e00160083800a8020e1216008380d28020e0342008383b88020e00020083829f8020e117e008381d18020e068e0083812d8020e0192008380ef8020e0696008381068020e08f6008380638020e003a008382128020e00460083815f8020e0412008380cd8020e0de6008381db8020e01060093820a8024e082e009380f88024e02da009380b28024e036a009382598024e128a0093800f8024e0e520093819b8024e01160093806f8024e0c66009382358024e01e2009380688024e0c720093808880f420117091f0045c0d1c0117025b0045c242c011700c70045c0324011701df0045c0d2c011708bf0045c0d340117047b0045c00cc011709410045c0cf4011703490045c0ae4011706f30045c073c011700730045c01b4011700370045c00c40117002f0045c14fc011703a30045c1dc4011702350045c20c40117007f0045c0964011701cb0045c0914011706a10045c0f940117011f0045c07b41059008384858020e0192008380638020e123e0083829f8020e0692008380508020e0126008380418022e01e6008b83198022e066e008b82948022e10c2008b802c8022e053e008b80808022e05ae03fc8011c0afc004703e90011c1cd4004706ef0011c0284004700870011c020c004701650011c06b4004706330011c100c004702b3043040056123e001581a68005612160015800a8008e0176002380118022e011600b3833b802ce00ea03de8011c22fc0047090b0011c247c004700150011c017c004705070011c0e840047033f0011c0cec004703370011c0d24004703470011c02ec004708bd0011c0d2c0047034d0011c08340047047b0011c096c004703a30011c1e0c00390015800a8008e00020023848f8008e0de6002380e78008e06960023845f8008e069a002381068008e08f6002380198008e0016002381a38008e04b60023829f8008e0746002384858008e0ee2002382128008e031e00238011802ce04ee00b38043802ce053a00b3803c802ce0cee00b381bc802ce082a00b3820b802ce083a00b3838c802ce02da00b380ea802ce054200b380a0802ce003e00b38300802ce066e00b380fc802ce0f0600b3810c802ce016600cf82e98033e106200cf8277823920047000b0011c247c004703490011c0d1c0047090b0011c008c019f08bd0067c197c019f00cf006ac215c01ab008f006ac0a6c082d0023848f8008e06920023815c8008e0de6002380058008e0a7e002384858008e0ee2002381a68008e117e002380408008e019e002382fc8008e004600d584498035607da00d58082803d20047091f0011c0d24004702b90011c02040047090b0011c033c004705f90011c1bf40047034d0011c0afc004702090011c1bcc004701cf0011c0d2c004708bf0011c11ec0047006d0011c00c40047000b0011c0d1c0047025b0011c14fc004703a30011c1dc4004703b70011c0804004701f90011c05ec004700db0011c1c9c004703370011c06ac004701050011c0de4004704150011c105c004701c70011c18e40047016d0011c0594004704b30011c0a6c004705fb0011c2514004707290011c11ac004706330011c03c40047028d0011c03540047042d0011c07b4004700230089c201c0227075f0089c0ce4022705d30089c20c4022700ad0089c0cf4022700e30089c009407f5002381998008e123e0023837e8008e03b2002381a58008e117e002381a68008e08f6002380368008e006e002381d18008e0692002381a38008e1216002381008008e021a002381968008e06c2002383df8008e0662002382d28008e066a002380118044e0672011381fd8044e067a011383268044e04fa035a8086c01b4021b00370086c00c4021b053f0086c0d2c021b03490086c0d1c021b05d30086c20c4021b00ad0086c004c021b009f0086c038c021b002501fd4041601020105815c80416012201058041804160c66010580548041609020105805e80416055e010581588041607a2010581f2804160a7a0105816c80416059a03fc8067c0824019f091f0067c1bcc019f000b0067c242c019f07710067c22fc019f00cf0082c0fb4020b00f50082c03e4020b008b0082c0cdc01e500f980ff803e6123e00f981a5803e6117e00f981a6803e608f600f981d1803e6068e00f98485803e6040200f9819d803e600b200f9819f803e60e6600f98291803e6014a00f98326803e603ee07e48079c247c01e7034b0079c22fc01e7034d0079c11ec01e700330079c0d1c01e7025b0079c0e8c01e707830079c03cc01f3033d04a0403d606f200f5820a803d6082e00f5831c803d602ca00f58186803d60536036e8079c0e0401e703490079c0ae401e701cf0079c01b401e700350079c00c401e7002f0079c14fc01e7034b0079c0d1c01e701c50079c020c01e708970079c033401e706330079c174c01e708310079c096401e701cb0079c091c01e700a90079c038c01e703e50079c07b401e7045b0079c20b401e700250079c141c01e7060b01ae4033e123e00cf81a48033e057200cf81a58033e117e00cf81a68033e08f600cf80368033e068e00cf812d8033e0a7e00cf81db8033e121600cf81008033e03f200cf806d8033e066e00cf80778033e019e00f38372803ce0a5e00f3833b803ce06fe00f3817f803ce05fa00f3807280372019f01cf0067c247c019f034b0067c22fc019f034d0067c11ec019f006d0067c00cc019f002f0067c002c019f03470067c096c019f053f0067c0e8c019f090b0067c1dc4019f07830067c2504019f02190067c0cf4019f05d30067c20c4019f00cf0071403be05de00ef817880f3a01c703810071c146401c700730071c00c401c7034b0071c0d1c01c7034f0071c19d401c705070071c1a7411ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1800080056002a001d80ef80076018e001d8064800760342001d800e8007e084a001f81048007e057e001f800f8008e0382002380518008e00fa0023842b8008e013a002384a08008e01be0023820a8008e082e0023819e8008e00b2002380f88008e02da002380da8008e0966002384a28008e066e0023844d8008e10620023803f8008e04b2002380e58008e048a002381dc8008e03da002384168008e1292011e800fc247c003f034d000fc242c003f0771000fc0004003f053f000fc22fc003f03a3000fc0d1c003f025b000fc0054003f00c9000fc077c003f034b000fc0834003f047b000fc031c003f001d000fc1094003f02bf000fc0684003f01a5000fc066c003f0349000fc0ae4003f) (ReplayFast.packedGroup 2 0x2b0295000ac0a4c081d0001848f8000606920001815c800060de6000180e78000606960001845f80006069a000181068000608f60001803680006006e0001801980006006200018017800060016000181a38000604b60001829f80006074600018485800060ee2))))
def a18 : List (Nat × Nat) := [(0,0x80834019a0ae04f0264122041), (10,0x1f40ee07603ac11a08b), (113,0x35787102820fe07c038010007801f008003e01d), (119,0xf807583a41900a8), (124,0x197c1de0e004882000f8041), (134,0xba01c40a083f81c00ce05702b013c09104001a00b003e018008003000e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d3000ec20c4003b0085000ec00a4003b0355000ec013c11ed000f848f8003e0692000f815c8003e0a7e000f84858003e0ee2000f81db8003e069a000f81a58003e003a000f82128003e031e000f80078007e003e00658341801960e9a00658041801960c7a0065807280196017e0065818080196015200dc800fc22fc003f090b000fc247c003f0771000fc1bcc003f000f000fc0de4003f01c7000fc14fc003f001d000fc1094003f018f000fc0824003f0001000fc0d2c003f034d000fc0834003f047b000fc01cc003f006d000fc00d4003f0033000fc002c003f0347000fc096c003f03a3000fc0d24003f0201000fc007c00cb06390032c0a7400cb08ad0032c107400cb06b10032c0ac400cb02a70032c1ccc00cb06010032c07e400cb01790032c1c9c00cb01ab0032c21dc00cb01f10032c008c00cb00270032c0cdc00cb033b0032c0cfc00cb05230032c029400cb064d0032c1f3400cb05610032c01a400cb03c3027f4009e04b6002783c180862004701cf0011c01b4004700310011c14fc004703490011c0d1c004705d30011c20c4004700ad0011c0194004700e30011c0094004701ed01fd4007e038e001f80058007e1216001f802c8007e066e001f800f8008e07da002381f48008e0816002380af8008e06060023814680c4a003f01cf000fc247c003f034b000fc22fc003f034d000fc11ec003f0035000fc00cc003f0031000fc0d1c003f025b000fc14fc003f03a3000fc242c003f0771000fc1c04003f0349000fc07e4003f017f000fc1ac4003f0783000fc08e4003f0219000fc174c003f0831000fc0434003f00ad000fc004c003f0443000fc038c003f01ed000fc0084003f0025000fc2324003f0673000fc0194003f0225000fc014c0451000f84858003e123e000f83b88003e0a7e000f800e8003e084a000f80c78003e0412000f81a48003e0572000f83798003e039e000f81a58003e117e000f81a68003e041a000f823d8003e006e000f80178003e0016000f81d18003e076e000f81a38003e038a000f80118003e03ba000f837e8003e0c82000f80548003e003e000f81f68003e07d2000f82058003e03fe000f807c8003e02be000f83778003e0606000f829b8003e0212000f819b8003e06ce000f80d68003e01ba000f82fd8003e0846000f81998003e01ce000f81868003e065e000f82038003e03e2000f80428003e065a000f83e08003e0a56000f83bc8003e0e0e000f81988003e073a000f82298003e1112000f819a8003e004e000f82838003e0672000f82d78003e0742000f81ad8003e001e05568042c0d2c010b05d30042c15d41061001f82128007e02fa001f80bc8007e0e2e001f83938007e055e001f81588007e018a001f80d58007e0f66001f843b8007e003e0085817281bba004701c50011c247c0047034d0011c242c004707710011c14fc0047001d0011c1094004702bf0011c0004004703490011c0ae4004706f30011c0d2c004708bf0011c08340047047b0011c01b4004700350011c002c004703a30011c0edc004703470011c008c010b03c90042c0a04010b027f0042c22b4010b02b50042c1ac4010b02030042c0214010f05070043c2544010f082d0043c07e4010f01ed01f440216006a008581a58021607420085805380216067e0085844b80216067603368011c07140047090b0011c247c004707710011c14fc0047001d0011c10940047018f0011c0824004701cf0011c0d2c004708bf0011c0d340047020d0011c11ec004700350011c00bc0047000b0011c09ec004702950011c0a4c004702910011c007c004703ed0011c0fa40047040b0011c03e40047015f0011c1bbc004703030011c0cdc004703130011c06b4004707330011c050c004705b70011c101c004708970011c07c4004705d30011c15d41061001f80c78007e02fa001f80cb8007e02f2001f830881c9a003b0001000ec247c003b06f3000ec0d2c003b08bf000ec0d34003b020d000ec11ec003b006d000ec00d4003b000b000ec0d1c003b025b000ec14fc003b03a3000ec242c003b0771000ec0d24003b020b000ec1774003b075d000ec064c003b00a5000ec0cfc003b033b000ec0cdc003b0333000ec0074003f0379000fc0f7c003f01c7000fc0214003f001f0011c008c010f03ed0043c0fa4010f040b0043c18e4010f01fd0043c07b4010f06ef0043c02c4010f01450043c22b4010f01b10043c1074010f077b0043c1e0c010f06b10043c0754010f02050043c042c010f05070043c2494010f00a70043c0d8c010f046301b0402160326008582ee8021606920085815c80216076e0085804180216033a008580c2802160312008581f48021608160085839380216015e0085818380216034e00dc8041c0fb40107017903a14008e038e002380058008e12160023800f8008e07da002381f48008e0816002381908008e02be0023814680c4a003f01cf000fc247c003f034b000fc22fc003f034d000fc11ec003f006d000fc00d4003f0033000fc00c4003f0347000fc096c003f053f000fc0e8c003f0349000fc242c003f01f9000fc05fc003f0783000fc1ac4003f0219000fc029c003f05d3000fc20c4003f00ad000fc141c003f0055000fc0094003f03b501a1400760eba001d80e78007600da001d801a800760062001d801780076041a001d829f800760696001d81a480076068e001d80e280076003a001f84568007e010a001f83588007e112e001f80538007e0ba6001f84188007e019a001f82838007e0026001f802a8007e0aea001f81238007e0686001f83898007e063a0572800ec064c003b075d000ec1774003b06f3000ec0edc003b034d000ec0074003f019d000fc0fa4003f040b000fc057c003f0161000fc007c004701850011c1904004701890011c043c0e4d001f81908007e0792001f81c88007e04f6001f809580c4a003b03ed000ec05f4003b0179000ec1c9c003b01af000ec0054003b03c9000ec0aec003b00c1000ec103c003b00f1000ec0bac08d5) (ReplayFast.packedGroup 3 0x1c90027c07e4009f019d0027c0054009f03c90027c0a04009f027f0027c199c009f00d70027c0f94009f01ed0027c007c009f032d0027c1de4009f07c10027c1efc009f03310027c1f6c009f058d0027c0cd4009f02570027c0ce4009f04470027c0d54009f034f0027c018c009f05070027c086c009f003d03674007e00da001f80178007e0a7e001f81a58007e068e001f82e98007e1062001f80428007e019a001f812c8007e088e001f802a8007e09b6001f80298007e00ae0236800ec082c003b00a5000ec0cfc003b033b000ec0cdc003b01cf000ec00d4003b0033000ec00bc003b091f000ec0d1c003b025b000ec0e8c003b034b000ec22fc003b06b1000ec1e0c003b0897000ec2504003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f80278015e0836005781f68015e055a005781508015e0616005781e48015e052200f08027c0764009f033f0027c0cec009f03370027c0ccc009f01c50027c247c009f03490027c0ae4009f06f30027c073c009f034b0027c22fc009f034d0027c0834009f047b0027c01b4009f00350027c0d1c009f025b0027c14fc009f03a30027c242c009f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4f845f8013e069a004f81068013e08f6004f81db8013e1216004f81058013e0bba004f83ae8013e0326004f80528013e003a004f82fc8013e1002004f83938013e035e) (ReplayFast.packedGroup 0 0x4f80e28013e001e004f80008013e123e004f81a48013e0572004f83798013e0696))))))
def a19 : List (Nat × Nat) := [(7,0x4041c00d006482c015c09e04c8244110041), (14,0x14107f83801980c805702b015009e04c824408200c), (15,0x2e807102820fc070033013c09104001a00b003e01c008003000c), (17,0x357974038814107f038013c099048822010006802e00f804000e), (19,0x6362e884a015c0ac05401a0082037), (39,0x10107f83801a00b005702b013c0990488234110041), (65,0x1c407883b81d80d006482c015a08c), (66,0x5d00e2047013c09102e008003000c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13000fc110c003f01cd000fc0084003f0025000fc07cc003f001f0022c17e4008b08010022c1c9c008b01af0022c1dec008b00d90022c199c008b02af0022c0a84008b03e50022c18e4008b01ed0022c0fec008b00550022c0cf4008b009f0022c0ce4100d001f848f8007e0696001f845f8007e069a001f823d8007e0416001f80528007e067e001f819d8007e066e001f84858007e0eba001f80368007e006a001f81a38007e04b6001f829f8007e0746001f83b88007e0e02001f83588007e0f06001f802a8007e0ce6001f81fd8007e076a001f81118007e009a022c8006c003c001b00010006c247c001b034b0006c22fc001b034d0006c0834001b047b0006c00dc001b00330006c14fc001b03a30006c242c001b07710006c0d24001b03470006c0714001b000d000fc0774003f06fd000fc1904003f00a9000fc007c008b04250022c0824008b018f0022c011400a303ed0028c07fc00a300f90028c0cdc00a303330028c013c00a3032d0028c1de400a307070028c1f0400a3052b0028c0cc400a3039d0028c222400a303350028c076c00a305070028c19e400a303a10028c075400a3033f0028c219406a5004f848f8013e0692004f815c8013e039e004f81a58013e117e004f81a68013e08f6004f80368013e005e004f829f8013e0746004f81a38013e0ba6004f84188013e010a004f80668013e04b2004f80e58013e07ca004f80f68013e010e004f84168013e067a004f826d8013e0672004f80298013e066a004f83d58013e1006004f81988013e120604d08022c242c008b091f0022c1dc4008b053f0022c1094008b018f0022c0824008b034d0022c0aec008b06fd0022c0774008b01c50022c1bcc008b01cf0022c0d2c008b08bf0022c0834008b047b0022c01b4008b00330022c00bc008b03470022c096c008b07010022c0edc008b03490022c0804008b01f90022c036c008b03370022c0ccc008b032f0022c0114009f02af0027c072c009f02b30027c0f2c009f00cd0027c03b4009f07790027c1c1c009f07c10027c21dc009f05790027c07c4009f02490027c095c009f024f0027c1794009f05cd0027c2544009f039b0027c155c009f03590027c1edc009f06370353401160c8200458054801160572004584308011601220045800d80116061e0045815280ad2003f091f000fc0d24003f000d000fc1904003f00a9000fc0714003f000f000fc0004003f02b9000fc0edc003f090b000fc1774003f0193000fc007c008b03ed0022c0614008b01890022c1c9c008b01a70022c02fc01b9001f848f8007e0696001f845f8007e069a001f81068007e08f6001f81058007e014a001f819f8007e0676001f819b8007e0666001f81978007e1216001f80c98007e0eba001f82ee8007e0692001f80548007e0576001f837e8007e03ba001f83798007e00da001f802e8007e008a001f801b8007e0066001f81a38007e04b6001f829f8007e0746001f80fc8007e033a001f800f8013e065a004f83bc8013e0e0e004f83e08013e0a56004f81988013e0af2004f819a8013e03aa004f812b8013e0672004f81a98013e0796004f819e8013e06aa004f80ed8013e01da004f80758013e0702004f81d28013e0956004f828c8013e038e004f81ad8013e0e46004f800d8013e107e004f81fa8013e0e5a004f83bd8013e0db6004f81028013e03c6004f82508013e069e004f81a88013e0a0e004f81ae8013e09ee004f80288013e0096004f82ab8013e0f32045c800fc0d24003f02b9000fc073c003f002f000fc0334003f001f0027c072c009f01ed01f240036038a000d8007800360002000d848f800360692000d815c800360de6000d8106800360a7e000d8485800360ee2000d81db80036069a000d81a380036009e000d8212800360412000d815f80036031e000d80328003607da000d80ff8003601f2000d831680036066e000d80068015e0bf20057820d8015e0d72005784498015e0542005780688015e0356005781e48015e052200f08006c247c001b03490006c0ae4001b01cf0006c0d2c001b08bf0006c0d34001b047b0006c00ec001b00370006c00d4001b00310006c00bc001b03470006c096c001b053f0006c0e8c001b090b0006c1dc4001b07010006c1ac4001b07830006c225c001b00570006c174c001b08310006c0334001b00130006c1e74001b00e30006c0954001b02590006c072c001b02470006c0914001b00870006c07b4001b003f0006c0c74001b03e50006c2394001b01cd0006c1634001b086d0006c0e0c001b06a70006c175c001b000d0045c08c40117066901b24021e0702008780368021e105a008782838021e11ba035c8032c242c00cb091f0032c1dc400cb053f0032c013c00cb04250032c063c00cb034d0032c0afc00cb02090032c071400cb000f0032c000400cb03490032c0ae400cb06f30032c073c00cb034b0032c22fc00cb020d0032c11ec00cb006d0032c00dc00cb03470032c096c00cb03a30032c0edc00cb02010032c07e400cb01970032c036c00cb03370032c015c00cb01d90032c17e400cb08010032c1c9c00cb08bd0032c06ac00cb00910032c005400cb03c90032c0a0400cb027f0032c15b400cb06670032c0e2400cb02030032c075c00cb00d10032c035c00cb09510032c0f9400cb05070032c07b400cb03fd0032c0e8400cb04470032c0b2c00cb02d70032c0b6400cb046b0032c209c00cb01550032c018c00cb032d0032c1f0400cb03310032c201400cb03350032c0d6c06710063848f8018e06960063845f8018e069a0063823d8018e006e006380188018e0a7e006381d18018e0692006381a38018e1216006382e98018e1062006380098018e01c60063819e8018e013e0063819c8201a00af006d002bc00d400af0031002bc00bc00af053f002bc0d2c00af0349002bc0d1c00af06b1002bc225c00af0381002bc174c00af0831002bc033400af00e3002bc096400af0247002bc111400af0951002bc009400af0507002bc182c06b9) (ReplayFast.packedGroup 3 0x6b10022c1e0c008b09410022c00a4008b08f70022c09740f8d001f848f8007e0696001f845f8007e069a001f823d8007e0416001f80528007e067e001f819d8007e066e001f81998007e038e001f81a48007e0572001f801b8007e006a001f80198007e0746001f83808007e068e001f84858007e003e0045819680116004e004583e08011606c2004581988011606c60045800c80116066a004582d2801160672004580eb8011606aa004583338011603aa03bc800fc247c003f090b000fc1d74003f05dd000fc071c003f0349000fc0ae4003f01cf000fc0d2c003f08bf000fc0d34003f047b000fc01b4003f0037000fc00c4003f053f000fc0e8c003f0347000fc174c003f0831000fc02b4003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d8018801360746004d81a6801360696004d81a3801361216004d845f801360ba6004d8418801360026004d82218013603e6004d8022801360bf2004d835c801361126004d806c80136035e04048022c082c008b00a50022c0cfc008b033b0022c0cdc008b00350022c00cc008b091f0022c0d1c008b025b0022c0e8c008b034b0022c22fc008b) (ReplayFast.packedGroup 0 0x136123e004d82ee801360692004d815c80136039e))))
def a20 : List (Nat × Nat) := [(6,0x4041c00d005802b813c0990488234110041), (15,0xff07703801a00cc06402c015c0ac04f026412208f04402000d0041), (34,0x5041fe0e0066032015c0ac054027813209102f810403e01d), (38,0x5d00a083fc1dc0e807003301900b005702b013c099048822008200e), (39,0x5d007f03801980ae04f026412c091044020008200c), (49,0x2e803f81c00ce05702b013c09104001e0082018), (67,0xd5e14107f03e01c008003a016007c03b01b808003e01d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x330006c247c001b03470006c096c001b034d0006c242c001b020b0006c1774001b075d0006c0294001b033f0006c0cec001b03370006c0ccc001b000d0007c0774001f02bb0007c122c001f08550007c17a4001f02af0007c0754001f01c70007c081c001f000f000cc1de40033052b000cc1f040891000f842b8003e0386000f80408003e123e000f81a48003e0572000f83798003e039e000f80368003e0076000f80188003e005e000f829f8003e0746000f84858003e0ee2000f83808003e0696000f81a38003e117e000f82e98003e1062000f80568003e0026000f82218003e0afa000f80e68003e004a000f81918003e0772000f81258003e03da000f84398003e0216000f81228003e0a0e000f83d38003e0f8e04da8006c082c001b00a50006c0cfc001b033b0006c0cdc001b091f0006c1bcc001b01cf0006c00c4001b03a30006c242c001b07710006c0d2c001b03470006c22fc001b001d0006c1e0c001b01c50006c07d4001b03790006c174c001b08310006c071c001b00130006c011408850009848f8002606920009815c800260de60009829f800261216000983b880026069a000981a580026117e0009800780026001a000981bc80026003e0009821280026057e000980c780026001200198341800660e9a0019831e80066079a001980728006601da001980548006605160019843580066055e001983178006607ca0019816680ff20013090b0004c247c001307710004c14fc0013001f0004c10940013018f0004c0824001308bf0004c1bcc0013000d0004c0de4001301c70004c003c001300010004c0d24001302b90004c0d2c0013034d0004c08340013047b0004c00dc001303a30004c00240033032d000cc0084003301f9000cc0fb4003301ff000cc03e400330337000cc0ccc003307c1000cc0d8c00330361000cc00640879002181968008606620021819a8008606720021819e80086038e0021848f8008606960021845f80086069a0021823d8008600da0021801b80086006a0021801980086068e0021812d80086074600218380800861216002181008008601b60021819b80086066600218013800860f82002181b18008606c20021800c800860b4a0021813e8008603ae002183338008603aa0021815080086077a0021831c813220013090b0004c247c001307710004c14fc0013001f0004c10940013018f0004c0d34001302bf0004c0824001308bf0004c1bcc0013000d0004c0de4001301c70004c003c001300010004c0d24001302b90004c0834001303470004c008c001303ed0004c07fc001300f90004c0cdc001300090010c17e4004306b90010c224c004307330010c02f4004300d10010c06ac004305e9020f40026123e000981a38002606920009845f800260746000980e7800260696000981a68002608f60009801880026015a00098010800261062000982e980026006e0009801a800260a7e00098485800260ee200098358800260f06000980048013601c6004d82298013611ca004d81b18013600c204d68011c0834004700010011c007c004708bf0011c247c004703a30011c073c0047034b0011c0d340047047b0011c00c40047090b0011c1dc4004706f30011c0034004703790011c071c004700ad0011c07340047004f0011c20c4004705d30011c14fc004704250011c063c004702090011c003c004703490011c0ae40047006d0011c0d1c0047025b0011c0804004701f90011c065c004700db0011c0cdc004700090011c17e4004708010011c1c9c004701ab0011c008c009b033d0026c136c009b03390026c001c009b00050026c0cd4009b05150026c1eac10d9002381a48008e068e002380e78008e0062002380568008e004a002384188008e0ba6002380368008e041a0023829f8008e0ee2002381a68008e0046004d80718013603e2004d822280136040608768004c22fc0013091f0004c0e8c001301cf0004c0d2c0013034d0004c11ec001300310004c02b4001301cd0004c013c001303490004c0d1c001300250004c0084001308310004c174c001300130004c110c0013006d0004c00d4001300330004c096c0013053f0004c242c001307710004c1c04001306b10004c1e0c001300230004c038c001309410004c0024009b02610026c1184009b06730026c0fec009b03550026c177c044d001f845f8007e1216001f848f8007e0ee2001f83798007e001a001f81bc8007e038e001f80078007e0002001f81a58007e069a001f81068007e08f6001f801b8007e0066001f81a38007e04b6001f81d18007e0416001f80c98007e014a001f819f8007e0676001f819b8007e0666001f800f8013603ba004d837e80136009a005180c2801460312005183938014600a2005381968014e0f82005383bc8014e0e0e005382958014e0662005381d28014e066a005380ed8014e06a6005382d08014e03aa04a48028c247c00a303490028c069c00a3090b0028c1d7400a305dd0028c0ae400a306f30028c073c00a3006d0028c00ec00a300310028c00bc00a3053f0028c0e8c00a307710028c1c0400a3034d0028c0d2c00a303470028c22fc00a305d30028c20c400a300ad0028c004c00a304430028c073400a300250028c21a400a301f30028c02fc00a304050028c081c00a300ed0028c0c8c00a305a10028c092c00a302af0028c075400a302a30028c0f9400a3057d0028c18cc00a301ed0028c070c00a3010b0028c21cc00a305070028c091400a307c70028c1e9c09b5004d82ee801360692004d815c80136076e004d81a6801360c7a004d83a1801360152004d814580136034e00dc800fc247c003f034b000fc22fc003f034d000fc11ec003f020b000fc0294003f033f000fc0cec003f0337000fc0ccc003f01c7000fc0d24003f02b9000fc00d4003f0347000fc096c003f090b000fc1dc4003f0701000fc007c009b01f90026c0fb4009b01fd0026c013400a3032d0028c1f0400a303610028c0d8c00a300190028c118c00a304670028c07540835) (ReplayFast.packedGroup 3 0x3a30007c242c001f07710007c0d24001f05d30007c20c4001f00130007c038c001f000f000cc0de400330649000cc071c00330059000cc02b400330443000cc0cdc00330025000cc034c00330783000cc220400330941000cc1aec003307ad01ad4003e039e000f84188003e0696000f82e98003e0026000f801a8003e00f6000f83588003e00ea000f80408003e10ae000f803e8003e0692000f815c8003e0062000f80178003e0a7e000f81a38003e038a000f80478003e052a000f80668003e04b2000f80e58003e048e000f80438003e03da000f81dc8003e039a000f80558003e02ce000f818f8003e03e6000f82b48003e0fc608808006c01ec001b00810006c215c001b007d0006c0704001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19845f80066069a0019823d8006600da001981a38006604b6001984858006604020019806d8006601f2001980fc81802001f091f0007c0d2c001f08bf0007c0d34001f047b0007c00d4001f007b0007c1ac4001f000d0007c0204001f007d0007c01e4001f06f30007c073c001f006d0007c00cc001f00310007c0d1c001f025b0007c14fc001f) (ReplayFast.packedGroup 0 0x6604120019848f800660696))))
def a21 : List (Nat × Nat) := [(4,0x2020e006802c015c09e04c8244110041), (6,0xa083fc1c00d006602c015c09e04c8244112041), (7,0xba00e006803301600ae056027813209104482000f8041), (12,0x65f07e83801a00c80580244100041)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x77e8006c0014001b020d0006c0004001b00090006c077c001b090b0006c031c001b00c90006c0694001b00030006c247c001b034b0006c22fc001b034d0006c11ec001b00350006c1ac4001b019b0006c1bcc001b01cf0006c01b4001b03470006c096c001b053f0006c0e8c001b05d30006c20c4001b00e30006c0034002703450009c001c00270097043f40036123e000d81a580036117e000d81a68003608f6000d81d1800361216000d83b8800360a0e000d849280036007a000d819a80cc2000f091f0003c20c4000f034b0003c174c000f00130003c22fc000f034d0003c0834000f047b0003c00c4000f03a30003c0c74000f053f0003c038c000f00730003c01b4000f00370003c0d1c000f025b0003c242c000f07710003c1c04000f03450003c001c001b00690006c1a74001b07ff0006c00fc001b00e90006c23dc001b08e50006c0cfc001b069b0006c0d4c001b033504464001e0a7e000781068001e0ba6000784188001e01c6000780368001e068e000781a28001e012e09508002c242c000b091f0002c1dc4000b053f0002c0834000b00010002c0024000b01df0002c031c000b00c90002c0694000b00030002c1094000b02090002c0d2c000b08bf0002c0d34000b047b0002c00d4000b06b10002c01b4000b005d0002c002c000b03470002c096c000b03a30002c0804000b03e90002c07b4000b06ef0002c07bc000b00050003c003c000f03370003c0cec000f033f0003c1374000f05230003c0294000f064d0003c1a54000f08670003c13f4000f0043022640016039e00058106800160a7e000581a580016068e000582e9800161062000580538001601c600058043800160a0e0005804b80d120007091f0001c0d2c000708bf0001c0d340007047b0001c00d4000706b10001c073c000700330001c00c40007000b0001c0d1c0007025b0001c14fc000703a30001c242c000707710001c082c0007075d0001c02940007033f0001c0cec000703370001c003c000705d30001c20c4000700550001c0034000709410001c0074000700450001c00a4000703550001c059c000709090001c001c000700050001c000c003f021d04394003607d2000d80f680032001f03330007c00cc001f03470007c096c001f08bf0007c0cb4001f02750007c009c001f03610007c0d8c001f0269040a40036123e000d8485800360eba000d80e7800360696000d845f80036069a000d823d8003600da000d81a38003604b6000d829f800360746000d82e9800361062000d80538003600aa000d8283800360052000d83e5800360686000d8085800360672000d83988003600d6000d819a800360b2a000d819881362001300010004c247c0013034b0004c22fc0013034d0004c08340013047b0004c00cc0013053f0004c242c001307710004c0d1c001300090006c0704001b007d0006c01d4001b007b0006c0034001f04250007c0824001f018f0007c218c001f000f000fc0064003f0337000fc1e0c1135) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x91f0001c0d2c000708bf0001c0d340007020d0001c11ec000700730001c01b4000700350001c14fc000703a30001c242c000707710001c1c04000703470001c0024000701df0001c031c000700c90001c066c000701a50001c1ac4000700030002c028c000b007d0002c0124000b034f0002c0014000f03450003c01a4000f00070006c003c001b01eb0006c0cdc001b06950006c0f0c001b033b0006c1384001b014b0006c177c001b04dd0006c012c001b04fd02ed4001e068a0007848f8001e0a7e000781a78001e06960007845f8001e069a000781068001e08f6000781a38001e04b6000781d18001e1216000782e98001e10620007800380036012e00868002c247c000b053f0002c0d3c000b03470002c096c000b034b0002c22fc000b034d0002c11ec000b00330002c2504000b00350002c1ac4000b03810002c01c4000b006d0002c0174000b090b0002c082c000b075d0002c0074000b00290002c0294000b03430002c0d74000b03550002c1f24000b07b90002c01040e41000384858000e0012000380d28000e0192000380638000e03be000380008000e123e000381a58000e117e000381a68000e041a0003823d8000e00e6000380368000e068e0003812d8000e0a7e000381d18000e0ee2000381008000e0006000582128001604120005800280036001a001380078004e03ce0013819b8004e0676001382708004e01b60013819f8004e0a46001383268004e0bfe0013834a8004e00de) (ReplayFast.packedGroup 3 0x4e10ae001380e18004e0916001381578004e03aa0013842c8004e0772001382be8004e03de001382928004e0a360013826d8004e10e60013812281e9a001b00bb0006c0d24001b02b90006c1bcc001b01cf0006c0f7c001b085d0006c0714001b01cb006640026067e0009819d80026066e0009819980026123e000981a380026121600098196800260f82000982958002606be000983838002606620009819a8002606720009819e8002605ce035a8003c03241179000582838001607420005819f8001606760005819b80016123e000581d1800161216000583b880016117e000583c180122000700010001c073c0007))))
def a22 : List (Nat × Nat) := [(1,0x8083801a00ae04f0264122041), (2,0x3b505041a00cc05702b01500a004f0264122041), (3,0x78834016e0a90500264122037), (4,0x1ac0ba20fe07e033815c0a8048820008202c), (6,0x5d00e204701c20d006602c013c0990488220108020), (7,0xc6c5d10e205041980ae05602a0082030), (9,0x3b51b68ba01c40a084701c20cc06002ec1700b705802b414009e04e026412c091044815808203b010007c03a017)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1194 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1194 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1194 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1194 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1194 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1194 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1194 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1194 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1194 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1194 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1194 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1194 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1194 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1194 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1194 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1194 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1194 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1194 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1194 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1194 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1194 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1194 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1194 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1194 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1194 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1194 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1194 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1194 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1194 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1194 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1194 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1194 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1194 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1194 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1194 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1194 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1194 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1194 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1194 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1194 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1194 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1194 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1194 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1194 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1194 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1194 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1194 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1194 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1194 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1194 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1194 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1194 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1194 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1194 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1194 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1194 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1194 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1194 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1194 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1194 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1194 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1194 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1194 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1194 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1194 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1194 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1194 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1194 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1194 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1194 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1194 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1194 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1194 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1194 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1194 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1194 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1194 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1194 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1194 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1194 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1194 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1194 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1194 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1194 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1194 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1194 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1194 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1194 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1194 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1194 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1194 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1194 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1194 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1194 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1194 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1194 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1194 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1194 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1194 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1194 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1194 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1194 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1194 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1194 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1194 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1194 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1194 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1194 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1194 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1194 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1194 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1194 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1194 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1194 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1194 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1194 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1194 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1194 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1194 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1194 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1194 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1194 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1194 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1194 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1194 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1194 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1194 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1194 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1194 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1194 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1194 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1194 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1194 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1194 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1194 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1194 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1194 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1194 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1194 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1194 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1194 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1194 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1194 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1194 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1194 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1194 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1194 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1194 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1194 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1194 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1194 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1194 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1194 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1194 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1194 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1194 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1194 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1194 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1194 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1194 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1194 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1194 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1194 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1194 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1194 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1194 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1194 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1194 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1194 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1194 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1194 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1194 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1194 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 14, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1194 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11086) : outRef i%2≠0 → outRef i/2<1194 ∧ newAt (outRef i/2)=i := by
  by_cases he0_87 : i<5568
  · by_cases he0_43 : i<2752
    · by_cases he0_21 : i<1344
      · by_cases he0_10 : i<640
        · by_cases he0_5 : i<320
          · by_cases he0_2 : i<128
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
              · by_cases he3_4 : i<256
                · have h := routePg3 ⟨i-192,by omega⟩
                  rw [show 192+(i-192)=i by omega] at h
                  exact h
                · have h := routePg4 ⟨i-256,by omega⟩
                  rw [show 256+(i-256)=i by omega] at h
                  exact h
          · by_cases he5_7 : i<448
            · by_cases he5_6 : i<384
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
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
        · by_cases he10_15 : i<960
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
              · by_cases he13_14 : i<896
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
                · have h := routePg14 ⟨i-896,by omega⟩
                  rw [show 896+(i-896)=i by omega] at h
                  exact h
          · by_cases he15_18 : i<1152
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · by_cases he16_17 : i<1088
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · by_cases he19_20 : i<1280
                · have h := routePg19 ⟨i-1216,by omega⟩
                  rw [show 1216+(i-1216)=i by omega] at h
                  exact h
                · have h := routePg20 ⟨i-1280,by omega⟩
                  rw [show 1280+(i-1280)=i by omega] at h
                  exact h
      · by_cases he21_32 : i<2048
        · by_cases he21_26 : i<1664
          · by_cases he21_23 : i<1472
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · by_cases he24_25 : i<1600
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
          · by_cases he26_29 : i<1856
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · by_cases he27_28 : i<1792
                · have h := routePg27 ⟨i-1728,by omega⟩
                  rw [show 1728+(i-1728)=i by omega] at h
                  exact h
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · by_cases he30_31 : i<1984
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
        · by_cases he32_37 : i<2368
          · by_cases he32_34 : i<2176
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · by_cases he35_36 : i<2304
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
          · by_cases he37_40 : i<2560
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · by_cases he38_39 : i<2496
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
                · have h := routePg39 ⟨i-2496,by omega⟩
                  rw [show 2496+(i-2496)=i by omega] at h
                  exact h
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · by_cases he41_42 : i<2688
                · have h := routePg41 ⟨i-2624,by omega⟩
                  rw [show 2624+(i-2624)=i by omega] at h
                  exact h
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
    · by_cases he43_65 : i<4160
      · by_cases he43_54 : i<3456
        · by_cases he43_48 : i<3072
          · by_cases he43_45 : i<2880
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · by_cases he46_47 : i<3008
                · have h := routePg46 ⟨i-2944,by omega⟩
                  rw [show 2944+(i-2944)=i by omega] at h
                  exact h
                · have h := routePg47 ⟨i-3008,by omega⟩
                  rw [show 3008+(i-3008)=i by omega] at h
                  exact h
          · by_cases he48_51 : i<3264
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · by_cases he52_53 : i<3392
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
        · by_cases he54_59 : i<3776
          · by_cases he54_56 : i<3584
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · by_cases he57_58 : i<3712
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
          · by_cases he59_62 : i<3968
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · by_cases he60_61 : i<3904
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
      · by_cases he65_76 : i<4864
        · by_cases he65_70 : i<4480
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
          · by_cases he70_73 : i<4672
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · by_cases he74_75 : i<4800
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
        · by_cases he76_81 : i<5184
          · by_cases he76_78 : i<4992
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · by_cases he79_80 : i<5120
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
          · by_cases he81_84 : i<5376
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · by_cases he82_83 : i<5312
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
  · by_cases he87_130 : i<8320
    · by_cases he87_108 : i<6912
      · by_cases he87_97 : i<6208
        · by_cases he87_92 : i<5888
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · by_cases he90_91 : i<5824
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · by_cases he95_96 : i<6144
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
        · by_cases he97_102 : i<6528
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · by_cases he100_101 : i<6464
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
          · by_cases he102_105 : i<6720
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · by_cases he106_107 : i<6848
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
      · by_cases he108_119 : i<7616
        · by_cases he108_113 : i<7232
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · by_cases he111_112 : i<7168
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
          · by_cases he113_116 : i<7424
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · by_cases he117_118 : i<7552
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
        · by_cases he119_124 : i<7936
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · by_cases he122_123 : i<7872
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
          · by_cases he124_127 : i<8128
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · by_cases he128_129 : i<8256
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
    · by_cases he130_152 : i<9728
      · by_cases he130_141 : i<9024
        · by_cases he130_135 : i<8640
          · by_cases he130_132 : i<8448
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · by_cases he133_134 : i<8576
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
          · by_cases he135_138 : i<8832
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
        · by_cases he141_146 : i<9344
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
          · by_cases he146_149 : i<9536
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · by_cases he147_148 : i<9472
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
      · by_cases he152_163 : i<10432
        · by_cases he152_157 : i<10048
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · by_cases he155_156 : i<9984
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
          · by_cases he157_160 : i<10240
            · by_cases he157_158 : i<10112
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
              · by_cases he158_159 : i<10176
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
        · by_cases he163_168 : i<10752
          · by_cases he163_165 : i<10560
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
          · by_cases he168_171 : i<10944
            · by_cases he168_169 : i<10816
              · have h := routePg168 ⟨i-10752,by omega⟩
                rw [show 10752+(i-10752)=i by omega] at h
                exact h
              · by_cases he169_170 : i<10880
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
            · by_cases he171_172 : i<11008
              · have h := routePg171 ⟨i-10944,by omega⟩
                rw [show 10944+(i-10944)=i by omega] at h
                exact h
              · by_cases he172_173 : i<11072
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11086 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11086 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11086 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11086 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11086 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11086 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11086 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11086 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11086 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11086 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11086 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11086 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11086 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11086 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11086 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11086 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11086 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11086 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 42, newAt (1152+i.val)<11086 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1194) : newAt i<11086 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
