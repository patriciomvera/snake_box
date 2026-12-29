import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x5b296c91ead78d5b3971d14217a95e303ec59883ea59796ec0ae965a058d6619bba6e89b7a6d49b1e6b69aa66999a1d2e1547cd4647f0d2b4ef4d3747a94b734fd1f34e3cb432cf87861d6268413e268342602b33ca0f252ce432a24341ce13cc1b40c0c30213984de137411c0f4c2ed else (if page < 2 then 0x9c6a6fa53254cb617e71c9c666f99b3269e4f81840640e7189c3e6f89b8a6cb9a317f299e120a48897bc48757b65ee1917454d1625cd172d457d73241a56e15b718e041958fd9bde6ca9a7268b9c58d5835c0d595e997a25e917235c9d8595c98ade2b2d81860e16d41edd6cf1ea5721 else 0x87623a287523aa87ae3b090720e253bd4e77f5535a4d8d35d4fc53f58b923578b05e44773232e8cd5d467511d438cbdc208a69c1e8a49c1c706e28e854a03684ae01c7715dbf83da0ff83edd2d83ddcae72a5ff47015c047009fe77901d187719b36740dcaf5849616585d6199c6e6fb)) else (if page < 5 then (if page < 4 then 0x14283ef0d142bf059e52b98da52c98e263a998266292ce4bf92ca4c2986e44491364508efa3bc8e165bb8e2a30f8c6e1f897265cb865219d86465af869219396d21a1864a5b2831658295e257b968a5775d757667746594964659072ee545708e55f957967359f567c59edb959512543 else 0x15905631588561153c54d153054b15285491520547151054214fc53c14cc53114c052f14b85281490521145960094ed64e67019bc66bd995664597465bd92e648591a644190463b58c4620186d618d85361058255fe57355be159c54b54454c0122845910ae41b4f423ba4b4a24c48af) else (if page < 6 then 0x62396bd5ad16b05a8169f5a753384cd10eb439d0e443890d2433d0c93f00fbb3ed4fb32edc9dc18246081818605180860118005fa17e45f817d45f117c05ef17b05eb17a45e717945e4178c5e217845de16c05af16b45ac16885a0167859d167059b1648590163c58d163057b15e8567 else 0x829e2fe9059fa189ca47b9005b8389aa2666e01fb96d61b577ec9c066f6182360898e565ad961657d0ac63f98fc3a20b482d1d85d2d1966622ad81959958615485148526143f2b110434e1c8ae3ba152b22a0ee23b84edb3b58e58226c1360c103000ba811d044a75d9d66750624188f))) else (if page < 10 then (if page < 8 then 0x9219493905138166e99aa9d5a74f9d3a74d9d2e74a9d267489d1e7469d1674200d60152c2de1b970a5bc962c8be2334d07476657a47608c037c0dec4b096cb97ce647991a33d89be55a9566558990e63f7ffe55697b5b15860e37185961828dc248985c636b8c1609d91e60b08c12417 else (if page < 9 then 0x98700871eed3db4f44f133abd21416f5522023a40853cd4396c5d588632e753786061c75f11314b5a08d48545f44a853ba6331070390c8f15ec52245458aec4895906456e7514839b7673c08884ded1c24424fdc52418b460117852f918fb63718145c65913016c17c5b1598e9419777 else 0x50c892c4ac8859353d73854695100104ded37e0deb3a54eb109ac3ac50a01fd55595581128463124d2d04b112c610fc4ad085c35108f48430819b719181fad7e525d7941e5089431e53799dc658a1de6679a9c8383c24f6935a00c77c03b77219c8a670a4f779b5e6c7651d908d1dc5c)) else (if page < 12 then (if page < 11 then 0x102012d864031020ed9649d6d8c55ffc3505e7c47c5e6e08061208cf79522285568fdd470d6c65e1971a5c6d10b3f79787524937d47116c760158545bf425785e4af729117fe601dd6759115063bfd4d704c8a0c4230eca378dc1950d9d9e9899c70703de1e913a0da73adad95f70a0a else 0x717e1953a44cfa48e0b3f115ceba522dd7a5e7121a4ed195029481113c158ca359e7543a3883c37908ea63e550038094bf1834bbe62c877a5e786bd8dccd6660292911de58d20a28f4c5ab8f4d5ec07806d898f842c8a7f1df866584c4f7c9d61d234e6c0890da98c95a580af5ed57fa) else (if page < 13 then 0x60a05090729fa30344a4580410af97d4d564a28dc72a1157f553956863457af196d8cf04eca8010b8d8e097c6bb82b86e21b6107722904e1194c70c375901a546044e2a74216531845b41422ff5cb1b6c359536f3589fc68c09c75809d9a68c2d947181055215a853825ce04e4671940 else 0x45660e83a4e3218134e94931d95237bc165631a27310a5a7e212d2a2891d1d68ec66495a6d23603c8d76379d8069414b9837864df797d57955d460e28157fd6294cee2f987d83958e573184c60896e20865983a740d48163780d5510d90a995b58ee5e5e64b05a947e6e7957e55f4405)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x549a752622570b143434d198c2923640cf54ea939537a4d0f58124e94f1d02d0d7e1a80be2127457101c662d93a626219a12ac70b22ece175fb90212a4dd3a64a414593313ad02418a12568cc268c1a317245ce068687fb68cd9c65915603603154d93bc214297ceea23e1883584d1fd else (if page < 16 then 0x974e3bb87d25e298f244519813163751bff9364ada93a883d8dbd0845109430540c1c254bdaa88b1dd262a08ef67eaa2e317a961817f666310a1af276224b5921e4786b0528e4c0649f67c8b5c58a963359085bb5cda2c860ba50d76893d940c994f635dfab6099cf65e10dc34a19c73 else 0x5e2174558a162c58d157b4ee55253d5db1c5e0cd634568477641e740717673f0c98d4500296413ab513649ac07a5045302505008f182d8d3635141968d266e3d2574a5d1a4e780b07d5816576268763ad8e1dadb86fd8c88679d8398e61468355e0b00ae5e58f09aa6971595d971a1fb)) else (if page < 19 then (if page < 18 then 0x5041a1066dcd1f565db9d59a999b924156929e5ad5860182b6409168491617585cda0a73898a4609d43355b16fc52a992d54b9953665e14b35c8f584d7e16d3d64522248d42d35a8d540a3562784a4239407d7753ab860c2991bf960c9e2c749c16963b17a03579af5651589334117ec else 0x4a79f8d703a08547353c26ded60e4dc5496534655b23747835b6617c730130b33262e25aa09e105a02621e761f91dbc78785605701bbd76334a52500b502c0961e0ef409962b63c961a869842b02c166917ee64862c18b149d0f936f8d6cc926552962711286c1957328057732f89a2f) else (if page < 20 then 0x1fe8aef3618a7e47159a42bb8ac93498b1440b194c349d3c1349526f49ed62358a40de348e0e5494cd22362912944acd964abcd2044fc0df58192b749992b89398ab69054dc42ad4a7129ccdbb49f5260543902a90edac4561547456050d829500f11300d71357160c409102e9084e20 else 0x1f385b6120d6a2021479e177d2a45ab523c58c67419d0d94e2addb684935a896a6de5858d8a0258221c60db194d8e9860337f079f16d1391582cb103668f500ef43bc6b7198a1e55fae8310d9d0d1d63b49e9c4e581d5135df9aa44948dd039b0d5f4b819633760b1729bcaa92248aaf))) else (if page < 24 then (if page < 22 then 0x9c892e64ba16471f980b855ddab752e0774352daab253c6fa108c4311af08d01624cf475f8d0b44ea0a980e0d24018560102047766a3969510c0a466a00a8b55bc7496a3c43580a441d48f8de67e9e0374745022166857d3128f48928556686c0d3012fd2ba1e152575dac3f14741234 else (if page < 23 then 0x909da0c853555e376c7132ad14c536616056de1c644930a6a490936c48cd23b10c905134bd3a448e940248f52396ab05ce7f145c755c158756118ad55e9c747045527548c7ae25c8e5f55d26314f215248ba05cd59012635bf92ea98c958084e557878812e289ad2e552f12e94b91282 else 0x1c707122af59dd497c817492d13e5025140411d2564979ab04db87365dbd61d5da114c5f2e0566848fa6539875f562842d42c53e86a5e04980c44852a88a5136480d4497472841248c33ad47714809630824d61c4e6a3b635408fb4a614bb58ca187808506b84d6425470545261fe04a)) else (if page < 26 then (if page < 25 then 0x1dad5711d99ccf2ab8f6a1dc140c3da616b2b20d7d59182fa13240d784d8099173140753f00ed4aa0775373406747c96394138dc135ed1244ac4d971ba52874ab80d3296953934b91184ad52a36acde565f054f41e4177040f961168a44b96669a9055b59a9492a17e85f42d362f9138 else 0x580a17f60424c149b126e4aa52845144794361cd8c4e4d2704e1122f3694d481b49aaf1f1078f691867a521556a1ddc75b4c60dba08c512358516158588a4739f86e04a9e03b1cf8e9c4e48cfd90692406ad8d0a1d85cde4e2e047839015c49ca04b02de1261db97cf80821a71d9557c) else (if page < 27 then 0x855479658f93ec48c8ea18121b704e818b61e6dab11e84ab985e070a40f55621c5138c1e807a2861562f560946d559cd491e4912a351cab155d963a55ad5833414760451c75c1d7475e1d292b34ac07c040ad26d340cfa755c84a602ad53118bc09a496d60a49c52bd5dd15304984434 else 0x27611e607991e7163c1e5da9649dc79a2b1e16718ba1638e7e2e6)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x47c6026993664d9935fb0993664d993664d993664d993664d43051ad993664d993664d993664d993664d811264d04e1259993664d993664d993664d9935534993664d99351989935faf42216544655367803d48f65ecad0518664d99349f699354989934000470a08634691b85470746 else (if page < 2 then 0x993664d993664d993664d993664d993664d993664d993664d993664d71f664d993664d993664d993664d993664d993664d993664d993664d993664d9935492993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d326664d993664d477e64d else 0x993664d993664d993664d993664d46de64d993664d993664d993664d993664d993664d649e64d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d99351fe993664d993664d993664d993664d993664d993664d)) else (if page < 5 then (if page < 4 then 0x993664d993664d993664d825264d993664d9936052993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993634f993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d) else (if page < 6 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d))) else (if page < 10 then (if page < 8 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993512e993664d993664d993664d else (if page < 9 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d49aa64d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d)) else (if page < 12 then (if page < 11 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d) else (if page < 13 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else (if page < 16 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d)) else (if page < 19 then (if page < 18 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d) else (if page < 20 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d))) else (if page < 24 then (if page < 22 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else (if page < 23 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d)) else (if page < 26 then (if page < 25 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d) else (if page < 27 then 0x993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d993664d else 0x264d993664d993664d993664d993664d993664d993664d993664d)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x1c40a204d024e10288134093c40a204f008f1030814409fc40a204f024f1028813c09b9e06f027803f3c0de05f027e7817c0a204fda04d02280376817409a045a204d0228036e814409a045d605b026812ec812408a009d20590248117140aa045002e2815409a045a084ee82137a084be8212da084a68211fa0847682119a0844704102041018e0810407e03dfe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80be080fc076037bb03d80ec0377603b015806f881040620118203101680465e111de02f013803e5a111d602f01680af480a404a009ce037014809f701780a404f6c07601f00df601f00d802f700f806402ff00c805c00f3c05e01f007de01f007801e7807c01e00bbc03e00f005cf017804401f3c03e011007de01f008803e680b401a0059a02d00880366804401a00b,0xa790a4b0a1d09ef09c1099309650936090708d808aa087c084e082007f207c40796076707380722070c06f606e006ca06b4069e068806720643061405e605b8058a055c052e050004d204a404760448041903ea03bc038e0378034a0334030602d802aa027d024f022201f501c9019b016e0140011300e500b7008a005c002e0000) else (if page < 2 then (0xbe8586fa141f606b02d80eff81ec0b603bfe07b035816ef2171bc8586f2141bc84a6f2119fe07903b80dff81e40ee057fe07903b819ee2161b8853ee2141b884bee2129b88447881b40d2051b78437881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04fe206f035813ff81c40de06be206d02680b7e81c40da02dfa0710368137881b40ca04de206d03580b7881b40d604df207103480a7c81c40d2049e20690328127c81c40d2065f206903380a7c81c40d2067b08506c2129b08466c2111af8576f816c09e01ffe06102f807f0817c09e01ffe06102f813f0817c0ae04fc205f02d813f081740aa04dfa05d02d8137e81840ba05bc205d02d8137c81840b2019b20550248067c81840b2055f206102c815f081640ae049e20610288047881840a2049e20510268047881840a204d,0x9b809a2098c095e0930090208ec08d608c008aa089408660838080a07f407de07c807b2079c078607580742071406e606b8068a065c062e060005d205a405760548051a04ec04be049004620434040603d803c203ac03960380036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x1fe0bf057827ffc17e0b7057df82dc15e09fff05f82ec15ffe0c105f827ffc1820bf057e082fc1760b7fa05f02f01760b2055026bec1760ab01ddd82ac13603bf605f02e016e0b2053025af81700b7059029812c036f605f02e016e0b204b00dbd817c0b805b829812c036f705b825c06fee0b705380df041620af054e082c415e0adb105782b4153620af055823ec415a0ab046d882bc15a0abeb05d82bc157760af055822eec15a0ab045d782b415608bbb05782b4157ce0b7053821f9c16e0af053db82bc14e087e705b82a414f6e0a9053821ebc1520a7043db82bc1520a7e1060828413bc20a104e82678414209f04ed0827c13a099dd050827411b3a09b04a82368413e09d04ded82ec13e09bdb05d82741377609d04d822eec13e09d04dec826412e0899904b8254113ae0b704f825f5c13e097043db827c12e087b704c825c10f6e09f04c825f3c15e09f047e782bc11e08bcd056827411b9a09d0468216b413a08d045e482a4132089810388184083020790388106040fa071020c081f40f2041bf8586fe141,0xc510c220bf30bc40b950b660b370b080ab20a830a5409fe09a8095208fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231020201d301a401750146011700e800b9008a005b002c00160000))) else (if page < 5 then (if page < 4 then (0x23c01f1a00d8b005c480261400b0107e83841830107e83e41c30107f83841830107f83e41c30107f83f41c3fe0fb07b83be020ff07d83bffc1f60db05dff83ec1d60bbfd07d836c177fe0fd07d82effc1fa0fb06dff83dc1ae0b7ff07b839c16ffe0f907b82dffc1de0cf057f7839c19e0affd076839415bfa0ed0728337f41da0eb056f483941920a9f90748394153fe0df067827ffc1be0db067ff83841be0cffd06e833413bfa0dd06a8277741aa0cd04efe83741aa0cdfd070837413bc20dd0668277f41c20dd066fe83741b609ddd06d833413bfa0dd06d8337641aa0c904cfc83641ae0c9e10688334193c20d10678327841a20cf066e8833c19a0c9ee068033c1940c6047013bb81bc0d0067832811c04eed066831411bd60db067832fac19e0cd065ed833c19a0cbd10648314113b20d106483173c1920c7043f3833c1920c7d7067832418fca0c50428117941aa0c5022ea833418a045d5064831408baa0c906282179419a0c9062ea83341920c5,0xb920b7d0b680b530b3e0b290af90ac90a990a690a390a0a09da09ab097c094d091e08ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf004f02400e001e00870027812006000f00433813c09002700780219809e048013003c010fe04e02400fc01c0087c027012007800e00427012007300e0043c01380900380070021c009c0480180038010ce04e024009c01c00866027012004c00e00432013809002400700215c09c04800b8038010ac04e024005801c0084e024004601c0084f027012001e00e0043e013009003c0060021e009804801c0030010e004c02400c001800867026012004e00c00433013009002600600215009804800a00300109e04c024003c0180084e026012001c00c0043f012007c00980433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfd40ebde06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e681372c0977e03fbd01edc80e6c40635e02fad016d580aea40534e027a5012cd806e5c02f2a015,0xa640a1b09d20989094008f708ae0872082907e00797074e070506bc0673063705ee05a5055c051304ca0481043803ef03a6036a0321030b02f502df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 6 then (0x3e01e00e003c01c00c1fc0f006401f80e0048f007003200e00600247803381900700270123f81980c803f0130091f80cc06401f0098048f806603200f004c0247f033016c07e02600db301900b6026012006de00cc05601c009802cfe06402b00fc04801678032015807002400b3301900ac0260120059900ba056012007402cfe05b02b00fc0360166402d815804801b00b3e01980a803c0130051f00c805401e0090028ce06402a009c04801466032015004c02400a33019009c0260120039c00cc04c0180098018fe07c02400fc0780087e03e012007c03c0043f012007c0398043e01200780398043f81e009003f01c0021f80f004801f00e0010f807802400f00700087f038012007e0300043f01c009003e0180021f00e004801e00c0010f007002400e00600087c03381200780270043c019c0900380138021c00ce048018009c010f806602400f004c0087803301200700260043801980900300130021fc0c804801f8090010f806402400f00480086402400e604800878032012007002400438019009003001200219c0c80480138090010cc06402400980480087e02b812007c0170043e015c09003c00b8021e00ae04801c005c010e005702400c002e0087c02b01200780160043c015809003800b0021c00ac0480180058010ce056024009c02c0086602b012004c01600432015809002400b0021fc0a804801f8050010f805402400f00280085402400e60280087002a012006001400433815009002700a0021f809003e008c021f009003c008c021f009e04801e003c010,0x11f211a91160111710ce1085103c0ff30faa0f610f180ecf0e860e3d0df40dab0d620d190cd00c870c3e0bf50bac0b630b1a0ade0aa20a590a1009c7097e093508ec08a3085a081107c8077f073606ed06a4065b061f05d6058d054404fb04b20469042003d7038e034502fc02b3026a022101d8018f0153010a00c1008500490000) else (0x5c82dc133720b7054e082e416fe80bc05c02c8148094f5052fa82e6ec16e0b3e505282179415a0a5e50548296a414a085d504e82567412a0859904a821674132095a704b821e5c112087fa07502af903a8157c81d40cbf40f2075f6073ee073de06b015f7034819f781a40cfcc047ec0b601bbe05b00dfb02f816ee816c037740aa045b205500af502c8156c815408bcc0b7f408203d8203d016c101e80efc81040730407201982039014c101c80dfa8057a8097a80f7d00afa025e404b9405a025b40520259404754032015c805400b5803c017b007802fc01a00b8a00d002c50048017a01cb78b1c0f611abff81e00e003f01c00c1f80f007001f00e0060,0x7f707d507b3079107480733071e06fc06da06b80696067406520630060e05ec05ca05a80587056605450524051004fc04db04ba04990485046404430422040103e003bf039e037d036903480327030602e502c402a30282026e025a024602330220020d01ec01cc01b9019801790159013a011c00fb00da00c200aa009200490000)))) else (if page < 10 then (if page < 8 then (0x3880bae200eb880b6e200dbb583f80fddac1f807ce046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57faa80860420018009b80c104e82681333a03d00f807803b015006bb817c0b0057829811dfc0f007783a81cc0cee2839419bc507283263c04f01f008003e01a00b4780bc05b01f00ec04001f00b58010006102e013c09a02000fdc0100071036018409e030017f1419a0c9b802000e2068030813c06002f8f017807c02000f806802d6004001840bc05c0280082c007903881840bc0580280082e008003881b00d005001871409a049fd07a8357f41ea0e5f907a8397b41d60abe50628297d41ca0c5ed0728317a41ca0c5eb072f38397641ae097f506a83176c1abc80d4066032018a084fd05e8277f417a0adbd05682770417a09dc105e82b7f417a0bbbd05d8276f41760adf905c82a6e4152099f906082e704172099c105c82a7e41720b7,0xaba0aa40a8e0a780a620a3d0a180a0009e809d009b809a009880970095809400928091008f808b9087d082607dd07940771074e06f70693062f05cb05a8054404ed0496043203db03b80396037403520330030e02ec02ca02a80293027e025c023a022501dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 9 then (0x8003f41f40ec06e55400f804401e004f006603200c2051008de010007903a01c40ce037bc02000f2071033816006fc409b01640ae0410134b009a03c01800b4054024e806ed03881bc0c802fb604800d80217e8ba20e1066827413204101ed54017807c01e004e202cf8a0bb01dde010007d03c81d80d0038fd07a83301900c504271008203fe806ed03501980c9c08d63dc0be05782a814c08e8c018409203800c8050023b80bc050027413408cb802000e206e027813406002df007403001700ae05602a414c0a40187e83541780b80590290133d58e06071037819005fc009003501980c80600085c010007103701a009a030bf02000fe07a038819c07c037eac70303501980c92c038819407803001680abf01c80de06a033019009c02e0114d80de06701f00e006e03200b75638181c40de064027f5638b83940e206f017df010007d03d01c40ca03ce204d823c05701c009804001f00d75638b83a81cc07103780bfab1c0c1c807903881a80d3d58e060e403881b40cc02ddd86afe80717037813c05fb80cd05e0274134085ea06d033019608aa081d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf8270039cb0e2e0e603372c38183900c9b60d5e0d402a6b03438330099d58e5a0ea0355540450210014004aa808a043002800da20cba0c802476b07c01e38a0ce06071418004e,0x10fc10bf108010370fe00f890f3f0ee80e9c0e6d0e070dc80db20d8f0d380cef0ccc0c8d0c750c2c0bd50b8c0b280aab0a550a0909b3095c08f808b9086207f3078f074306f706a0062f05d6057d0524050c04cd0484044803f103bf038d035b032902f702c502790247021501e301b1017f014d011b00dc009d006b004600230000) else (0x5e010007903b01c40ca038bc02000f207402b80e002f7004001c40d806802780c23006102b80dc04001900a5800fa061027813408201faf01f80c005f02d015809d7c04001f40f407403600f2f808003e81e80e805c01e43009801c0080034014004b002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492803400e006002901200225806c01e00c005a0240065e010007903a01a00b003888014004001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d2e03700c005e02a013003ae008003881b80d80680185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c00888014006002000880380191802c00e004001900a00223005801c008003201600a4400a00300100044018008c505e028013a09a042fc83d81ca0d806482e3d01b80d806a8310129b80bc05002741340948003841bc0dc06c0342020fc07c03c01c00c08083f81f00f00700302020fe07e03e01e00c0e0060028413c0980487803001620ae0540243a01700a90530290111ec0ee074039c18c0a6f006002c41580a80487803001620ae0560243a01a00c90630310111f40de06e036c19409aff07d03d81dc0de05f7e83e81e80ec06e02f3801b20d606a0320131bc0be04f826812c08e9601b006002d0150033a01b00d00648310111d00d8068032418c088c804c02401120860424001fe0f6077037817de00e00688330190090f006883381980c80487602f01600ad0520233b01780ad0550290119e00ed07503901980acd80608274132088,0x140713b01359130212ab125411fd11a6114f10f810a1104a0ff30f9c0f450eee0e970e400de90d920d3b0ce40c8d0c360bdf0b880b310ada0a830a2c09d5097e092708d00887083e07f507ac0762071806ce0684063b05f205a90560051704ce0485043c03f303aa0361031802ce0285023c01f301a90160011700ce0085003c0000))) else (if page < 12 then (if page < 11 then (0x44009e049018008003201100744009e04501800b4040011002fc835419a0c904ec400a004f01800b4040011005f02357804f811abc0e7da8e07da8d5e07203501980c9ac40b405602a4001840bc05c02800c00400110070033811abc0fe05f02a013e3c05b02780f807602000f803b811abc0c205f02a013f841bc0dc0678324140099e046af03c81840b40598f01840b603e01d808003e0168003841bc0d8068030013c0980487e83841bc0d80680282fc08003f81cc0bc03eba60a80145fb05700bb2f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce02765c05d00eb1a02d806d8d015c02ed0c0c80246b106b03500ac054db20e006d01800b5a1c19c0cc0270133811abc23006102d00dc0400190044001fa0f406d82ec13b1e030815c07c037010007c0351802c015406e02000f8067811abc0b405602a702357835c0b4054e105e0274134094046710182041be02000fa06c03081540792e02780f806002f015009af808003e81d00e206b01dcb007803001680a80220058f013c08203700f80680334103d01b80d806b02500aa8207403601a00ca0440125800fe071030816009e020e805c02c01520a4043de010007903981a0071ca0cd05e02b415408ce203fc1f40f9077037b9c1920b705482901116e0b00548290132087ee05f02bc1540a90477f83f41f20e805bfe835414009d04d7502e815c0ab0457202b01500a504271019e04f8f017807c037010007c034019,0x10fb109710330ff70f930f6e0f490f310ee50eb30e360dea0d860d3a0ce40c980c340bc30b7a0b300b0b0ae60ac10a9c0a770a520a2d0a0809e309be09990974094f091008d10892081f07d50771071a06db069c0653063005d90582052b04d4047d042603cf0378032f02e5029c0252020901c00177013b00ff00c3008700640000) else (0x3e41c209d04c8222000fd072833413bc0c0477e08f02ec16e08003f81c409e03b01b808003f8008003881b80d805002080f80780380185f02580bb04001f40e203b01800b40371e02b813c07c02000f806401d2c03881ac07603001680936c17c0bc05d82c815403adc060827413208cd6206102f815009fd00dda07f037819005f7e04001fc0e206702f00f806fac41e0070aa81c402080bc05a01f00ccb007803001680a80120059701c40d603e01d80c005e026d6206a03301935881fc0be05400ff57358eb1011eb1009d8010007103081700b604f01071026c06702b80e005e016eac70303e81c40da066be02000fa06c02a8134079c403f81f40417c04001f40e205b02680eebf02400215c030017c0ba05402600735883800c17004001c40dc06702480c0023abc1c007f02f815009f55022005002480c005a02000f8047e41ca0cd06482b7811abc0fe05f02a007f811abc0fe06102f8152e008003e81c40ca05002480c3ab1c0c2e008003e81c40dc06402480c0023d58e0607f03881bc0c955003201100500271b17441d80bb01700b0051ac0cba1c502601231a03b017602e01600a3b51abc0e206f032013ee008003e81c40dc04d0180047341920a404e826410bda8d5e07d03881b40cd9701d80a901d00b80596004001840aa05002680800337004001fc0e206b02680c002355022004f02680c0040019008f0833c1760af04f82772e03e417c09601d00d805c028e7c6edbb056828013a094045df810007f03701ac0bc03b01bd54027804401e004aa8110028013c08a0300100044019da8d5e06a03301933019006a0330190098048aa8110027813408a0300148080022004e806ed03f81bc0c804fd5e0e003001680ac054,0x13ce13921355133d12a5121b119d113910e2108c105010110fc50f610f3c0ee30e8c0e280df60db70d9f0d870d6f0d0b0cb40c680c110be10b8a0b650b0e0ae90a850a3909c6098a093e08f2088e080107b50776071d06de0692064605e20599054d0501049d043903d3038a0324030c02c3025f022001ad016e01180098004c0000)) else (if page < 13 then (0x1ac0cba1c502af14180051007c600b00380100064028007f405e02dc1640ad0548252aa071023c02f015808003e0048c01e40aa037010007c033f00e006c83201319701740ae05600af58197438a0d5d6205f02a013c03f7004001c40dc06502280c2c008003081540a0045010702357858010007d030814009e02000ce3405b02b808203fe806af0bf02000fe07d03701900bc05401f63605b02b80fe04101ff6a35781fc0e206f0326af07f01c40de064027f102680f005a0290100064023d58e060e607201980c9d00d806803280f0070032010006402c005e046af0b002000c205e0280134040019a082000e206e0248114060020008803a8208003881b80c205e0268114060020e205e023008003c818404001900444009e04901800a404001f008f101e80cc06403141780b804cd54088013c092030016808002355022005002780b4052020008cb80e206701f00dc06002f01550417607d038810407602d00ad54088013c08a030010004401f10027812406001f00c80465007102480e0052024008d800fa071030815c09a020b802000e206702800bc0537c03f81f40e807103580f38811e020807c0340190075040f205501e00c804801988014005a02000880380117c04001f40d806102d80ee3c05e02080dc03e0190075c00f2071036013c082029f6077039c19e0c905b82a6f807d03d01c40c204df405e02c8152099042eaf07001fc0be05400ffc835c1760b704f80db811abc0c205f02a007f2418a0c104e826412d0007f83e41ca0b7054fc83941520a60446682ec13e09d04cf3f07f03f00fc07cfd07283341920a9e7e0fe07801f80e1d041e00900380042e9027012001c0085d204f024003c010ba4098048006002155413c09800f0063841b60bb04e8266d3833015c04c01773f07e03c00f8070,0x14bd148b145b140413ae134812f112b512761244120511ae115710d71098100b0fbf0f730f270ec50e790df00d700cf20c740c030b9f0b3b0ad50a6f0a0b09a7094108ea0893083c07e5078e073706e00689063205db0584052e04e4049b044f040603ba0371032702eb02af0270023401f501b60177013800f900ba007e003f0000) else (0x76a35781c80e206d03300b7880fa05782b41350007103701a009a03801800a404c024e506282f01600ad0557e836c1820bb04e8266000e206e034014007003001480980490007e83941b80c505e70307801c35885801f008003081780b405001071409a005e0607203501980c9920c505c02c015a0a90534400a004d01800b404001100772035018a0c104e8268132096042460092037010007c032014eac7030e285c010007f03881a009a030e806082dc15e0a90525c0100079038813c092030017f1017e0afd6065d0e283978a0f007281c0098048a003000c204101f00ec070030ed46af2aa04b80e406402780f807603001780128208003081540a003c01c00c8048020b002000c205e02a8140041ac41f006102d01640a9c407f82ff1a037819e0be04f825805c01cd6065d0e2858010006102f016009e020ff07e03e81f00f6070037819e0c005f7141aa0c1056028013a090c680b604f010407f8d015c09e02080fee80240021740130018ed45a702d01580a95541fc0e003f0182e8027803d74013801cfe07e03e4180011ba05a70115d22d4808ad4827804401eba45a704f008803db20d505e02e01640a4ff07083781aa0c10506b1039c001c40dc05002680f006002d0120032e008003c81c40dc05001800a63c05e01f008003e013b002000c205c02c013c041c08d5e05f02a013c03f1e01f008003e0130075f010007d03a01c40d603c015eb032e87141980c8d6065d0e2819758197438a071028813f5707141cbac0cba1c5002fd02f81760aa04d00eb58197438a085c6c5f905b02b808203fba05b02b808203f8801c40a0029010006402200e,0x12d7127e124111c4117b113210b5106b10460fd30fb00f710f1b0eb70e470df00d700d270cc30ca00c6e0c240bc00b260aa80a510a0509e2097c08fc087f082807e907aa07850760072106e206bd0698065c0637061205e005a10558050f04f7047a041603cc0375032902df027b023c020a01be01990167011e00ec00a000640000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x65e05d02b008203ded4741357e5d0e283800d406603065d0e283e00e206a03481980996a0aaa0900090042000fa074035814006002d010004401c00caa8110042014009e04501800b4040019008d540a703380dc05e028013c01c00d004eb103c81c40c806102a013c0920300107102fc11e03f81c40bc027010007efc08003f81c40ae04f01f00defc08003f81e40b604f01d80dec007903881840b605802800838817e08f02000fe05b010007ef807d03a01c40c204d020c001fe0fd072035019e0bebc02000fe07902c015406fc404001e40ca04101800a62005002080a40320110064001fc0e106a831414009ee2047804001f00c8038017aa0c505d828013e09dd5e0fc03881b40cc02de204b80e206b01780a79f83f81f007e03c73f07c03c00f0070d5e0e00398182000e106f03601a009d9701fc09e03e01800bc05400e9401e409203001480900230007903b01840bc050010006402ddac3880fe07e008358197438a0710308146f012804001e40ce03701800a78817808c02000f20680308080033c407d02f015e09d045e5d0e283f81980c804201c40dfc50728270038005fd07d03941b80cd05e5f80fe079038817809e03e01bf802b812007000f803c0095541f80e003e0182e8030414201c00c555064027809001eaf04f823c1099e09f04782132415208a044f283341920b80548274115dc0be05782b415208e04257e2aa804b3c15e08f04245021810997c182041bc01f40f207102c0124083ac438a0f9030817c0a9ac42fc0d404001fc0f206e03201780a803e8003fc1ec0ee06b035017d1002800bc0520200088038011c408f01840b601f00cdfa2e882b0150025e204d80d206701f00e002dabc1c006a03301900c17804001e40e6068020e5c059810407e02f,0x1453141413ef13a3133d12fe127411e7116710e7107610120fae0f4a0ee60e8f0e380de10d8a0d330cdc0c850c3c0bf00ba60b670b280af60aac0a4809f10981094208f60892082107d70771073406eb0687063105f205b305740545051604e70491043b041603e703c503a0034902fd0270021901b5016b012c00d50089003f0000) else (if page < 16 then (0x7f83bc1c80cfef072033c15fbe0d4067827f681ac0d4ea0730393fc1f20f4074036016fc40a083e41ec0f401800a4040019008f100676004001e40c20550280134041c407b02f8152096043fe83e81e80ec07082f3b5169c0c205a02c8066000ff07d03b81a80cf05f6ec009fe83e81e80dc06682f015bc409d01740b603e0156362e882bc14e04101ceb10bc02000fa07903401740b4038be02000fa07a03c813407910028013406002d010004400fc401ef101f40f605e02b415209f04e8213880af05682a7701780bb056827412808be046af0b002000fe06102801340400198003c81d80e203d01800a404df20e505e02e01640ad04a7101600af054f102820fc07c03301200710320130021f80f807002040e2041fe07c02400f00710378190021ac43880fe07e03e01e110027813406002d010004401dc80cf06082ec15e0ad0427101fe0fa072033c19a0a004e8232000ff07e83941b80bbff07e83d01d80dc05e02effc1f00ef0678300173fe0d406782dc14009f0425c010007903881b809e0490187f83bc19e031ff07e83d01d80c105def033c17c0b704f8268114084ba00d406782f814008400f00737683e01e00e004081079f83f01f00f004081070415a0a9020e5e05d02d812003300878038019c0cc048014409dc507282f01700b005682a781197438a05a02b6370e283039418a0bc05802b4119ac42f00f804001d00e206a03200df5785c01f008003881b80da04d01800a7b51abc1e0070d621c40a081f40f20710327283141780b805902532e87141ca055dc05e02ec13a094046022f2e87141ca0ce0276af0b003f810006102c014009e0450105c0100071032813c08a030e805802a414c088,0x13831354132512f612d412b2126911eb11d51171112710de1092103b10230fcd0f830f370ec40e6d0e090df30d820d520cfc0c7c0c190bc30b930b150acc0a690a1d09b9096308f208a80852080907b3074f072006d70674060e05c20576054704fb04a5044e040f03ea03a1032e02ae027c022301da01a8015201130093003c0000) else (0x38a0ff07e838409dc5040813b7687141fe0fc07c03b01d00cf0660320102041dda0fe0780380102041e7e0fe07c03c0102041cb80ba04f010407fac42fc17807f03c01c008003c819007c037cb85f805782ac08203dcc064030409804802080b0051c80e106a034419e0c504265d0e2835419c04ed6206102f815003fda8198071036819805bc409704780f6030017808003e00ed6207903881a80d3ac4ba0555dd06d030413a09904476a3579740aabc409d01f40d603e00d002efc08003f81cc0c203e00fc801a80cc06401100400140060026a83041640b1052010758197438a12f04001c40dc06801c00c0052024d60170066032010007903881b809e030016e5d0e283f81f00f0072835019c08001f00c3a01bb4aa812e037019007c03b01800bc01c004d6217806282000fe079035015408a038d6213605b01680b204501f00e006e032d5e17807e02000f206a03401980b004501c554027807c01e004d625d22aa82400217e41fc0ae03881bc0c9ac41fc0710378193a01bb42f008003c81d80d406102480e3801b80cc06002f01760ac04e826c1300940480213880ff07e83e71b17441c80cf05f023810802e01600a2aa03901bc0d4068033c18a0af042013aaa03b81c80de06a034019e0c5047021009dfe0fa07b03901a80cf05f71013e09d04cf101f20e10600047880e104e8267b81c80de06a034019e0c9047013bb81c80c105f02bc15208e0424001fe0f906a033c1760affd076839815bc80cf05f02bc1540a604272033c17c0af055029813fc0cba055503501980c9c20dd06b0277701ac0bb0500274119c407f83e41c3c4070827c13bf20da06c8267841a80be05d827c13a08ed5e07203501980c80220050018009fe0e106f8353fc1de0e4057ea033c17c0a004f8274109c20df06a033fab81cbfc1be0d4067ff837c1a809f,0x151614d914b6141c13d01384134512b8126c120911b31174113510e91078103910140fcb0f990f420eeb0e7b0e320d980d0b0c7e0be40b640ae40a570a1809d9098d094e08ce082a07fa077a06fa066d061705e705aa057a050a04a70450042103cb0375032902fa02b102810251022201cc0159012a00fb00a50076005e002f0000))) else (if page < 19 then (if page < 18 then (0xbc02000f206802a8114071fe0d4060827c13a08e0425550e283f81980c803f6b032e030415e04101f80b003f820af04280ff8a0d5042e5d066032018a055022f6b0e283b81a80c105f02ec0fc07c8003fc1dc0e406f035017c0bbc103f810407f7808c02000f20760248114040019fd07203841a80cf0628304140084fd07083501a00c105e027758197438a07203501980b4056e205e01fa0e406e0334100079038819ee016e04001f80e206c03501a00cc0300174001e40ec07403881b80d005001c00c3fc1fa0f4073033417609dff07e839419a0bb04eef03501820be04f826411c084e283a816e0af053822b8a0fe070033019007e0306b00e283940abd58e0617807f83dc1c80b704001e40e206601c63407f83501820b604e821008203fce066030409c04cbf02000fe06b02f013c07c03bd6065d0e283f81e00ce037e700f7b51cfc1e0070ed61c507703501820bc05d82740fc07c8003f41b80d1066831414009dd6065d0e283f819c05f00fdfa2e8830408202c0146362fc83041760a604b00da000e106082ec16e0b004edf80608104058028ba40c105082400380180087102f012804001e40e202900bde01000790398160071c08d5e0e002f815003fabc1fc05f02a013c03f55008a01700500279f83f01e00c1040810758197438a0cf05f028013e09d8c00dc04001f00c8050011abc2f012807e03e010007c035019006e030014fc82e409dc40bc04a01000790388160052024ed455504800438817808c02000f20610128080033b00c905c026412c094043f0235781f40c205d02b7101dc0de068033c18c08edc06682f017609d04a022f5807141980c8002e5d0e28330190065d6207f02f815009fc08d860e002f813c03ffe0e4067830415e0ad0427141fc0f006603200fc070e283c01c00cc06401c00c1c08d5e16004001840b8050022808003f980c804801c40c2051,0x159c154514ef14a3143d140e13eb139f132c12c81299122811b8116210fc107e0ff30f760f200ed70e740e2a0dd30da10d070c940c580bf40b9b0b860b540ad40a700a1709cb0972091b08dc0883081f07d50789073d06fe06b2064c05f5055b053904c80496042503cf0383032c02d602970258021901cd0177012000c900490000) else (0x35885c010007903881b809e04d0187083241520a004c8253681a80c9050026410fac0cba1c508003841bc0cf0500266fc87141e00c005d02d810007d03c81c008203e01800befc07f03c81c40dc05e02080df7018a0bc050027410bac428207d03c81700b0041f606082ec16e0a601b7030be03f010007903601980c803c01df030be03f010007903901b00cc06401df101d00e406c03501a00cc064831bb5871026c0fe07c00f804c016b802000e206c0338184060011dda0f807803800e0059024ff83f41e80e105d82779418a0bc05d02b815a08c0454e817406d03580f807803b019555066027809801ee506282dc1600af054d550660320098048aaa0cc04c013003197438a0cc06400178808003c81c40820300148080011c40568204082011e204001fe0e4067827efc17403880f0054020408202f008f10082031008f101fe0f905802b415209de205041e00cc0380130040010a0833c100071030814009e04d02280c0040011ff07203501a00cf064823809d7e04001fc0f207103080dc05e01f8003e81d00e206c03401700a003c0185fa2e8955038814105781c407002c01000640157e01500980480027841b40d9064f101fa0ed07582f8135ac4cba0f8078033019008003e81b80b004f02280e0060029dda0fc0780380102041cba1c506603200d40668103f8106000fd07a03b01c209daa811007c033019007802780c005a020008803aaa044009e04d01800b40400110027e03301900c503e015408b748aaa0e00480180021da8d605550e28397579740aaa0e003076a2e815541c0060bf214006002e816c08002080c38a17007c03301900a804001c409e04101800a33c1920b7053026411c087e281380930007f83901a80cf06082efb598d41fe0ee06f030408203dba055507c03800f0060ed46af0b802000e206e028012408a030016f141fe0fd078039019e0c105782131b02d815c09e02080ffb51abcba455504c00638a09f0276b12e9155413801cc104e826411e084,0x16da1667161e15d5156214ae144a140113a8135f12df125f11ee1188112410cb1082101f0fbb0f7c0f330ef40eb50e760e050dc80d7e0d0b0cdb0c840c200b880b250ab40a37099d095e092f08e5082407d8078c076a07200686061305bd0571053204f304b4044e03b60360033d02e60280023401a7013600ea009e007b003c0000)) else (if page < 20 then (0xba05550e203e01ca0e103f01f00f0012ed46af0e205040fa06402d015007c038017808003e01ad5e14107c02000f2071030812407003701800838814104001e40e204901000675885e025c0b704001e40e206102d015807c03b01c00dc06002fed61c407283840fc07ced46af0e2050410007c03c81c80e206a032015809c030017808003e01ae046af0e2050410007902d0104033c4030813c082030017807e7406b02d80f807803b017806aaa071010007903881a80cc05a02b0150082030014eaf2e815541e0070e202000e204f02080c005e01fe7e17807e83c01c80cf06002ec10007903801840aa04101bf403811abc38808003c81840b0054024810406002f00ff1010007103701b00920410187c83c01d40e6070032018a0c105c0104061bb41e00e5070031416e081020ff03e01e00e00408107ab1c0caa812e037019007c03001780a403e004cba1c50a0838013c08003881b809e04101f00c005e01fe282f81780bb05b82a8135abc1fc0f0066032018008003881840bc04f026011408203e01865d0e285041e00e004001c40c204f02080f806002f00fe5d0e285041fc0f807203801a8080038813c07c0300106b00b803e01980c804001c40dc04f026011406002dd5e17007f033019008003f01c409e04501800b72e87142820e0066032010007102780c0041d58e0665d0b8033019008003e81c40c804f018756381955028207102280f807803b01800bc05a01f8003881b80c204d02080f807002deac7032aa04b80dc06401f00c005e02d00f80135887142820ff07083501a00c105001e409c041d6065d0e285c01f80f804001c40dc04f018703358197438a17e0b803f81f0080038813c07c030ed66b032e87142e00fc07c02000e206e02780c3fc1fa0e4070835019e0beed465d0e283f81f00f007003041000790278104060019e2837c1a80be05e02ec1700b7d6216004001840b005002781140418008003c81c40dc04f0248104060019d6265d066032010007903881b80c205e027811406002000ce5d0e283e01aa080038818409e030010006758997438a17e0b003801a808003f81e40dc06402f00f8041f20f0072838418a0c102080c32e87141fc0e50708300152080038810407c030e7e17c07e03e01e008003d01c00b803ccba1c5078039418004101f00c00530007f83e41ca0c505bff835019e0bb050027c1099701740b602080fef81760b2057827411603acb80ba057010407f8d815c0ac04f010407e02caa8141042017809e04502080dc03e019e806ed2aa04b80dc06402780f8076030017801358974438a1700970304100071037010407c03b01800bc01d97438a0f007001c00be01fcba1c5070017c09e01fcba1c50b003800e205e02a81072e87141e00e5060010407803801800a72e87142e00f00728300082030014c001fe0e406a033c1760b782021,0x208820081f541eba1e561d881d3c1c541be11b8a1b261a7f1a4019dc191b186718031779171316ca1630157c1525145713a312ef124811ae112110870fe00f700ed60e3c0daf0d080c6e0c180b640b000a8d0a10094f08c20801079e07040684061105c70571053204dc049d044403c4032a0269021001c4015e00de006b00140000) else (0x1fc0f906002ec16e0a404a00479f9ac0cba1c507f03c018008003f010407c02f0086362fc84b81a80c105d81b807c03001780a403e00ecba1c5042813009174813c02f011004802200f0027f03f01e00c00408104023c506a82400980480085c0100079038819c0a004f0185550e28394098048d601c50a003fc1c20ba04f020008203c01c00c3b59cfc3880e104081079f15579f169fa09abc1e0070bf45d10e205041e00e006002bc100079030816808203000cf141f00e005c0280132085ed66b032e87142020fd07c03c01c20c0050026410004101f00f0061fe0cf05b827c1340990426f03501820af04f8264109c506a82e01500a004c82435883f01e0081020eb12e91554130018d5e0fe06002fc0c205f02781073c18a0b705802bc15209fba21c506082f816e0af04001c409a0410140044019da8aaa0f00384001fe0e406f035016e0afba455507802400e0010d621c407c8180041bb43880f90408104023bb438817e0bc04b81fc0e004802000f207103000f807003001780435885041f80790308104076037d5e1c40be05e01fc0fc03c81c40d406603081500833a035816c07c03c01d80b4035dace046af0bf05e02c00fe07e830017808003c81840a803e01d80e006e020c6c5d10e200b8058028ed46af09601c80e206a03300f006002d0064b00e206b01d80c005a00cff06782f815e0aa0530212e815541fc0f803f01e2c007103081780b8041008fe83601aa0cd0648253f41e80da06a8334192099bf05e02c00fe07e830017808003f81e40c205701f00e006e020ba0555005c881071b174438814106602b81580a802080c3681a80c905b8264128088cbe16007002000bc0500278107b585f01f80f804001e80b803ccba1c5067032009dc506f033c1760b7056827c134084ed66b032e97e8ba21c50a083f01f00ac0540200078030d6065d0e28580100079030817809e04c0104b809e03e01800bc04797438a0fe02f813c03fc40388104063740aaa073d6216004001e40e206102f0134041c40b804e810007103581a007c03000d6b10e205e025811807002000f207101800b4040019d5e1c407001e40e205a02080c005a019ed46af0e202000fe07102080c005e014d5e1c407001e40e205a02080c005e019,0x19bd195a18b3180c17cd1767171116c716631624158a153e1526150e14dc141b13c412e91293123d11e611a71168110210ac10050fd30f7c0f300ef10ea50dca0d640cbd0c590b640b180a8b0a3409de0992093b08f2089c07d007ab0796071606c0065a05f405b505440490040303b9036d033d031802a502270180010000800000)))) else (if page < 24 then (if page < 22 then (0x716358197438b7e0158041018e34057010406397c38a041e0617e0be05e01c807f03e81e40e406402f015008203e0096b12fd04401980c8056027009e0410180044009978bf25d008003841820b004f010407fc507203781a80d006782ec16e0af04e8212e803841a80cf042010407e03baa814105d02d80a004f022810407c03b01b80c00237e438a10007f83b81a80c102080fc03ffe0d406082bc13e09d0425d0060823c10801c00c6b10b00314182080030815009e04d0100046aa04400a004d01800a40400110075f80e284401c00c10280104060029008803ae815502820c1028011407c030016808003e0118f04001c20d006482740b603e01d808003e016e204781c20a803c8104050010ed45a70e2050410007f03080e004802000fea833417809d04d0233b5169c38817e08f02000fe054010007fb51abc38814104001f40cc030016fb03781ae0cf06482dc133fa0d806a82f01700b205602a013a099d6265d0e283f818008002080f806002f00ff6b32e87141fc0c0040010407c030017808803e0120070012f008003c81940b0045020eb132f17e4aa812e08003fc1dc0e406f01b80c803e01800bc01c004d625d00e2838018209e0400134082030008ea033c17c09f04e8264109c507283800c004c02471410004f024810407c030014804401dc08d5e16007002000f2054026811404001f00cea033c17c0bb04f827412c084e0465d0e285801c00800278080033c507c03801a80c105e02b814009f04e826408203fd605d00e284401bc0c0057027409e04c02080fc06002f0160047f41a80cf064827c13a09904270235797402820e006002f013e09d04001e409e04502080f80600110076b032e83f41a80cc04f8274133c08d5e5d02aa05041c00c104e815009a03e018008003e011007714280080027810407c038018702358197438a16004001e40c204f0107101e80e505e02a4129c407a029013a099ed46af0e203f81f008003c0190082030017eb10bc04a016e08003c81a806e030014eb10e204781c20ac02080b00217483880fe07002000f204101800bc05a0250084100eeb007280e805c02c0144001fe0fd07283141779701fe0d4067830413c084027010407fc00df06a833813dac0cba1c50b803f01f00f006002000be03000fde025c07d03c81c40ce03e01c00c005e00ecba1c50b803fc1aa0bb04001c409e030f00728104074031008eb106001fc0e206402f014008203e0186b032e87141dc0e4070823809d55038a13609704a023c0c105d81b808203e01c00c005e01f008003b58833c18007f038814009e04502080c005fac418007f03701900a804f02080f006e030,0x1e431e111ddf1dad1d881cc71c2d1bad1b221abc1a151995193f18f3186617f3176616cc163415d0154314fa147a140713b1133412a711e6118f10b410270fd10f870f090e6f0e0c0d990cf40c260bc30adb0a7509a7094308c30879083c07af072f06c9062f061b05cf0585050504c9042f03a4032402db025b01f5011a008d0000) else (if page < 23 then (0x2000ff07703901bc0bb05bff835018209f04c823810900070835019e0c905002778817e03f81e40e206b01f5800fa071030817809a0209601c409a03c016809002340040010407c03c0180066f808003e81e40be05b01df6b0e203fc1fa0ad018808358871028207d03881340838a0bc05d028013c09d042f5032416e0a905302901114003c818408203e01e00c2000f204901800a4040019a003000fa07102080e0061fe0d705f02dc16409901b50018004101f00f006e030a003000fe04101e00e0061100278124082029008803b8817803c81c40b0041014f101c0080038818005e01fa0030010007f02080f006f40060010407c03c01c00c2800c0040010407c03c01c50018008002080f0070030a0020008203e01e00e0061c20c1057827c13a084ed60c1057010407e010d806482a413a09904b60826408203f01d80431b02b813c09c02080ff1a83f81ca0ba02080fff81ca0ba05b010407f55438a0e006603200c1fc0e505d027808203fe506482dc1520a604467832416e0af04c821ff01980c8056010407b980c805d027008203df006603200a204f008dd006082dc11c01e00c4a00f207101800a40478d81740ae04f010407f0007f83f41f20e5070de00fe079030815406ff80cc064027008203de283d81760b705782a7f815c09e02080fc021fa0cd06082b413a041a0030010004101f00c32e871419c04e02676a2e88710082031e203fc1fa0e5070df905d02b808203ff9070830013e09dba05b027808203fc105b82bc15208ebf40ac05401040638a0c105882bc14be00ae05601040634005d820008203bbf00c102080c6fc02a0082031e20500082030,0x12fa12a3124d11f6119f114810f1109a10430fea0f910f3b0ee50e8e0e380de10d8b0d340cdd0c860c2f0bd80b810b2a0ad30a7c0a2509dc0990094708fe08b20866081d07d10788073f06f606ad0664061b05cf0585053904ef04a5045c041203c90380033602f702b8027b023c020001c401880149010d00d10094006200300000) else (0x2000e206c02780f806002f0130046000e206e028013407802d01200470010007902b810407c03c01b8067681a80cf053027c13a09904402130010007f03b01b80bc04101f00c30010004f02080f807803800f804fc81840bc058028010407c03c0184001c40dc050026810407c038016e001f40c205e028013408203e01c6002000e206e0278134082038016f903881b00c205002080f8078029c004001840bc05c028010407c030ed60fc07c01b00b804101f00c3880ee06a034019e09f04e82138a0ff06a03041760b704f80daaa071015a04101d80bc052011d6065d0e284001c20d404c813b5887102820ff0780384100041ff07203501a00cf066823809dac43880f007081e40e2041016c001c20d0067831413a099027c001f20e106a033c18a09d04cfc83b815e0ad054827411c084cc06402b815009e02080fc051fe0cf05d82bc14c09f04b00efbc182080038813408202d008e5d0e283501980c803e013807f00071037013405a020008803b581978ba20c104700e805c02cff07b83901760b7057823806fc80df06a031418209d04c82138a0cc06403041760b704e82678a0d406082ec16e0a004e8267811abc38811e030815003e00ee2030010007902c010404e019f207103080f406e02900f8067c81c40dc06102f0124060020aa81c40a080c005e02000f8012e208003c81a00b004101f00c2000e206802680f005a029008fd03c81c409a04502080f8053ac438811e030815003e01a00b6001b008203b01c00bc05a024ba01c40a0838408202f008eb10e283000fe07102080bf5883fc1e00e50708204083c507e833c15e0ad0548266fc05001800ac05402000837e03f81e40c205b01d80dffc1fa0e407083501820afcbe160038818409e04100fe5c09b02e816c076020805ae007903881ac09e04d0185f80fe07102d813c08203bdda1c407c03c01ca081020ff83841a80d0064830413bc507f833c15e09f04e8266f008003e81e40ec071014f141bc0c105e02ec13e09d8003fc1dc0de06a02ec16f8d01d80c105d82b414802efa07281f00c004c02400eb8a0fe070033019009e02ff141a80c105d82dc13a099,0x188e181e17ae173e16ce165e15ee157f150f149f142f13c0135012ea1286122211bc115610f0108d10270fc30f5f0efc0e990e360dd30d6d0d0a0ca40c410bde0b7a0b160ab00a4c09ea0988092208be085b07f90793073006d7067e062505ce0575051e04c8046f041603bf0368030f02b90262020b01b4015d010400ae00570000))) else (if page < 26 then (if page < 25 then (0x55406002000dc050027811408203e01780471b07141fe0fd072035019e0ae04f027408203fba00cf060027810004f022810406002f008fe83681920bc05b82c815209904a022b5787101c007903881840a004101800bc0337e8ba21c407f83f419e0bc04a00b00515503880e006002b810204101780475787102fc17807002000fe07903881800b405601f00e2fd17441e80bc05b82c812802c0147101fa0cd0568277811abc38814104001e40e20610280104033c40b004e810006102d814007c02a010788107b51ac0cba1c50a703380dc05e028013c01c00bd605d12aa04b81c00c1037018008203e01800bc01d55023c05e02780ec06e02000f801358197438a0e106782f813e09ded411e02f015009e04101f00ec03e0100027141c80de06a034019e0af04e82100fe04101f8043ab1c0c2820ff07703901bc0be05b81f40f207103300f0071d58d6217c08003fc1c80de05f01f40f2071035811408203cd621c40a081e40e206a03301840a804801800b805a004eac7030b803301900ac04001f40e206e028013c061740aa81c408f0470230110070827407c03801800475785801f00e006782000e206f033019009e049010702357955023c05402780f804001f00c8038009c0c38817e0bc04b81fc08003c81c407c038017ff83e01c80d4062830417c0af04e8264108041d5e17007c033019008003881b80a004f02080a75785801fc0f807802000e0061028013408a020d620fe03c81c40c806102a014009a0300148082580c905b82a414c08803881ac076030016f5638185c01c807d03c81c40d406602780c358197438a14104001c40dc06102f00c004180080038813c09a04502080f805e020008e5d0b8033019008003c81c40dc04f02280c32e85c01980c804001e40e206e032013c06155028206e02f00f806002f010007c009abc3880f804e82000f2070020807c033ac42fc0d404001fc0f206402a013c07dac42fc0d404001fc0f206402a00bc03fac0cba1c50b802000f207102780bc05b97438a17004282000f2071037013c0617e8ba21c409603b81600af05301340610007f83901c20d4067831414009d0427f83f41f20f0067831413e09d04c8242000e4070835019e0c504e826410804fe046af06001e40c204f026810407c03ced614006081c409c04101f00f0070011ee06f03701a00cf06682ec13e09d0277030a081e40e206a032010406e029ba21c407002a00f20710350180083c407f83901c20d0067832411c084d6212e078019007603701800bc01ddac38a0ff06a03041760b703f01f358197438a0e1067827c13a0990426f035019e0ae050027c10804101ff6b07f83b81c80de06a030417c07cf206102f014009204101f00f0061fe0fd07083501980c506082f013bfa0e106f03501980c506082f013b55038812808c00c005202000c802ba01c08d5e1c40be05e00fa079030eb10b802000f2071037014006002d,0x213f20b220181f8b1f0e1e811e011d8e1cda1c671c2a1b9d1b1f1b0a1a7019c9195618f0186317be16fd163c158814e1143a139312f9125f11c8112e10940ffa0f6f0ee20e550dcb0d3e0cb10c310bb10b310ab10a3109b1093108b3083607b8073806b8063b05c8055504e4047103fe038b031b02a8023901c9015900e600730000) else (0xed66af0be05e01f80f804001fc0e00610228107f41c20de06a033c18a0c105e0277a01c08d5e0d703f81ec0cc06402a7f83f41f20ec05df5638199782e010007e83901c20ba05b02bc10007903901c40a004f0228104061ac41f80e406002000f20500228104061d58e0665d0e285c01fe0fd07c039019e0be05b82bc100071028013c061d58e0617004001c40d00500278114061c507f83e81c80c005f02f01760b70578104075ac4c6c14107e83e41e80c005e02000fe0610278114082011d621c40b8058026c0ff07c83d010007103701840be05001f00e0060020d621c40b805802740ff07e83e01e808003881b80c205001f00c0041ac42f014107f83e01ea0e4070033c1800be05d82dc10004101d80df5887101fe0f907a030010005e0280104061d58e0617807f83e01e00ee07203801bc0c005f02ec16e08003a01c4070037e0617e0b802000fe071030814009e03e01d80dc061ac438817e0bc03f81c80e104001c407c03801065e2fc87141c80de06a034019e0af04e821008203f00fe5c2aa07141800ba05b010407c03000f8047b81c20d4068033c17c09f04e82139f83f81d80e106002740fc078008d540a082e816c071027811408203e01d80dc023c507e835019e0be05d82bc1580ab04f8274120084a0833c1000610278124060019008ff836c17c0bb059027407597038a0c004f827413208402080fefc1740aaa1410540260082030008f142200c004001c409a04101c00b4023978bf20e4067830015e09d04c821008203f01d00db811abc28208003f81b80c205e02800f804155022005002781140600200088022580e4070833c19a0c905f02ec16e0af054829813a04e01e00ec06002dd5e1c407c0274102070020d550e20380102070020fa039019e0be05d82e016e0b205782b413bda8d5e5a70e2058023c11804001840a002000f80675787102820800308140082023aa812c08801c409a03b01800b4040011eac7030b8039010007903881b00a004f0187101fe0fd07203341920af05482741335503880710308124082029008f563819550258128038819807803b01c00c005a02901275638185f02f00ff07e03e01dc0e006002f81000790388104076037d5e1c40bf05e023c0e004001fc0f207103000f807002000fff83e01ec0f007703901c00de06002f81760b7e061c40bf05e02e008003f81e40e407102800f8070030e406782f81760b705782b413a084e046af0e205f82c011e04001fc0c2050010007f5715503880ce04e818408202d008f101fe0e406e033415e0a904f8274115bb4d5e17e0bc05801fc0fd070030017808003c81c00c204101f00ec06fc4077033c19a0c90578274133fa0eb05f02ec1640aa04d5fa2e887102820af03a0154070005bf45d10e2036819209904b02501000790388104061c20d405d82dc13a099ed46af2e8155038a0c004f02600dc054028010407c02f0088013fc19e0c505d828013e09dd605540e283fc1c20c0057027c13a099040010405e011ff07e838419e0c504f827409fc507f03841800ae04f8274133c407f83f41c209de28380180080038818008203e01800bc0238d8bf21c507f83901c00c0057027c08203f,0x2434239a232a22b7227b217920f920111f911ef91e381d501c751b9a1b0d1a18197118d718231796172616b316191574150314ad143a13c7134912a2121511a210bc106310170f8d0ee60e800e000d730cf50c8f0bdb0b000a3f09a808f4088407ea077706f9061105ad055704e4043d03f4032602d0021c01b901550118008d0000)) else (if page < 27 then (0x3941aa0bc05c02c814809de203801800ae05601c00c0041008f101ca0cd06002b415009d020ff83f41ee0e506a02ec16e0b204e825006f6007f83f41ca0d506002f81760b70590274100071030814008203e01e00dc061abc38812e09403e00e206601800bc052024e203fc1fa0e50578274133b40d406482dc1320858003fc1ea0f007282f81760b705702b41560a904c80ec06fabc38817c0bc03f01f00f00380187880fe0600200082011e203f41a80cf04f8274109ab8ba01c407e83e41a80af0548104023c407e83e41ca0c005702a413a0410180067f41e80ec06d82ec13bab8aa81c4058010405a02901200475785e028208003f81e40e206a03201680ac04101b80a75887102fc0fe072838410007c03d01e40e203ed5c12c06602b00e203c01200475785f82f016007f03f41c00c005e02000f207002080f8076037bf01c407082a013a041008f201040230007f83f41c20d4068831418209dd620e004081072e03fc1a80c1057010407fc507f83501820be05d82dc15e09d04200eb5899741dc0e406a83041760af04e81f80f207102080fefc83fc1e80e406082bc12804101f807f589974ba00ff06a030415c09f04001e40e204101f80475885c0100079038814009e04501800b6fc83fc1dc0d406082ec15e09d042010407e01fe066b0357997438a1780b80380100079038814009e0380180067fc1c80d4067830415e09e02080fffc1c80d406082bc13e084020eb007f83901c20d4060827c13a08402080ff581970ba00c1057010407fc08d5e16004001f40f2061028011404001fba055408803e01a80c105482640f0050027810405a011ed66af0be03fc1c80e106a030415e08003c81c40cc03c016f0235798d0ba055507f8304100079038814009e04101f00b4023ac0ba05540a083fc18205002080f805a011d5e5d00a083fc1f00ce06081c008203e01680475797402820f806082000f00500278104058011d6065d0e285c010007903881ac09e030cba1c50b803e01aa080038819009e030e283fc19c0c10388144023d58e0614104001e40e20500228104060029d62141078039010007d03c81c40a004502080c3811abc2c008003c81840b4050022808003fac0cb85f806082b008203f0147022fc83841820bc04f827408203fc6811106a030417606e02080f806002f014803afc15502820c1028013408203e018007c022004bf017006082000f2071037014009a04101f6af07f03e019c0c104001e00e204f026010407c03601400600237402e012808802000f2071028013408a030014808003e01200880135819741fc0f8072033818208003f81e40e205002080f8061ac42820fe070830413a08003c81c40de051020eb12e885c01fc0c104001e40e205002080c35785c01c007f03c81c40d40640300140061ac0cba1c5072038419e0af0275d10b8030410007903881b80c2050026810407dd00e046b0357997438a17e07f033810007f03c810407c030ed60fc07c013408a04101f00c002200e,0x221e21c8215720f320691f691edc1e851e3c1d7d1d0a1cc01c691be91b5e1b151aa219ee195418ee182017c717a51734170216a9161e156a14ea143613b6131c124e11de117b10ee109510080f540e930dc50d380c9e0c040b840b040aad0a20098608f908930820078606ec065f059104b603f5035b02ce024101db014100800000) else (0x2e887102c014107f83f01f20f607a03941c00c005e02e015a0a804e02000e20410180080038014008eaf0e203fc1f20ad05482701000710208047880c00560200082011ba01c40600200082011e203fc1f20e506002b815a0a804f8274083c406002000e0041008f101f40f605f02e015e09d04c8212e807101fe0f907283001580a904e8104061c407c0300100041008eaf0e205e028208003e81e40e20640268104033ca0e1066832415a09dba41c40a0827813005001f00c005e02000c0047880ff07e839415e0ad04ec001fe0d406782ec16e0afff072833c1920be05d82dc15e0a9,0x71e05db054e050404b8042d03e3037202e5029b020101b8011e00c700700000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1743 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10081 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000010000000200000000000000009250002100000001110021001000000100020000000000020001000110120000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10082 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10082 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10082 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10082 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10082 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10082 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10082 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10082 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10082 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10082 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10082 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10082 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10082 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10082 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10082 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10082 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10082 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10082 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10082 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10082 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10082 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10082 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10082 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10082 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10082 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10082 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10082 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 15, refAt (1728+i.val)<10082 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1743) : refAt i<10082 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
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
    · by_cases he7_10 : i<640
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
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
      · by_cases he17_19 : i<1216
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
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10082, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1743) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10082, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1743
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4378025810de08aa043784e6810de10c2043786a2810de0c8209288175c072c05d703630175c355405d700870175c1a3405d704010175c08bc05d702230175c197405d7002d0175c10c405d705930175c0f4405d703cf0175c319c05d70b310175c092405d7024b0175c063405d7018b0175c1e6405d704030175c260405d7022d0175c10dc05d70b1d0175c086405d70ac30175c2e0c05d70b3b0175c0e3c05d702eb022bc011408af003f022bc1ad408af03df022bc109c08af037f022bc0dcc0f1902eb84c080bae0e9e02eb819880bae176e02eb85a780bae066a02ea821bc02bc086f00e1021bc250c086f0785021bc133c086f0061021bc0bcc086f02e7021bc300410a1038d822e80e361506038d81fb815ca064f02110193c00b4064f00870193c0924064f0d550193c092c064f018d0193c062c064f04030193c321c064f01350193c1fec064f0c0f064140b56042202d5801680b56010e02d5812480b561aaa02d5812580b56031a02d580c580b560d1a02d581e880b56079e02d5820180b56080202d5863380b56130202d5809a80b56158602d583fd80b56181e02d5852980b56187609d28111c3554044700870111c1a34044704310111c164c044703d10111c0f3c044704010111c319c044709810111c17940447074d0111c1b64044708910111c0cc4044703e70111c0f8c044703df0111c2bf40447054d0111c27a4044703350111c2d3c0447004b0111c249c04470649036b4072e010e01cb83cc8072e07ca01cb86aa8072e07a201cb81e78072e18ce01cb82008072e166201cb81178072e153601cb83598072e0e6a01cb81ef8072e084601cb81f18072e005601cb81f38072e0db201cb822e8072e0bb201cb82f28072e15ea01cb82b98072e087e01cb806d8072e180204048043c3554010f09810043c0fec010f03fd0043c0ffc010f04690043c1f5c010f09490043c2c04010f00fd0043c35ac010f0d8d0043c205c010f08390043c0ecc010f03810043c0764010f0d930043c365c010f03df0043c0f8c010f03e70043c0fac010f03ef0043c10c4010f0d990043c083c010f036f0043c0e34010f0d9b0043c2a94010f0d7f0043c072c010f00870111c291c0447041d0111c0fc4044705730111c0fb4044703f50111c0fa404470a390111c10940447020b0111c1fcc044701e90111c35ec044707f90111c0b54044702230193c1724064f00c30193c17340b01008780e58021e1aaa008782348021e07f6008786c68021e0702008781ff8021e1b32008781c68021e06de008786cd8021e1afe008781d98021e154a008781078021e1b2e008781ef8021e07c6008781f38021e07d6008781f78021e1b26008786b58021e03b20087841c8021e1292008785808021e01fa008780298021e07f2008781958021e13020087804380c9e02de032781f680c9e07d2032781f280c9e14720327821280c9e07c20327810580c9e0fe6032786bd80c9e03d2032783fc80c9e035a0327820380c9e0c7a0327865780c9e064e043784aa810de120e043783b180fd2035b01ad025d407a607fe01e980f3807a6025606fc80b7c0ffc02df038d00b7c0ecc02df083900b7c2c0402df00e100b7c02bc02df005900b7c0fe402df032b00b7c118402df03fd00b7c260402df03f100b7c117402df0ce500b7c33ac02df057300b7c08ac02df023900b7c0fd402df051300b7c2db402df016f00f4c154403d30113028a4072e1aaa01cb86c68072e076601cb86cc8072e06de01cb86cd8072e154a01cb86cb8072e07be01cb81f18072e07ce01cb81f58072e07de01cb86c98072e07f601cb86b58072e03b201cb841c8072e102e01cb84a48072e160201cb807e8072e01c201cb802b8072e00a201cb81fe8072e045e01cb84c08072e042201cb821b8072e010e01cb80e5807a603d20457831c8115e1af6045786ca8115e0fe6045785f08115e0ea2045782c48115e12aa045783038115e07ea045783138115e000e0864821bc0fac086f03ef021bc10c4086f022f021bc0e9c086f03a5021bc291c086f041d021bc1d2c086f03f1021bc0c1c086f0573021bc2014086f03f5021bc10dc08af05b3022bc169408af0407022bc16ec081d01e98108807a61aaa01e98234807a607f601e986c6807a6070201e981ff807a61b3201e981c6807a606de01e986cd807a61afe01e981d9807a6154a01e983e5807a6040201e986cb807a61b2601e986b5807a603b201e984a4807a6160201e98057807a6009a01e981fc807a6065601e98230807a6130201e98043807a6039601e986bd807a61b2a01e98210807a60ab201e981f2807a61b0e01e981f4807a609f201e9822c807a607da01e982aa807a607e201e982a8807a6097601e980d6807a60b3a053e80e5c364c0397008700e5c0fec03970d8d00e5c0e04039703ff00e5c36640397038d00e5c35540397046900e5c1f2c03970d9b00e5c0d9c0397036f00e5c35fc039703b300e5c2a9403970d9700e5c0f7c039703e300e5c0f9c039703eb00e5c35ac039701d900e5c205c039706cb00e5c252403970b0100e5c0384039700af00e5c015c0397046100e5c0ff40397022f00e5c319c03970a2500e5c26040397061b00e5c072c03d3094700f4c1fd403d3022500f4c13a403d3022900f4c055c03d301ad00f4c0e8c03d3016b00f4c1fb403d3020900f4c1c6403d305df00f4c04a403d3010f00f4c053c03d3048500f4c145403d3045700f4c05c403d3023700f4c122c03d304ad00f4c07a40fab0bff03eac25940fab0be503eac17740831015781ff8055e071a015783658055e08d2015783fc8055e03ce015780958055e0faa015780b88055e095a015780ab820621b3703fb06cdc36341b37038106cdc0ffc1b370d9906cdc0e341b370d5506cdc11a41b3707cb06cdc08041b370d9706cdc0f7c1b3703e306cdc0f9c1b3703eb06cdc0fbc1b370d9306cdc35ac1b3701d906cdc0ecc1b37083906cdc205c1b37094906cdc2c041b3700af06cdc2a6c1b37098106cdc366c1b39) (ReplayFast.packedGroup 3 0x2490175c0f7c05d704230175c0f8c05d703350175c0f9c05d706d90175c117405d705730175c101405d703310175c30e405d700e105a740b8e05d602e386aa80b8e010e02e3834680b8e080202e3811780b8e044602e3832e80b8e005a02e380e580b8e086202e382c980b8e07a202e381e780b8e18ce02e3859880b8e049202e3812580b8e031a02e380c580b8e075602e3820180b8e130202e3821b80b8e163a02e3810c80b8e158602e3859d80b8e0d6a02e3801e80b8e008a02e3846a80b8e19ae02e3864880b8e066202e381718115e17da02f0821bc0f44086f03cf021bc0924086f00e1021bc10dc08af054d022bc0f8c08af03e7022bc1b6408af0c39022bc117408af040502b9410de01c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e3820080b8e166202e3834680b8e049202e3811780b8e130202e3832e80b8e05d602e3821b80b8e05c602e7835d80b9e065e02e785a780b9e066a02e782a680b9e07c602e781f380b9e0db202e7822e80b9e10c202e782b980b9e080a02e7861c80b9e135e02e7806d80b9e0b3202e68175c1e6405d703e50175c0f4405d703cf0175c100405d7) (ReplayFast.packedGroup 0 0xb8e044602e3801680b8e1aaa02e3804380b8e07a202e381e780b8e18ce))))
def a0 : List (Nat × Nat) := [(67,0x1c40600200082011), (171,0x7101fe0f607003701ac0d406002c415a0a904e8260120084), (183,0xd121c407f83e41ca0c005682741000710308140082030), (214,0x1f20f6072835c1920b8), (229,0x3e01800ac04e0200082011), (244,0x3880ff06d82bc15a09d), (273,0x3e01800ac04001c0082011), (362,0x3f818009f04e8264100071030810405e011), (369,0x3f81f00c00560200082011), (373,0x174438a0f8072830015808003881b8082030), (403,0x3f818009f04e8264100071030010405e011), (454,0x1ac41fc0cf06001c40a004f022810406002f), (539,0xba01c50a083e01ca0ac04001c40dc05002780c0040011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf81e8802fe079e00bf8633802fe080200bf8598802fe049200bf8125802fe031a00bf8201802fe153600bf84c0802fe0d6600bf8171802fe07ce00bf81f1802fe0a9a00bf805f80b9e0d7602e7819780b9e0ee602e7866480b9e12ae02e7831f80b9e19a202e7835a80b9e16260b3c805fc021c017f0401005fc2604017f0d55005fc0f44017f03cf005fc319c017f0b31005fc012c017f0579005fc2a6c017f06b3005fc0b8c017f03e7005fc0384017f0059005fc092c017f03a9005fc0eac017f068d005fc100c017f0249005fc08bc017f02e7005fc1334017f04cf005fc1154017f00c5005fc02fc05d702eb0178c29bc05e302f50178c161c05e30cc30178c22ac05e3050b0178c33e405e3034f05cc40bae01c202eb86aa80bae010e02eb81e880bae079e02eb863380bae080202eb859880bae099a02eb806280bae08aa02eb802580bae0d1a02eb820180bae049602eb812480bae144a02eb84c080bae0ca602eb848680bae0c9202eb800480bae07ea02eb86128256a05cf00af0173c012c05cf02490173c035405cf00710173c033405cf00cb0173c01cc05cf05430173c1b9c05cf06310173c2e3c05cf05870173c07e405cf06b50173c16f405cf00630173c17fc05cf04ed048f40b8e01c202e3812580b8e075a02e381d580b8e07a202e381e780b8e045e02e3836c80b8e139202e3822e80b8e0bb202e380f980b8e0ae602e384e380fd2024701190091c072c024700870091c1e64024703e50091c3554024703d10091c0f3c02470c670091c100402470b310091c09240247024b0091c0634024703af0091c1a34024704030091c08bc02470a250091c1974024702e70091c0f7c024704230091c0f8c024703350091c0f9c024706d90091c1e2c0247045d0091c0e34024705730091c1094024703f70091c2a040247088d0091c109c02470a890091c0e04024702190091c2d0402470a7f0091c0dcc024702e30091c2d3c0247032d0091c1f7c024704210091c05a4024706190091c0d7c02470123024740b8e010e02e386aa80b8e079e02e381e880b8e05ce02e381ef80b8e07c602e381f380b8e12a602e3836c80b8e0f3202e381f280b8e080202e3802580b8e05c60af48173c355405cf00870173c1a3405cf01190173c100405cf022f0173c197405cf01cb0173c1ac405cf03d10173c0f3c05cf0c670173c2cc405cf02490173c092c05cf018d0173c062c05cf07990173c100c05cf0a9b0173c1acc05cf039b0173c0b8c05cf0b1d0173c086405cf02e70175c153405d70ba10175c0cd405d7038b0175c2d3c05d7031f0175c0cbc05d7032b0175c2ff405d706bb0175c0d8c05d70ac30175c1e3405d706b50175c2cec05d703730175c011405e102e7854d80b9e0d6602e7812480b9e049602e780c580b9e075a02e781d580b9e07c602e781f380b9e168202e7836c80b9e1ac602e7822e80b9e0ff202e782b980b9e07ee02e7802280b9e007e02e7835a80b9e0c4204268171c355405c700870171c092c05c703ab0171c0eb405c701cb0171c1ac405c701f30171c0e6c05c7068d0171c046405c704010171c08bc05c7065d0171c0f4405c703cf0171c319c05c70b310171c092405c709810171c038405c704cd0171c133c05c709c90171c0f9c05c703e30171c153405c709cb0171c115405c700bf0171c018405c707050171c1704158100618057801861aaa00618043801860496006181d68018607a2006181e7801860f3200618200801860492006184c0801860a36006186768018600c202e382078150203e701f3049540466039601198043804660492011986aa804660496011980c680466031601198346804660806011982008046618ce0119854d804660bca011983c8804660db2011981f38046607c6011981ef804660a9a0119835980466066a011981118046600960119858e80466169e011985d08046604320119819780466065a0119835d80466023202e3819580b8e158602e381fb80b8e0a8a02e3843a80b8e0d7e02e380ec82c8a02330219008cc0f9c023303e3008cc0f7c02330b55008cc010c02330045008cc00e402330545008cc1ad40233011902ca4088e1aaa022381e88088e079e022386338088e0bca022384488088e0d1a0223836c8088e07ce022381f18088e07be022384f48088e0b1a022385988088e1302022383738088e0c9206d680e5c35540397008700e5c0f44039703cf00e5c10040397022300e5c00b4039701cb0171c0f7c05c702eb0171c0f8c05c700cd0171c032c05c7092f01f34072e05c601cb81118072e005a01cb80e580b9e1aaa02e7804380b9e049602e781d680b9e07a202e781e780b9e15f202e7820080b9e049202e7811780b9e130202e781738116608b2048b835d8122e065e048b85a78122e066a048b859a8122e0efe048b82a68122e12c2048b81f18122e07ce048b836c8122e0f16048b822e8122e0bb2048b82e18122e0ae6048b821f8122e0bd6048b84d68101208b30223022cc00b408b302e7022cc2c7408b30219022cc072c08b30087022cc092408b30d55022cc092c08b3018d022cc062c08b3068d022cc0f4408b303cf022cc1e6408b30403022cc2be408b30401022cc08bc08b30981022cc2b0c08b306b5022cc00f408b30009022cc00dc08b30457022cc153408b30335022cc2d3c08b30331022cc101408b30573022cc217408b305a7022cc117408b30929022cc2f2408b300db04e64115e06c6045781f18115e084e0457820f8115e06fe045781b98115e071e078c8173c0b8c05cf02230173c00b405cf01cb0173c355405cf00870173c0f4405cf03cf0173c319c05cf04010173c2cc405cf024b0173c0eb405cf03ab0173c1a3405cf04030173c092405cf022f0173c260405cf004b0173c02bc05cf00f10173c10dc05cf00cd0173c169c05cf00cb0173c01cc05cf04050173c24bc05cf04c70173c0cc405cf03e70173c0f8c05cf054d0173c332405cf05870173c313c05cf00b90173c018c05cf08470173c07b41255) (ReplayFast.packedGroup 3 0x7f50092c0764024b013d0092c0594024b0125030c40bbe049602ef81d580bbe07a202ef81e780bbe045e02ef81f380bbe083e02ef836c80bbe19f202ef81c780bbe08ba02ef82ec80bbe10c202ef83c680bbe0ae602ef821f80bbe06e602ef81fa80bbe17fa02ef817780bc618a602f1806d8192205d70b350175c33e40efd02e7854d80b9e0d6602e7810c80b9e158602e7835a80b9e007a02e7801b8115a017f0119005fc072c017f0087005fc1e64017f03e5005fc3554017f03d1005fc0f3c017f0401005fc0924017f0981005fc012c017f00bf0173c0f7c05cf04230173c0f8c05cf057d0173c0f9c05cf06d90173c0b8c15e900bf8025802fe024600bf808c802fe039600bf86aa802fe010e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb4f0092c0cac024b032f0092c0c7c024b02150092c2c74024b02190092c0464024b0c670092c1004024b0b310092c0924024b018d0092c062c024b03ad0092c0ea4024b07990092c100c024b0a9b0092c2604024b06b30092c1aec024b03630092c2b0c024b02e70092c1ad4024b054d0092c2e84024b00370092c0bbc024b05450092c1afc024b) (ReplayFast.packedGroup 1 0x92c02fc024b00870092c2be4024b0d550092c0f3c024b03d10092c092c024b03ab0092c072c024b01230092c0bac024b))))
def a1 : List (Nat × Nat) := [(48,0x14107e83e41800bc04001fc0e20690308130082011), (95,0x5041800ac0400104060011), (140,0x3001580800380104060011), (145,0x3f81800ac0400104060011), (146,0x17401800ac0400104060011), (229,0x1f00c00560200082011), (249,0x1fa0f907a03b01c209d), (273,0xe284400e004f02080c005a011), (369,0x197438a14107c839413a080038813c060020), (373,0x65e07f83e41d80cc06402b008203d), (555,0x65e31b17e41ca0c504e8264074036)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37d0031c08240951000180158000615360001835980006072e0001809080006017e000186aa80006010e000181e880006079e00018633800060802000185988000604920001812580006031a000181d78000607560001857c800061302000181f3800060db2000184a98000602320001822e8000610c20001806d8000601ea000182b9800060b160001866180006080a000180fe8000606620001824280006169e000181928000606660001820f80006029e00018205800060002006382a88018e080e0063805c8018e00c604de8090c02fc02430b1d0090c00ac0243020f0090c3554024300870090c1a34024304310090c164c024303d10090c0f3c02430c670090c100402430b310090c09240243024b0090c06340243018b0090c0eb4024303af0090c0eac024304030090c2a6c024309810090c1794024306f10090c1d34024307910090c1b64024308d30090c2244024303310090c0f9c02430b4f0090c0f8c024302170090c0ccc024303370090c0f7c024305470090c1804024306b30090c27a402430d630090c1634024307f90090c0484024703f70091c200c024707b70091c2584024702290091c2214024705670091c15b4024703bf0091c07f4024700a90091c121c024704850091c05540247014f0091c150c02470ab50091c00040815012181f18048607be0121810c8048615360121802280486007e01218021804860d6a012182a2804860ff60121809081b22017f0087005fc1004017f0d55005fc0384017f00bf0091c0464024703e70091c0f8c024703df0091c3554024700870091c1004024700e10091c02fc024701190091c0f9c024700af0091c012c0247002b0091c0f44024703cf0091c319c02470b310091c092c024703af0091c0eac0247068d0091c100c024702490091c0e9c02470a9b0091c2604024706b30091c0e5c024701230092c0594024b0c470092c1334024b09190092c072c024b06bb0092c0494042b045d010ac1764042b0861010ac15cc042b0641010ac162c042b0cc3010ac1664042b05af010ac1014042b0653010ac07f4042b01fb010ac29c4042b0487010ac1214042b05cf010ac056c042b0507010ac0fd4042b0467010ac0784042b0b85010ac0244042b0669010ac17ac09d901258070804960496012581d6804960756012581e880496079e012581248049611220125809280856124202158202808560f6202158537808560b4a021584a18085607ea0215859e8085603da092a80e5c26040397008700e5c10040397040300e5c35540397024b00e5c0eac039703af00e5c0f44039703cf00e5c319c03970b3100e5c00ac0397004b00e5c0f9c0397039700e5c05940397024900e5c0d8c0397038900e5c1e340397079d00e5c056c0397054300e5c002c0397070100e5c194c03970c3b00e5c29bc18fd0165806a8059600e6016582a180596098a016580fe80596090e016580aa812120233022f008cc1b640233011900b2c117402cb05d9021f4048e00560123854d8048e0d66012381cb8048e017e012380708048e0096012386aa8048e010e012381e88048e079e012386338048e0802012385988048e0496012381d78048e0756012383468048e0806012381248048e045e012384c08048e0cba012386238048e12320123808c8048e07ce012380918059610c2016581c6805960b16016582a18059603fa016580ad8121a024700bf0091c3554024700870091c0f44024704010091c0384024703cf0091c319c02470b310091c1a340247022f0091c197402470c470091c2464024701190091c0f9c0247012300b2c1aec02cb04cd00b2c00ac02cb0a9b00b2c1acc02cb039700b2c040402cb004b00b2c083c02cb024900b2c092c02cb018d00b2c062c02cb03ad00b2c0eac02cb040300b2c260402cb08d300b2c224402cb012500b2c248402cb08fb00b2c101402cb0a7100b2c1ec402cb0a6f00b2c166c02cb05a500b2c01b402cb094300b2c207402cb03f500b2c131402cb0d0900b2c15ac02cb07eb00b2c002c02cb024100b2c2a6402cb0aef026c404960096012582c6804960b320125832980496081e05408091c00ac02470a9b0091c1acc024703970091c021c024704030091c1004024702490091c3554024703890091c1e740247015b0091c150c02470c7b0091c0b54064d011981e880466079e01198117804660db20119861b8046608ba01198202815ca017f0057005fc012c017f002b005fc3554017f0087005fc1a34017f0431005fc164c017f03d1005fc0f3c017f0c67005fc1004017f0b31005fc092c017f03af005fc0eac017f0249005fc2a6c017f0981005fc1794017f06f1005fc1d34017f0791005fc1b64017f0891005fc0f9c017f03e3005fc0f7c017f06b3005fc27a4017f0397005fc1634017f058b005fc07f4017f0487005fc1214017f020d005fc0554017f0543005fc02fc023303f7008cc0464024706bb0091c16640247057f036b40466010e01198200804661aaa0119836c8046607ce011981f18046607be0119820180466049201198015804660496011981d580466075e0119854d804660d66011981cb8046607a2011981e78046618ce0119859880466130201198025804660b16011980fe80466090e011982428046602aa011982a18046618f601198448804660b1a011980c6804660d1a011986668046619160ab0805fc010c0e8d002b86aa800ae010e002b81e8800ae079e002b8633800ae017e002b801580466005a0119817480466077202ec805fc072c017f0d55005fc021c017f03d1005fc0f3c017f0c67005fc1004017f0b31005fc092c017f03ad005fc0ea4017f03ab005fc1e64017f0af9005fc08bc017f0981005fc0464017f0123005fc02fc024b02eb0092c2d3c024b032b0092c049402cb03df00b2c0f8c02cb042700b2c0f9c02cb099f00b2c142c02cb07f500b2c1b6402cb078b00b2c07bc02cb022500b2c117402cb05d900b2c170c02cb057300b2c10fc02cb071300b2c13b402cb03f500b2c039418a5) (ReplayFast.packedGroup 3 0x12384c08048e097e012382628048e0b16012380048048e11f60123835a8048e0072012385618048e0b3e0938806fc121c01bf01550242402e60d7e00b984cb802e60cca00b983fd802e6024e0a188031c000400c7002b0031c2a6c00c706b30031c0e5c00c701210031c02fc00c70b1d0031c355400c700870031c0f4400c703cf0031c319c00c704010031c2cc400c7024b0031c0ebc00c703a90031c0eac00c702490031c08bc00c70a250031c260400c706d90031c254c00c701190031c117400c705d90031c218400c700db0031c037c00c7043f0031c163400c7058b0031c330c00c701fd0031c07e400c704870031c121400c7020d0031c055400c705430031c12ac00c706650031c134c00c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1210091c083c024703d10091c0f3c02470c670091c100402470b310091c1a340247022f0091c1974024701230092c036c024b0c470092c2464024b05a90092c056c024b0b3b0092c2944167d0123854d8048e0d660123810c8048e1aaa012381e88048e079e012386338048e1662012381248048e0496012380c68048e0316012381d58048e144a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa9b0091c1acc024703970091c100c024702490091c062c0247018d0091c02fc02470b1d0091c0004024700630091c02e4024700df0091c07f4024702110091c0f8c0247) (ReplayFast.packedGroup 0 0x2470d550091c021c0247024b0091c0eac024703af0091c00ac0247))))))
def a2 : List (Nat × Nat) := [(0,0x31a97401f00c00400104060011), (21,0xc00560200082011), (49,0x32e97401f00c00400104060011), (92,0x1970c681c506a033c15c0ad04e821008203f), (95,0x5041f00c00400104060011), (111,0x1d80bc05782b414808c), (140,0x65d0e285c01f00e504001c409e030), (144,0x3e01800800380104060011), (145,0x2e803f81f00c00400104060011), (178,0xc68110076033c1780ad05201c40de05002780c0040011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99b0090c078c093500bf86aa802fe049600bf81d5802fe075e00bf81cb802fe01be00bf810c802fe167600bf8360802fe029600bf853f802fe026209d48054c0184015303e30054c002c01530b1d0054c08640153002b0054c2a6c015306b30054c0e5c01530d550054c021c015303d10054c0f3c01530c670054c100401530b310054c09240153024b0054c06340153018b0054c0ebc015303ab0054c100c015309810054c1b64015309530054c21840153058d0054c0484015300a9005fc1c6c017f01d7005fc037c017f071f005fc07f4017f054b005fc1314017f00db04c2402a6010e00a98124802a6080200a98201802a61aaa00a98125802a6075600a981d7802a6031600a980c6802a607a200a981e7802a618ce00a98598802a6005600a98005802a6163a00a98030802a6024200a98430802a6153600a98359802a6000200a981d6802a6075200a983cc802a6130200a9835f802a60cca00a9805f802a6162600a983fa802a60152012382e18048e044a09b08090c1174024305730090c319c024305e50090c086402430a9b0090c1acc024303970090c0e34024303f70090c150c024300450090c00fc024300df0090c1ad4024307a90090c15140243010f0090c1fec0243012f03d54018600160061858e801860432006180158018615360061835980186072e00618000801861aaa006180438018607a2006181e78018618ce0061820080186166200618124801860496006180c6801860316006181d680186075e006181d4801860756006183cc80186080600618117801861302006181f3801860db2006184a98018608ba006182ec801860bca00618430801860ae6006182c68018600c2012180908048e0e36012380eb8048e01be0123838f8048e03fa012382628048e01b6012384c28048e138e012382a58048e07ea012382858048e19f2091a8090c021c024304030090c1e6402430d550090c092c024303ab0090c0ebc024303ad0090c09240243018b0090c06340243002b0090c00040243000b0090c2c74024303e70090c1b640243045d0090c15cc024300610090c218402430c670090c1794024305d90090c0f44024303cf0090c100402430b310090c0ea40243022f0090c02fc024300db0090c271c024303f50090c142c02430cf90341402fe043200bf854d802fe0d6600bf81cb802fe1aaa00bf80c6802fe031600bf81d7802fe075600bf8633802fe144a00bf84c0802fe0b1600bf8661802fe03fa00bf80fc802fe090e00bf8242802fe095600bf830c802fe017e012184af804861656012180fd804861586012182d781aea017f0219005fc053c017f0719005fc0d84017f0141005fc2aec12110061810c8018615360061835980186072e006186aa801860d62006185a08018607ee006186b180186008a0061801f801860ff20061835a801860c420061855d801860cc20061808f8018601be0061808781c620017002b0005c2a6c001706b30005c0e5c001700010005c3554001700870005c0f44001703cf0005c319c001704010005c2cc4001702490005c092c0017018d0005c062c001703af0005c0eac0017068d0005c100c001709810005c012c001700570005c018c001703e70005c0f8c001700bf0005c27a4001701650005c0184001701210005c150c001700b900054048600960121854d804860d66012181cb804861aaa012181e880486079e0121863380486166201218124804860496012180c680486075e012181d58048613020121838d8048603ae0121806f8048617a6012180fe8048619960121826280486171e0121800481ad200170d550005c021c001703d10005c0f3c001704010005c0924001709810005c002c02430c3b0090c194c12ad006180708018618ce006186aa80186010e0061834680186005600618000801861536006183598018600960061802b8018608020061803180186017e006184f48018607a2006181e7801861662006184c080186080600618125801860756006181d780186072e006181f38018602ca006182678018610c200618469801861242006181d6801860492006183588018607ee006180f9801860b7e0061848f801860ca20060805fc0f9c017f0397005fc3554017f03d1005fc0f3c017f0c67005fc1004017f0b31005fc0924017f024b005fc0634017f018b005fc0ebc017f03ab005fc100c017f0a25005fc2604017f058b005fc330c017f01fd005fc07e4017f0487005fc1214017f00df005fc0834017f0543005fc12ac017f00b9005fc1864017f020902934018e18ce006384c08018e0db200638171817920003002b0000c3554000300870000c0f44000303cf0000c319c000304010000c2cc4000302490000c092c0003018d0000c062c000303ad0000c0ebc000303ab0000c1e64000304030000c2be4000300bf0000c2c74000301210000c000400c703df0031c0f8c00c703e70031c1b6400c7078b0031c046400c7045d0031c036c00c700dd0031c039400c705730031c101400c703310031c2d3c00c70b630031c085c00c703210031c0ccc00c703f50031c107c00c700630091c2a5c024707b70091c07b4024702290091c170c024705eb05174018e06620063822e8018e0ae6006381ef8018e0432006381078018e07ca006381f08018e1536006384c08018e071a006381fb8018e084a006382d68018e008a0063801f8018e01be006380a58018e0176006383a28018e084e006380fe8018e09ce006382718018e06e6006382c58018e0eb6006381048018e03f2006382f78018e14aa006384818018e17f207288000c02fc00030b1d0000c08640003002b0000c021c000302490000c35540003024b0000c06340003018b0000c0ebc000303ab0000c100c00030a9b0000c1acc000303970000c000400c703e30031c018c024700b90091c1c6c024700df0091c043c024707190091c048c024b01d70092c1c7c024b054b0092c0cb4024b0b4f0092c0ccc024b08710092c151c024b045b0092c0514024b03610092c2aec0d81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb80438002e0492000b86aa8002e0496000b80c68002e0316000b81d78002e0756000b82018002e074e000b854d8002e0d66000b81cb8002e00160061858e80186043200618030802a607c600a98054802e6017200bf838d802fe01be00bf8087802fe0e3200bf805f8047603ae011d838f804760a96011d819680476169e011d81998047610e2011d82a3804761466011d846b8047606c2011d855d81b02017f0249005fc3554017f024b005fc0634017f03ab005fc0ebc017f0397005fc100c017f018b005fc02e4017f00df005fc043c017f0719005fc0844017f0219005fc0eb4017f0a9b005fc1ac4017f00bf008ec1fec023b06c9008ec2024023b011f008ec0474024301330090c1fe40243) (ReplayFast.packedGroup 2 0x30c0f7c00c303e30030c0f9c00c306d90030c117400c305730030c319c00c305e50030c176400c307990030c0f9400c303d10030c0f3c00c304010030c08bc00c309810030c2c7400c309a10030c038400c309c90030c108400c309c70030c269400c303f50030c07bc1651000b80008002e0056))))
def a3 : List (Nat × Nat) := [(0,0x1f00c00400104060011), (5,0xba00c00400104060011), (48,0x5d10e283e41ca0c0040010407c030), (49,0xcba1c50a083e41ca09d040013c082030)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c48031c000400c7052b0031c241400c706b50031c245400c7006d0031c091400c7002b0031c0f9c00c703e30031c153400c703350031c2a6c00c706b30031c092400c70d550031c08bc00c709810031c012c00c700550031c038400c700630054c021c01530adf0054c2184015309210054c283401530a6f0054c101401530b750054c031c015300030054c1b9c01530d150054c0c64015303bb0054c1254015300070054c0d340153035102214021e1aaa008782958021e079e0087848a8021e0a82008781248021e0496008780c58021e07a2008786338021e043e0087823d8021e0106008782078021e05e6008785608021e027609be8036c00ac00db03e70036c0f8c00db054d0036c0cd400db0d550036c000400db052b0036c1a3400db04310036c164c00db03d10036c0f3c00db024b0036c092400db022f0036c319c00db006d0043c0934010f0b310043c021c01530aab0054c2dcc0153031f0054c0cc40153032b0054c0cb4015304050054c1d340153074f0054c344c0153065f0054c000c0d41008786aa8021e0002008782958021e07a2008781e78021e18ce008785988021e0d1a008781178021e1302008780258021e04460087832e810da00db002b0036c0f9c00db03e30036c153400db03350036c355400db00010036c14ac00db068d0036c10c400db05930036c0f4400db03cf0036c08bc00db0c670036c245400db006d0043c2d34010f031f0043c0cc4010f04050043c1d34010f074f0043c0bcc010f065f0043c020c010f00030350401b60002006d8295801b6120a006d835a801b60056006d81f3801b607c6006d82a6801b6066a006d854d801b60d66006d81ca801b60492006d86aa801b60496006d80c5801b607a2006d81e7801b6045e006d8633801b61302006d8070801b601fa006d8031801b600da0087822e8021e10c20087841f8021e0ae60087856f8021e080a008781fb8021e043e0087823d8021e0b86008784738021e07ea008781ab8021e0c6e008780628021e10c604d08036c038400db00550036c012c00db0d550036c000400db052b0036c0f3c00db09150036c150400db09050036c1ad400db03350036c1a3400db03d10036c08bc00db09810036c224400db040f0036c020c00db07d90036c2dd400db00c70036c345c00db03190036c0eec00db04cd0036c283400db0a270036c23ec00db034d0036c0324101d006382958018e120a0063835a8018e122a0063854d8018e0d66006381ca8018e0492006386aa8018e0496006380c58018e0d1a006381e88018e079e006386338018e1302006382f28018e0de2006383c88018e13d20063836b8018e11a6006384488018e08fa0063856f8018e1a02006385568018e043e08e68015c00040057052b0015c092400570d550015c092c0057018b0015c0f3c0057022f0015c319c005709810015c1b640057045d0015c1764005705e50015c15cc005704050015c0cc40057000b0015c231c0057084f0015c286c00570d250015c2d340057043f021b4002e1aaa000b80008002e0a56000b836c8002e08ba000b82b98002e10c2000b81e78002e07a2000b84a98002e1536000b83598002e072a000b81248002e0496000b80c58002e049a000b84828002e122a000b835a8002e080e000b823e8002e0aa2000b85628002e1a02000b84038301a00030d550000c319c00030a9b0000c2604000300870000c09240003024b0000c1004000303cf0000c0f440003068d0000c0ea40003018d0000c2cc40003002b0000c0004001702130005c00b400170a8b0005c1794001703330005c119c001706d90005c2244001703e70005c0f8c00170afb0005c0f7c00170b030005c1acc001709e90005c2564001703970005c16340017099b0005c1514001706f90005c1e5c0017032b0005c0534001701fd0005c2d44001707190005c012c0017013f0005c1374001701f903c040006005600018043800060f32000181f2800060492000186aa800060496000180c6800060316000181d580006079e000182018000615f200018633800060002000b80058018e07be006381f18018e07ce0063836c8018e08ba006382f28018e0ae6006380308018e043200638031801b600da00a98054802fe017200bf838d802fe03ae00bf838f802fe084200bf8196802fe130e00bf85b1802fe066600bf81fa802fe19f2041e805cc0864017303ad005cc0ea401730425005cc1a1401730b15005cc00ec01730035005cc0e040173099f005cc1fd4017301d9005cc0dcc01730457005cc07bc01730499005cc0e8c02cd00a9810c802a607be00a981f1802a607ce00a983cc802a607ca00a98124802a6049600a980c6802a6075600a981e8802a6079e00a98201802a618ce00a98054802e60e3600b980eb802e60e3e00b98210802e6065a00b984c3802e6166600b9867c82c92015302490054c092c0153018b0054c200c0153018d0054c0eb4015303a90054c0f3c015304250054c1a1401530b150054c2d0c0153003b0054c267c015307f50054c2864015306210054c04b4015301ef0054c204c0931006d810c801b61aaa006d81ef801b607c6006d81f3801b60db2006d822e801b60ae6006d8633801b60bca006d8107801b60f32006d81f2801b607c2006d81e8801b6079e006d8200801b61662006d8125801b6075e006d81d5801b60806006d8124801b61536006d84c0801b60d62006d85a0801b6071a006d81fb801b60732006d8212801b60b5a006d801f801b601be006d80a5801b6130a006d8213801b603fa006d806d801b613aa006d853f801b60b16006d80988240a00c70d550031c08bc00c70c670031c021c00c7000b0031c0f7c00c703e30031c0f9c00c706d90031c179400c7045d0031c100400c705d90031c10fc00c703cf0031c0f4400c709530031c000400c707990031c0f9400c703e10031c2cc400c702490031c2a6c00c709810031c012c00c700e10031c018c00db04cd0036c240c00db058d0036c162c00db06530036c01b405ad) (ReplayFast.packedGroup 3 0x298014802a60a8600a982918213200db0d550036c000400db052b0036c0f4400db03cf0036c319c00db00630036c2cc400db024b0036c092400db024d0036c01b40153002b0054c0f9c015303e30054c15340153068d0054c08bc015309810054c34b4015304370054c0334015305a70054c032c015304050054c177401530d2f0054c20741a61006380158018e07ce006381f18018e0a9a0063819a8018e1aaa006380008018e0a56006383468018e0862006382c98018e07a2006381e78018e18ce006384c08018e120a0063848a8018e0d6a00638031802a6169a00a9818f802a6066200a98202802a60e9a00a98179802a610ba00a98376802a6010600a985ba802a6000600a9823e802a6004a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x258633800960056002581f38009607c6002582a680096066a0025803180096166200258036800961556002585b98009606620025819580096065a00258573800960d760025839580096080a002583a6800960a8a002582a580096177e0025842e800960efa002582d380096165e0025869a80096161e002582a3800960ce20025800480096004a) (ReplayFast.packedGroup 1 0x96153600258359800961aaa00258000800960a5600258346800960862002582c98009604920025812580096031a002580c58009607a2002581e780096045e))))
def a4 : List (Nat × Nat) := [(0,0x600200082011), (5,0x65d2e803e019e08002080f8060011), (18,0x2e803e015808002080f8060011), (67,0x2820ff07c030413a0710288138082011), (92,0x65e31b17e41fe0f907283501900c5057027408203f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52b0036c0f4400db03cf0036c319c00db000b0036c2cc400db08ed0036c086400db0a9b0036c1acc00db02490036c092c00db018d0036c062c00db068d0036c260400db0d390036c347400db006d0054c233c01530ae90054c1ad4015308750054c00dc1a99006d8124801b61396006d847d801b601b606468031c355400c700010031c001c00c7002b0031c14ac00c703d10031c0f3c00c70c670031c002c00c70b310031c092c00c702490031c093400c708ed0031c2a6c00c706b30031c063400c7018b0031c08bc00c709810031c1b6400c7078b0031c254c00c701190031c117400c705d90031c218400c7058d0031c036c00c700e30031c15cc00c7043f0031c131400c704c70031c101400c703f70031c1dc400c7066d0031c1ad400c70ae906a3400ae11da002b810c800ae1536002b8359800ae0a56002b8124800ae0496002b80c6800ae0316002b81e8800ae079e002b8633800ae0bca002b8443800ae0db2002b869c800ae07ce002b8574800ae0d82002b835a800ae10ea002b801b83532001700010005c001c001700470005c2a6c001706b30005c14ac001702490005c35540017024b0005c06340017018b0005c0ebc001703a90005c0eac001703d10005c0f3c001709810005c2414001706b50005c01040017000b0015c00940057002b0031c0f9c00c708750031c0f8c00c706c10031c1afc00c70b870031c153400c70bc10031c1b7c00c706bb0031c196c0a95002b86aa800ae0002002b8003800ae0016002b8295800ae079e002b81e8800ae0492002b8125800ae0316002b80c6800ae004a002b8041800ae0dda002b8482800ae0d6a002b801b800ae007a002b848a800ae11da002b854d800ae0d66002b84c0800ae0db2002b85e5800ae08ba002b8430800ae158a002b8061800ae0ae6002b823e800ae080a002b81fb800ae03e2002b8014800ae005600638031801b615c6006d805d801b601b603ba8031c1e8c00c707170031c22dc00c70bd10031c057415e5002b810c800ae0e2e002b81f4800ae0a56002b84ca800ae05c2002b86a680b92005303570014c030c005300830014c000c005306e70014c1dd4005300db0014c218c07750025829580096122a002584828009611da00258466800960aa20025817b80096080e0a948005c14ac001709150005c2414001708ed0005c09240017024b0005c06340017018b0005c0f44001703cf0005c319c001705e50005c0be4001708870005c1b641529000786aa8001e0002000782958001e07a2000781e78001e004a000783d18001e000e000b8005800a6155600298198800a6065a0029816f800a6077202dc8005c002c00530d550014c00040053052b0014c0f44005303cf0014c319c005300070014c2cc4005300250014c1e8c0053020f0014c2a6c005306b30014c0e540053024b0014c0ebc005303ab0014c1a34005302490014c08bc005309810014c012c005300530014c0384005300f10014c34ac005309190014c1a7c005301190014c0cc400530a710014c2cb4005300bb0014c0354005300cb0014c0f9c005306af0014c145c005305430014c1bac005303dd0014c037c005305770014c1c74005301fd02c54002e1aaa000b80008002e0a56000b81e88002e079e000b86338002e000e000b85988002e004a000b81078002e0d1a000b82188002e0b26000b84c08002e0bca000b84f48002e0e9a000b836c8002e1122000b81988002e07ce000b82c68002e1556000b81f18002e0096000b845b8002e15c6000b855f81b5a000f00250003c2a6c000f06b30003c0004000f052b0003c0924000f0d550003c092c000f018b0003c0ebc000f03ab0003c1a34000f022f0003c319c000f09810003c2414000f09150003c1ad4000f006d0003c0cb4000f00290003c2d34000f08c70003c0ccc000f03370003c002c000f05470003c0f9c000f03e30003c2e1c000f00070015c00ac00c700630054c021c01530d190054c1a040153070d0054c131401530ae10054c1aec015301f90054c07f4015306050054c217c0bd9008781ca8021e08620087811c8021e01a6008782388021e1186077c8031c0e5400c702490031c092c00c7018b0031c0f4400c703cf0031c11ec00c700830031c2b0400c702f50031c201c19f9002b854d800ae0d66002b81ca800ae1aaa002b8295800ae0d1a002b8218800ae0b26002b8124800ae0496002b80c5800ae075a002b81d5800ae07a2002b81e7800ae045e002b8633800ae1302002b8532800ae13d2002b836b800ae0c02002b83d6800ae05fa002b82f4800ae1a32002b8571800ae043e002b823d800ae11ce02fa8014c01b4005300010014c14ac005309050014c1ad4005300250014c083c00530a9b0014c1acc005302490014c00a4005700630015c00ac010f045d0043c1764010f05730043c348c0809006d8000801b60a56006d848a801b6004a006d83d1801b6041e006d86aa801b6079e006d845b801b605b6006d81f1801b6001603e68031c2a6c00c706b30031c009400c7020f0031c000400c7052b0031c241400c706b50031c00a400c7002b0031c038400c700530031c012c00c70d550031c0f3c00c709150031c150400c7068d0031c0f4400c702490031c260400c706d90031c224400c7040f0031c0f9c00c703e30031c22dc00c70d170031c248400c70a0d0031c101400c708050031c344400c70d2302bb400ae0202002b8078800ae1aaa002b8000800ae0a56002b81e7800ae122a002b82a0800ae0492002b8125800ae0316002b81e8800ae045e002b8041800ae010e002b8437800ae081e002b8179800ae05ee002b8196800ae0176002b841f800ae11fe002b82ed81c420053052b0014c2414005306b50014c245400530a9b0014c1acc005303950014c092400530d550014c092c0053018b0014c1a34005303d10014c0f3c00530c670014c2604005305e50014c1bc4005307910014c27a4005306d70014c0be4005308d30014c22440053047d0014c2ab400530d010014c201c19f9) (ReplayFast.packedGroup 3 0xd390036c23e400db02110036c037c00db015d0036c1ad400db0b870036c043c00db0ae90036c1c9c00db099b0036c235c00db03d301ea400ae00c6002b81f3800ae07c6002b86aa800ae0002002b8003800ae0056006d8295801b607a2006d81e7801b618ce006d8005801b61662006d8476801b61536006d8359801b60492006d8125801b6031a006d80c5801b6075e006d81d4801b6045e006d84c0801b60a9a006d8036802a608ba00a982ec802a610c200a982b9802a6087e00a98202802a607ee00a98600802a61a9e00a98467802a601b600a9836f802a60c8200a983df802a60c9200a9832380b6200db00630036c0f9c00db03e30036c153400db0d550036c000400db00070036c00ac00db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x780038002e11da000b8005800ae049a002b8031800ae07ce002b8015801b600da00a9822e802a60ae600a981fb802a61a9e00a98574802a6042200a985c3821d200db020f0036c0f9c00db02190036c2a6c00db06b30036c0e5400db052b0036c092400db024b0036c063400db018b0036c0ebc00db03ab0036c0e9c00db03a50036c319c00db) (ReplayFast.packedGroup 1 0x1e1536000783598001e0002000782958001e0492000786aa8001e0496000780c68001e0316000781d78001e0756))))
def a5 : List (Nat × Nat) := [(3,0xba00f80400104060011), (18,0xd40660320182084027013008203f), (20,0x1ac410007d03c81c409a030016808002200e), (67,0x1abc38a0d406082ec13a07c03881bc0c802f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29854d800a60d6600298580800a600a200298026800a6009600298027800a607f200298195800a608c200298000800a6125a00298633800a613b60029851883142004b00010012c253c004b0d550012c319c004b0b930012c10c4004b03ef0012c0fac004b03e70012c0f8c004b054d0012c2a6c004b06b30012c2894004b0d570012c1294004b054b0012c243c004b031b06b04002600020009843e8002607fe0009854d800260d66000981c780026129e00098234800261aaa000986338002600120025852280096076600258450800960862002580018009606da002586c780096154a002586bf8009614ea0025835d800961ace0d648004c00040013087d0004c0ffc00130a9b0004c1acc0013038f0004c2c04001304690004c0fec001302470004c355400130cbf0004c0fbc001305490004c0fac001303e70004c000c0013036d0004c0df400130d7f0004c001c00130d830004c150c00130ba90004c32f418e50007854d8001e0d66000785808001e00a2000780268001e0096000780278001e07f2000781958001e08c2000780008001e125a000786338001e0c22000784ed8001e14d20c508001c00040007094f0001c0fbc000703eb0001c0f9c000703e30001c153400070c670001c289400070d570001c12940007054b0001c32f40007031b06b0400061aaa00018633800060002000382958000e0006000780168001e160a000782f28001e07c60007836c80f9a000700010001c1c5c000703e90001c0f94000703e10001c14ac000702490001c35540007024b0001c062c000703d10001c0f3c0007022f0001c319c00070a9b0001c2894000709810001c002c000700070001c0f7c000703e30001c0f9c000706d90001c1e2c000709530001c1174000705d90001c1794000705730001c1014000703310001c00ac000708ed0001c0fdc000700030004c0934001301190004c10fc001304890004c036c001300e50004c03d4001300090012c083c004b03930012c22f4004b00250014c2b94005305850014c170c005309030014c2034005301f10014c3024005307490014c0fd4005302250499400961aaa0025800080096001600258003800960e2e002581f48009607ca002582958009607be002581f18009607ce0025836c8009608ba002582b9800960056002584768009607ee002580018009618ce002582f28009602320025806d8009601ea0025800480096041e0025845e80096080a002581e78009607a2002584a98009604920025812580096031a002580c5800961302002582a880096080e002585ad8009616ca002583268009603fe002582c68009612aa002585be8256a00130d550004c14ac001303df0004c0f8c001303e70004c1b64001305d70004c1754001303cf0004c0f44001309530004c1e2c001307170004c0fa4001303e50004c0f84001302490004c092c0013018d0004c062c001309810004c108c00130af50004c0094001304070004c1544001309270004c1efc0013071d0004c07fc001300090014c0f74005308fd035440096072a002586aa800960a56002581e88009618ce002581e780096144a0025812580096049200258126800960912002580058009608ba002582b980096080a002582f28009603160025811780096130200258324800960ede0025859e800961812002584068009603e2002583a48009607ea0025811281c52000700010001c00ac000700470001c35540007000b0001c14ac000700070001c0f7c000703e30001c0f9c000706d90001c1174000705730001c1014000703310001c319c000705e50001c1c5c000703e90001c0f94000702490001c092c0007018d0001c062c000703d10001c0f3c000700250001c2f2c000700830001c030c000703570001c000c005308bd0014c02ec005303bb0014c24f4005300f50014c025c0fb9000380008000e1aaa000382958000e079e000381e88000e0492000381258000e0316000380c68000e0056000380128000e008e000380058000e000e000381ef8000e07c6000381f38000e0db20003822e8000e0ae6000382028000e18ce000382f28000e00060029805d82ec2000700010001c1c5c000703e90001c35540007000b0001c001c000703df0001c0f94000703e10001c14ac000709050001c0f3c000703d10001c0f8c000703e70001c254c000706d90001c1754000705d70001c260400070c670001c1794000702490001c092c0007018b0001c06340007002b0001c009400070bcb0001c1174000705730001c1014000700290001c29dc000704250001c07fc00070bcd0001c000c00c702190031c0ebc00c703a90031c108400c70a4f0031c0e0c00c7050d0031c057c00c70b110031c054400c70519038c400ae1aaa002b8000800ae0016002b8295800ae000e002b81ef800ae07c6002b81f3800ae0db2002b822e800ae0ae6002b8202800ae0662002b8633800ae0bca002b80158018e1556006380708046200570d550015c00040057000b0015c14ac005700070015c0f7c005703e30015c0f9c005706d90015c1174005705730015c1014005703310015c319c005705e50015c1764005707170015c0fa4005703e50015c09240057024b0015c0634005703ad0015c0eac005703d10015c0f3c005709150015c101c005705510015c020c0057002b0031c22f400c70baf0031c348c00c700bb0031c0fd400c70b4d0031c0c8400c703250031c0ccc00c7041f0031c1eb400c703f70031c1cdc00c706f50031c237c00c702090031c08f400c700eb0031c25bc084d002b8633800ae1aaa002b8000800ae0a56002b8005800ae000e002b81ef800ae07c6002b81f3800ae0db2002b82f2800ae07a2002b81e7800ae122a002b8203800ae0aa2002b8041800ae08ba002b82b9800ae080a002b8198800ae066a002b85f8800ae0006002b8063800ae183e002b802a800ae01c2002b824a800ae0776002b81a88218a0017052b0005c0f3c0017024b0005c0e9c001703a50005c319c001703870005c269c13bd) (ReplayFast.packedGroup 3 0x3e30023c1534008f010b0023c2c04008f00550023c012c008f03fd0023c24b4008f02470023c3554008f0c670023c2604008f0a750023c1adc008f05fd0023c32d40a9d002b81f7800ae07d6002b81f3800ae07c6002b81d9800ae07fe002b81c7800ae0fae002b8234800ae06d2002b86bf800ae154e002b8103800ae0a96002b831e800ae1ab6002b82bd81502004b00010012c0024004b01090012c042c004b087d0012c0ffc004b0a9b0012c1acc004b038f0012c2c04004b04690012c0fec004b02470012c3554004b0c670012c2e4c004b04310012c0fbc004b05490012c0fac004b03e70012c00940057036d0015c0df400570d7f0015c00a400570d830015c150c00570ba90015c243c18e5))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x980298002607f20009819580026129e000981ff80026048e000986aa8002618ce0009854d800260d660009800480096004a002b8416800ae148a002b8450800ae0862002b81f7800ae0a92002b81f5800ae07ce002b81f1800ae0056006380238018e1b1e006384128018e129605428023c0004008f094f0023c0fbc008f03eb0023c0f9c008f) (ReplayFast.packedGroup 0 0x980008002610fa000985808002600aa))))
def a6 : List (Nat × Nat) := [(0,0x200082011), (1,0x35707101800a804e81c0082011), (3,0x2e807101fc0f80380104060011), (4,0xba00c00270104060011), (5,0xf90728304082030), (20,0x2e807101fc0f803c0104060011), (35,0xd5c1c407f038018009d0388104060011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x381f38000e07d6000381f78000e01fa000382188000e0de20003820e8000e1ada0003854d8000e04e2000380e18000e0a56000381638000e07f2000382e38000e07ba000385338000e0576000384f28000e071e000380808000e08c2000380578000e1936000383ff8000e00a2000380d28000e0006000785ed8001e1006000780ff8001e183a000785de809fa0007052b0001c0ffc00070a9b0001c2894000700010001c319c000702710001c0e3c000703fd0001c2c1c000701010001c03c4000706bd0001c0f7c000703e30001c0f9c000703eb0001c0fbc000704310001c1bc40007041d0001c0b1c000703f90001c1184000700af0001c03f400070d6d0001c326c000707ff0001c1b2c000705e50001c0fc4000703ed0001c0fa4000703e50001c0f84000703fb0001c0e7c000703b70001c28ac000708dd0001c1824000701db0001c30cc00070ca70001c07240c1500018633800061536000186aa800060002000381238000e125a000380048000e0006000780248001e005a000784a48001e0492000781258001e0806000781e78001e07a2000783468001e0db2000781d58001e0752000781d68001e031a000784438001e0862000781f38001e0f5e000781f18001e15f6000781ef8001e15fa000785818001e0e36000783598001e17a60007843d8001e125607a68001c0024000700010001c3554000700070001c002c000700030012c0f7c004b03e30012c0f9c004b03eb0012c1b64004b03ef0012c29140861000780008001e1aaa000786338001e1536000785128001e000e002581f38009607c6002581ef800960d660025800180096072a002582958009604920025812580096079e002581e8800960d1a0025843e8009603160025821880096049a002582c9800960f4e002582448009611ce08a88004c00040013092d0004c355400130c670004c117400130d510004c2e94001303f702b94001e07d6000781f78001e0862000782c98001e0002000786aa8001e18ce000785c98001e0f4e0007843b8001e174a06d88001c000400070d550001c2a6c000706b30001c001c000703b30001c000c0013024b0004c0f3c001303d10004c0eac001300250004c042c001301070004c0024005308610014c248400530b3d0014c07cc07e90009800080026004a00098083800261aaa00098001800260d1a00098218800260b26000981e880026001200298633800a6079e00298598800a6049200298125800a60316002981d5800a6080600298003800a607660029811f800a6153600298359800a6125a00298123800a6045e00298014800ae1626002b80f9800ae17aa002b866b800ae0d6a002b852b800ae07ea002b8492800ae133e002b836c800ae1122002b82d3800ae07ce002b8360800ae191e002b866d800ae104a05428014c009400530d550014c000c0053068d0014c10c40053024b0014c0eac005302490014c001c005300090014c000400530c670014c24c400530d510014c21e4005309dd0014c33e4005306d90014c151c0053099b0014c0f9c005303330014c151400530cd505af40096000600258124800961aaa0025812580096031a002580c5800960756002583468009607a2002581e7800960806002580038009607660025854d800960d66002580048009600020025849680096048e00258633800960bca00258378800960f22002584f480096110e0025836c8009611a6002584cf8009607ce002582a280096065600258012800a61626002980f9800a617aa0029835a800a60d82002981fa800a60d760029834c800a6066e002984c982d4a004b0d550012c000c004b0c670012c1794004b06d90012c0f9c004b00070012c092c004b00010012c091c004b03cf0012c24b4004b03d10012c221c004b099f0012c1514004b032b0012c1a34004b09e90012c1bc4004b04310012c0024004b0b310012c0eac004b02490012c24c4004b041d0012c33e4004b05470012c266c004b0aed036a4000e000e0003854d8000e0d66000380048000e0002000386aa8000e1302000385808000e129e000384168000e148a000380258000e0862000381f78000e07d6000381f38000e07c6000382a68000e00060025808580096020e0025803d80096008e0025841c800961b1e00258396800960c8e054a8001c00040007094f0001c001c00070a450001c10c4000703ef0001c0fac000703e70001c0f8c0007054d0001c20b4000700090001c140c00070a9b0001c1acc0007092d0001c355400070c670001c000c004b0cbd0012c363c004b0c9f01814001e1536000783598001e0002000781238001e1aaa000786338001e000e00258125800960d1a002581d580096075a00258218800960b26002583d380096125607a48003c0004000f092d0003c3554000f0c670003c2e4c000f07e50003c001c004b010b0012c0424004b01070012c1014004b00250014c27fc1239002580008009602120025801480096129e002586aa8009618ce002585c9800960862002581f78009607d6002581f38009607c6002582a68009616020025802a8009600a200258026800960096002580278009607f2002581958009608c2002581ff8009607fa0025854d800960d66002584c08009618a20025865a800960f8a0025846d8153a000f00010003c319c000f00070012c29a4004b0cbd0012c29ac1499000786aa8001e1536000783598001e18ce000780008001e1726000782188001e0006000781b68001e000e002584a78009607de002581f58009607ce002581f1800960a9a002585808009600a200258026800960096002580278009607fe002581c78009607f200258195800960012002582818009608c2002581fd80096074e002584c08009618a20025832480096193e002586be800960a820025817f80096027a002580828009616d200258180800960e46002580f081ce2001300010004c355400130c670004c21f4001300090012c0f7c004b03e30012c0f9c004b03eb0012c0fbc004b04310012c29141725) (ReplayFast.packedGroup 3 0xa250003c0004000f06bd0003c0f7c000f03e30003c0f9c000f03eb0003c0fbc000f04310003c258c000f03fd0003c0ffc000f0b070003c03c4000f00fd0003c1bc4000f041d0003c35b4000f0a9b0003c09c4000f01c30003c14ac000f02c70003c0fe4000f05c70003c0f74000f0a670003c2794000f038f0003c0404000f04610003c02bc000f0c9b0003c1ffc000f06cb0003c0784000f060f0003c0144000f03fb0003c076c000f0ca70003c0724000f027f0003c2ef4000f0c330003c278c000f01ff0003c0974000f029f0003c0dfc000f0d910003c051c000f045b0003c05b40859000386338000e07fa000381ff8000e160e000380788000e144a000380008000e0d7a000381ef8000e07c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x380788000e0d7a000381ef8000e07c6000381f38000e07d6000381f78000e0862000383788000e083a000381638000e07f2000382308000e015e0003807e8000e1ada0003864d8000e0d96000380f08000e0c1e000381958000e0006000781558001e000e000983fb8002611ba0009811a80026076e0009841e80026047a08308003c319c000f) (ReplayFast.packedGroup 1 0x386338000e144a000380008000e0576000382958000e07fe0003854d8000e04e2000381c78000e07fa000385838000e0202))))
def a7 : List (Nat × Nat) := [(0,0x82011), (1,0x3880f8072038019a0800380138082030)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2981c8800a6000e00298365800a60052002b8136800ae00f2002b850f800ae14e2002b8115800ae0136002b804e800ae11a2002b84fb800ae194e002b84058099a005309810014c0fe4005303fd0014c11840053052b0014c0cac005303ff0014c2c1c005300af0014c03c4005301010014c000400530a250014c2a6c0053026f0014c09d40053060d0014c0f84005303e50014c0fa4005303ed0014c0fc400530a410014c0e44005300070014c1b2c0053045d0014c09cc005308050014c171c005304170014c098c005300030014c03840053005b0014c0fec00530c670014c1ffc00530ce70014c00a40057026b0015c020400570a0b0015c1fbc00570ce90015c08ac005708690015c329c005706ab0015c2344005701630015c0584005700cf0015c2f3c04cd002981fc800a60a5600298512800a6153600298000800a60c1a002981f0800a607ca002981f4800a607da002981f8800a607fa002981fd800a6130200298230800a60656002981ff800a6160e00298057800a601e200298080800a604de0029813a800a61482002981c8800a6000e00298365800a619ce002983ff800a603c20029835e800a607be002981f1800a607ce002981f5800a607de00298001800a613f600298134800a604e600298402800a600aa00298026800a618ce00298012800a6038e00298401800a61456002980de800a604a2002983f1800a6140e02648012c1b2c004b045d0012c0ffc004b03fb0012c0fe4004b0ca70012c338c004b08d10012c0774004b035b0012c11dc004b08e30012c022c004b01bd029f4001e08ba000782b98001e07ee000785148001e173e00078593815ba00070a250001c0004000706bd0001c0f7c000703e30001c0f9c000703eb0001c0fbc00070c670001c2a6c000705e50001c0b1c000702710001c0fc4000703ed0001c0fa4000703e50001c0f84000700030003c20ac000f08150003c1824000f0c33013f4000e18ce000385128000e0002000382f28000e07e2000381f68000e07d2000381f28000e07c2000385248000e07fe0003854d8000e04e2000381c78000e058e000383788000e07fa000385838000e02020003807e8000e01e2000380578000e00a2000381fc8000e0656000382958000e08c2000381fd8000e0d7a000381ef8000e07c6000381f38000e07d6000381f78000e0862000381828000e13020003820e8000e1ada0003864d8000e03c2000383658000e0006000780038009606ea0025811d80096004a0029813f800a613de00298619800a6111600298630800a6053e0029812e800a603ee0029864a800a61b22002985de800a603fe0bc48012c0ffc004b038f0012c0ff4004b0b070012c02bc004b005b0012c1184004b04690012c2894004b00010012c1af4004b03df0012c0f8c004b03e70012c0fac004b03ef0012c2604004b082f0012c049c004b06090012c05c4004b09f10012c0244004b020d0012c1f840d35000786338001e0002000785128001e1536000781388001e07fa000781ff8001e160e000780788001e0d7a000781ef8001e07c6000781f38001e07d6000781f78001e01fa000782188001e0de20007820e8001e1ada000782308001e058e000783eb8001e0a56000786108001e056a000786368001e0532000780e18001e071e000780808001e07f2000780578001e1936000783658001e03c2000782f28001e07e2000781f68001e07d2000781f28001e07c2000785248001e00a2000781fd8001e060a000784c08001e0f6e0007846e8001e046e000780ed8001e000e0025813f8009613de002586198009611160025863080096053e0025812e8009603ee002581bf83642000f03ff0003c0e3c000f03fd0003c2c1c000f00f10003c0154000f004d0003c1f5c000f04690003c0004000f0a250003c2604000f082f0003c049c000f06090003c05c4000f089b0003c083409c9000382958000e07fe0003854d8000e144a000380008000e18ce000381388000e071e000381fe8000e160e000380808000e01e20003835e8000e07be000381f18000e07ce000381f58000e07de000382188000e0de20003820e8000e058e000381fc8000e08c2000380578000e01fa000386b68000e1936000382f28000e07e2000381f68000e07d2000381f28000e07c2000383eb8000e0b8e000381ee8000e14ce000384c08000e0576000384f28000e0006000784a28001e001200078003800960556002584b18009600fa002586058009609d20025830f800960126002583058009613e20025841780972001306cb0004c0ffc001301e10004c0fec001308310004c200c001301dd0004c076c001307f90004c1fdc0013012b0004c06d40013019d024f4001e18ce000781fe8001e07fe000785838001e1302000780008001e0006000784a28001e01e2000782958001e144a0007835e8001e07be000781f18001e07ce000781f58001e07de0007807e8001e0862000783788001e083a000786b68001e058e000781fc8001e0b8e000781ee8001e14ce0007815d8001e13ca0007854d8001e04e2000781c78001e0202000782308001e015e0007864d8001e0ffe000783658001e00a2000783eb8001e07f6000781cf8001e06d2000781db8001e0382000783db8001e000e00098411800260fa2000980e7800260322000980ed80026085600098653800260456000980e48002604fe000985de8002603fe000980d180026043e000985f98002617d2000980498158a000f03ff0003c2a6c000f0a250003c0004000f0c670003c09c4000f038f0003c0ff4000f0b070003c03c4000f06bd0003c0f7c000f03e30003c0f9c000f03eb0003c0fbc000f00fd0003c10c4000f06f10003c1074000f0d6d0003c0704000f052b0003c0404000f02c70003c0fe4000f04610003c02bc000f0c9b0003c0edc000f07b70003c0da4000f039f0003c1b2c000f04690003c0fec000f04830003c24d4000f01290003c049c000f027f0003c30cc000f025d0003c06bc000f037f0003c31e4159d) (ReplayFast.packedGroup 4 0x4781fe8011e07fe004785838011e01e2004780018011e0052004780e18011e11c6004785128011e00020047835e8011e1302004781fc8011e08c2004782958011e0656004780578011e0202004781c78011e000e004781f88011e07da004781f48011e07ca004786368011e0846004781f08011e07be004781f18011e07ce004781f58011e07de004784fd8011e080e004786338011e09620047802b8011e00a6004781fd8011e105e004781b18011e0c16004784498011e005a004780238012606ee004982d1801260e320049859b80126094600498212801260a1e0049854e801261aea0049849f80a3a008f03630023c0ffc008f038f0023c11a4008f03fb0023c14dc008f0aa50023c31e4008f0d710282400b6073e002d81db828aa005703fd0015c0ffc00570b070015c0404005700f10015c02bc005700550015c0134005703f90015c0cac0057052b0015c1184005707f10015c1f5c00570a250015c0004005706bd0015c0f7c005703e30015c0f9c005703eb0015c0fbc005709810015c226c005706330015c1cec005705f10015c28ec005700b502c4400a60006002981fe800a607fe00298583800a6020200298078800a601c200298057800a600ae002981fc800a6065600298295800a608c2002981fd800a6000200298633800a6153600298512800a6130200298139800a604de00298306800a604ea00298402800a607c2002981f2800a607d2002981f6800a607e20029822e800a61482))
def a8 : List (Nat × Nat) := [(1,0x7101f00e404001c0082030), (3,0x35885f82f016007f03f41800bc04001e40c203e01d80e006e020), (4,0x7101fe0fd072035019e09d), (18,0x1d58d621c40bc03fc1fa0f807803b81c80e006f033418008003c81c40c2038), (20,0xe203e01c80e004e0200082030), (21,0xe041c407f03f417808003c81c40cc06102080c005a019), (22,0xfd06a8334192099), (35,0x3880fe07e83e01c80e0067833413208003c8184082030)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d802a801b607f2006d8195801b60a56006d83eb801b608d2006d81fe801b607f6006d8000801b6144a006d81bf801b6005a006d8228801b60522006d8103801b60be2006d85d5801b609c2006d82ee801b610c6006d862a801b6061a006d81ac8147200c703ff0031c0fec00c70a250031c000400c706bd0031c0f7c00c703e30031c0f9c00c703eb0031c0fc400c704190031c0fb400c704070031c1ffc00c700090031c0fa400c703690031c0edc00c70a2d0031c0f9400c708dd0031c089400c701db0031c2d6400c7062902104013e07fa004f81ff8013e160e004f80788013e00a6004f80268013e07f6004f85128013e0002004f835e8013e07be004f81f18013e07ce004f81f58013e1302004f822e8013e07e2004f820c8013e07da004f82038013e0ffe004f80048013e07d2004f81b48013e076e004f81f28013e07c2004f80238013e081e004f846e8013e005a004f85168013e03b6004f83048013e044a004f83148013e1136004f844f81082005700290015c000c005703fd0015c0ffc00570b070015c118400570a250015c0004005706bd0015c0f7c005703e30015c0f9c005703eb0015c0fbc005709810015c01240057002b0027c013c00c702d30031c0b0400c704050031c034400c7009f0031c01e400c7057306624013e07fa004f81ff8013e160e004f80808013e01e2004f81fc8013e0656004f82308013e144a004f80008013e0d7a004f81ef8013e07c6004f81f38013e07d6004f81f78013e009e006381628018e0ed6006385ca831c2009f00490027c0ffc009f038f0027c0ff4009f0b070027c0404009f00f10027c0384009f00af0027c0fe4009f032b0027c14ac009f04610027c2894009f00010027c1af4009f03df0027c0f8c009f03e70027c0fac009f03ef0027c2604009f00070027c01e4009f09fb0027c0fc4009f04070027c012c009f05730027c338407ed004b85128012e0002004b835e8012e07be004b81f18012e07ce004b81f58012e07de004b81fe8012e07fe004b85838012e00f2004b865b8012e07e2004b81f68012e07d2004b81f28012e07c2004b83568012e071e004b80578012e00a2004b82958012e08c2004b83eb8012e07f6004b81fc8012e060a004b84c08012e0aee004b86108012e18d6004b83bb8012e081e004b83048012e0386004b84178012e06c6004b81bf8012e0c16004b84498012e1116004b86308012e077a004b80fb8012e044a004b838c8012e023608988024c2894009300010024c1af4009303df0024c0f8c009303e70024c0fac009303ef0024c10c4009309810024c1d04009305730024c1074009300490025c0b4c009705cb016840126144a00498000801260d7a004981ef8012607c6004981f38012607d6004981f7801261302004983a0801260efa004982b98012607fa004981ff80126160e004980808012601fa004980788012608c2004981fc801260b8e004981ee8012614ce00498601801260c2a004985bc80126173e00498593801260ac60049823b828fa005700290015c000c005703fd0015c0ffc00570b070015c0404005700af0015c014400570a250015c0004005706bd0015c0f7c005703e30015c0f9c005703eb0015c0fbc005709810015c00ac009302bd0024c0b4c009302c10024c1014009305730024c1174009303f10024c0fb4009303e90024c0f94009303e10024c01240097040f0025c0204009707cf0025c3284009706090025c20bc050100498202801260ae60049800080126144a004981668012605a6004981ff80126071e004981fe80126160e004980808012600aa00498230801260fae004981fc801260d7a004981ef8012607c6004981f38012607d6004981f78012618da004980e1801260536004980248012e0502004b80938012e085a004b86b48012e0442004b856b8012e0b6e004b80fe8012e0bce004b851a828da009300010024c2894009302cd0024c1014009302d30024c0ff4009303ff0024c2c1c009301010024c0fe40093032b0024c1184009306bd0024c0f7c009303e30024c0f9c009303eb0024c0fbc009305c70024c0f74009309810024c2b64009300a30024c0c74009305e70024c15c4009307c302c7400ae0006002b81fe800ae07fe002b8583800ae0202002b8078800ae00ae002b8028800ae07f2002b8195800ae08c2002b81fd800ae144a002b8000800ae0d7a002b81ef800ae07c6002b81f3800ae07d6002b81f7800ae0862002b84c0800ae00560049820e80126058a004983a580126057200498521801261952004985bc8012601d60049840280126053a0049813e8012618320049827f801260db6004983fe80126022e0049809e8012608260049822d8012602a6040c8015c0ffc005700290015c0e3c005700030015c0ff400570b070015c0404005700f10015c0384005700af0015c015c005703f90015c0cac0057052b0015c118400570a250015c0004005706bd0015c0f7c005703e30015c0f9c005703eb0015c319c005709810015c001c005703f10015c1064005703ed0015c0fa4005703e50015c0f840057002b0024c103c009300810024c011c009305730024c312c009303f70024c109400930ca50024c2e7c009308590024c298c0093060b0024c20bc0c11004784c08011e0102004781fe8011e07fe004785838011e015e004783f78011e0a56004782308011e144a004780008011e0d7a004781ef8011e07c6004781f38011e07d6004781f78011e18d6004783048011e105e004783058011e115e004781de8011e17d2004780498158a005709810015c0fe4005703fd0015c11840057052b0015c0cac005703ff0015c2c1c005700af0015c03c4005701010015c00a40057038f0015c001c005703f10015c0fb4005703e90015c0f94005703e10015c000c005700550015c013400570a250015c0004005706bd0015c31b4005701c30015c108c005708e30015c011c005706090015c226c0057073b0015c02440057002b0024c17c4009300b50024c22c40dd5) (ReplayFast.packedGroup 4 0xdb00030036c00a400db002b0036c260400db0a250036c000400db06bd0036c0f7c00db03e30036c0f9c00db03eb0036c0fbc00db03f90036c0cac00db03fd0036c0ffc00db0b070036c27ec00db004f0036c03c400db00550036c014c00db004d0036c0fec00db0c6d0036c070c00db08e30036c018c00db05d90036c234400db006d003dc0a5400f70553003dc0a9c00f70a07003dc0fb400f70259003dc0fa400f703e5003dc0f8400f70843003dc01ec00fb0207003ec0c7400fb0709003ec196400fb010d0288401ee0aa6007b81f6801ee07d2007b8512801ee0002007b8636801ee052a007b8219801ee07f2007b8195801ee0a56007b83eb801ee07fa007b835e801ee07be007b85d5801ee195a007b8212801ee196202868036c176400db03fd0036c0ffc00db0b070036c03c400db00030036c00a400db01c30036c238c00db0c6d0036c260400db0a250036c000400db06bd0036c0f7c00db03e30036c0f9c00db03eb0036c0fbc00db03f90036c0cac00db09fb0036c00ac00db01e10036c1b2c00db038f0036c013400db052b0036c0fec00db0c670036c1ffc00db00090036c339c00db00250036c0da400db07b70036c237400db01c90036c224c00db02370036c01b400f704ad003dc1eec00f7019f003dc044400f704b9003dc1c6400f70225003dc19cc00f70193003dc052400f70b59003dc18a400f704a7003dc095400f70233039d401b60442))
def a9 : List (Nat × Nat) := [(21,0xe203f81f00e40700200082030), (35,0x38117483880e004e82000f20710308134082030), (36,0xe203f81f80f807002000e2041), (37,0x70235807101fa0e00648274100079038818409e041), (39,0x1c083880ff07e83901c009d04001e40e20610270120082030), (49,0x6b00e205e01fe0fd072033413a0790388138090041), (54,0xe203f41f00e407003341000790308138082030)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cb0045c132c0117022b0045c07fc01170bc50653401f607fe007d81c7801f60012007d81db801f60382007d83db801f60ffe007d8365801f607f6007d80e4801f6024e007d8653801f6126a007d80ed81fda00c705c30031c0fc400c703ed0031c0fa400c703e50031c289400c700010031c1af400c703df0031c0f8c00c703e70031c0fac00c703ef0031c10c400c7041d0031c0ffc00c7038f0031c11a400c703fb0031c319c00c7082f0031c0dfc00c7027d0031c2d5c00c7029d0031c32ec00c704830031c01b400c703b10031c04f400c7062504104013e07e2004f81f68013e07d2004f81f28013e07c2004f83658013e07fe004f81c78013e07fa004f85838013e01e2004f81fc8013e0656004f82348013e07f6004f80008013e144a004f84c08013e18da004f84718013e00c6004f84498013e11ba004f80368013e11a2004f84fc8013e0286004f81be8013e0c12004f80b58013e0c4a004f808d81c62009703ff0025c00ac009701e10025c1b2c009700290025c000c009703fd0025c2c1c009700e10025c0fe40097032b0025c2894009700010025c1af4009703df0025c0f8c009703e70025c0fac009703ef0025c171c009703dd0025c2604009709fb0025c013c009700790025c29c40097004b003ec01ec00fb045d003ec176400fb0cb3003ec08dc00fb0433003ec01f4011700830045c0a4c011702790045c20bc011701270045c095c011706fd0045c31dc0c05008382ec8020e08ba008384bf8020e0182043e803ec01e400fb03fd003ec0ffc00fb0b07003ec03c400fb00af003ec014c00fb0051003ec118400fb0a25003ec000400fb06bd003ec260400fb09ef003ec2e6c00fb00a1003ec0fa400fb06ef003ec16b400fb08b302b0401ee07fa007b81ff801ee160e007b8070801ee00f2007b8538801ee01e2007b8026801ee07f2007b8195801ee0a56007b8230801ee0fae007b8512801ee0002007b835e801ee07be007b81f1801ee07ce007b81f5801ee07de007b84c0801ee07e2007b8207801ee07da007b8203801ee172e007b8610801ee07d2007b81f2801ee07c2007b803d801f60c12007d839d801f60122007d805a801f6116206ea803dc289400f70001003dc1af400f703df003dc0f8c00f703e7003dc0fac00f703ef003dc0ff400f703ff003dc2c1c00f70079003dc32dc00f703e5003dc0f8400f706ad003dc260400f700af003dc1fbc00f700e1003dc2e5c00f70a71003dc014400f703f9003dc0cac00f7052b003dc118400f707d7003dc0fec00f7082f003dc0dfc00f7060b003dc27bc00f70bf5003dc028400f703c9003dc109400f70777003dc0ef400f70093003dc318400f70225003dc022c00f709eb003dc07dc00f70421003dc364400f7016305a34012e07fa004b81ff8012e160e004b80708012e009e004b80018012e00f2004b85388012e1302004b85128012e0002004b835e8012e07be004b81f18012e07ce004b81f58012e07de004b81fc8012e0656004b84fd8012e0056004b80148012e01e2004b80578012e00ae004b82958012e08c2004b81fd8012e18ce004b86368012e0096007b822e801ee0bb2007b8659801ee0866007b8211801ee07ca007b81f4801ee143e007b8115801ee0136007b804e801ee004a007b84fb801ee101605568025c31b4009700790025c0ff4009703ff0025c2c1c009700af0025c2894009700010025c1af4009703df0025c0f8c009703e70025c0fac009703ef0025c2604009703f10025c0fb4009704070025c0fa40097004b003dc0f9400f703e1003dc108c00f7006d003dc01ec00fb0609003ec024400fb07670502401ee07ca007b81f0801ee144a007b8000801ee0d7a007b81ef801ee105e007b8658801ee0c16007b84f78109200db0a250036c000400db06bd0036c108c00db03fd0036c0ffc00db0b070036c015400db03f90036c108400db07090036c1d7400db05f1060d4013e1302004f85128013e0002004f835e8013e07be004f81f18013e07ce004f81f58013e07de004f81fc8013e0656004f80018013e07fa004f81ff8013e160e004f84fd8013e0056004f80148013e015e004f82958013e08c2004f83eb8013e18ce004f80368013e00f6004f8027801f60a76007d83cf801f61416007d83f7801f610d2007d813d801f6105e007d812c801f617f6007d8048801f60ece056e8027c000c009f00290027c00ac009f09810027c2894009f00010027c1af4009f03df0027c0f8c009f03e70027c0fac009f03ef0027c0fe4009f032b0027c0ff4009f03ff0027c2c1c009f09fb0027c01b4009f007b0027c013c00fb06cb003ec0e3c00fb00f1003ec015400fb004d003ec14ac00fb03fb003ec1ffc00fb0009003ec339c00fb0369003ec070400fb07b7003ec08dc00fb0083003ec154400fb02a5003ec0fb400fb03e9003ec0f9400fb007d004bc095c012f073b004bc281c012f00bb063a401f60382007d81b4801f60442007d81cf801f6035e007d825c801f6030a007c8041c17640107002b0041c1b2c010700030041c0ff4010703ff0041c2c1c010700f10041c0384010700af0041c0fe40107032b0041c14ac010703fb0041c319c010709810041c020401070a0b0041c0eec0107022b0041c02c4010708d10653401f6105e007d81ff801f6071e007d81fe801f6160e007d8028801f607f6007d8512801f60002007d835e801f618ce007d81f0801f61926007d8305801f60406007d808d801f6175a007d838c801f6040a007d83e8801f6126a0482803dc1b2c00f703ff003dc0e3c00f7052b003dc118400f707d7003dc11a400f703fb003dc289400f70001003dc1af400f703df003dc0f8c00f703e7003dc0fac00f70c67003dc0fc400f70419003dc103c00f703ed003dc101c00f70009003dc020400f703e9003dc0e7c00f70369003dc0edc00f701c1003dc0f9400f707b7003dc08dc00f70beb003dc108400f7037d003dc19e400f70379003dc120c00f7036b003dc24d400f70129003dc31e41075) (ReplayFast.packedGroup 3 0x6386598018e09f60063803b8018e04660063805a8018e086a006381548018e0cb2006382f88018e0286006381038018e1882006382298018e0e7207228027c2894009f00010027c1af4009f03df0027c0f8c009f03e70027c0fac009f03ef0027c012c009f074b0027c2014009f05c30027c10c4009f041d0027c00ac009f06cb0027c0ffc009f00290027c0e3c009f00030027c0ff4009f0b070027c0144009f052b0027c1184009f07d70027c0fec009f03f90027c319c009f09810027c0ae4009f07ff0027c0024009f02210027c0da4009f03b70027c0704009f07b70027c013c00c700630045c096c01170bfb0045c16040117007d0045c09f401170b570045c005c0117001b0045c0a740117))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6381f68018e07d2006381f28018e144a006380008018e0d7a006381ef8018e07c6006381f38018e07d6006381f78018e0e96006384028018e08620063820e8018e07fe006381c78018e07fa006385838018e01e2006380708018e00aa006382958018e07f6006386338018e18da006380e18018e11c60063814b8018e00da006382198018e06fa) (ReplayFast.packedGroup 0 0x6382e18018e07e2))))
def a10 : List (Nat × Nat) := [(37,0x3880fd07c03901c008003c8184082030), (39,0x3880fd07c03901c008003c8138082030), (49,0x3880fd07d03901c00cd04e82000f2071030013c082030), (54,0xe065fa0e202b015008003c81c4082030), (61,0xd601c407d033017c09d04001e40e20610278120082030), (62,0x7101fe0fd07c03c01c80e0067830013e09d), (65,0x6b10b802000f2071036813c09a030)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd864c80036035e000d8150800360022000d80068022e0812008b808d82262009f00270027c00ac009f06cb0027c000c009f03fd0027c0ffc009f0b070027c03f4009f00f10027c0384009f052b0027c0fe4009f0a250027c0004009f06bd0027c0f7c009f03e30027c0f9c009f03eb0027c0fbc009f04310027c013c0117041d0045c1d2c011702c30045c2014011703570045c149401170cab0045c11e401170c3f0045c1ffc0571004f82958013e18ce004f80138013e0966004f80158013e0052004f80018013e07fa004f81ff8013e160e004f80578013e07f2004f81958013e08c2004f83eb8013e144a004f80008013e0d7a004f81ef8013e07c6004f81f38013e07d6004f81f78013e1302004f84fd8013e1482004f81f88013e07da004f82038013e07d2004f81f28013e07c2004f80278022e0832008b803c8022e00ee008b83048022e105e008b80318022e0c16008b82078022e09ee008b86108022e07ea0572803bc0ff400ef03ff003bc2c1c00ef00f1003bc02bc00ef0053003bc013400ef0a25003bc000400ef06bd003bc0f7c00ef03e3003bc0f9c00ef03eb003bc0fbc00ef0981003bc226c00ef0091003bc31dc00ef089f003bc1d9c00ef0a05051c4018e144a006380008018e0d7a006381ef8018e07c6006381f38018e07d6006381f78018e07fa006381ff8018e160e0063803c8018e196e006383568018e071e006380578018e00a2006381fc8018e0656006382958018e08c2006383eb8018e07f6006384c08018e105e006381b18018e06fe006383058018e17ea006380508018e0eee006381de8018e17d2006386308018e044a006381148018e03ee006384498018e0e320063808d82262009f03fd0027c0ffc009f0b070027c0fe4009f0a410027c0fc4009f03ed0027c0fa4009f03e50027c0f84009f032b0027c14ac009f04610027c0fec009f0a250027c0004009f06bd0027c0f7c009f03e30027c0f9c009f03eb0027c1ffc009f09830027c2534009f0b7f0027c08ac009f004f0031c103c00c700810031c011c00c70bef0031c0fd40ae5004f80008013e144a004f81f08013e0c16004f81b48013e07fe004f81c78013e07fa004f85838013e00a2004f82958013e08c2004f81fc8013e1302004f80df8013e0096004f83048013e095a004f82808013e040a04b68025c0ffc0097038f0025c0da4009701bf0025c224c009701810025c0e7c009703fb0025c2894009700010025c1af4009701af0025c324c009704b90025c046c009703770025c168c0e31002780158009e0d96002781ff8009e0052002781c78009e0006002781fe8009e160e002780578009e00b60027802b8009e00aa002780288009e009a002781fc8009e0656002782308009e0fe2002783eb8009e08d2002785128009e00020027835e8009e07be002781f18009e07ce002781f58009e07de002782e38009e07ba002784c08009e03c2002780258009e0582002782028009e0ae6002780138013e00f2004f80278018e04be0063865c8018e0502006380938018e02e2006381068018e18d2006383f48018e0a720063834d8018e09da006382b38018e0da200638031801de013202b68031c1b2c00c704690031c0ffc00c701e10031c0e3c00c701270031c05c400c7020d0031c101400c705730031c117400c703f10031c0fb400c703e90031c0f9400c70a250031c000400c7089d0031c0b3400c704610031c1f5c00c703fd0031c1af400c703df0031c0f8c00c703e70031c0fac00c703ef0031c31b400c701c30031c0a6c00c704450031c178400c706d30031c0a8400c707090031c1ce41939004f80008013e144a004f80258013e0582004f80018013e004e004f803c8013e080a004f82b98013e07fe004f80158013e03c2004f83658013e0052004f81fe8013e160e004f80578013e00a2004f82308013e07f6004f81fc8013e0d7a004f81ef8013e07c6004f81f38013e07d6004f81f78013e060a004f84c08013e105e004f81bf8013e0502004f84f78013e1116004f81508013e0d9e004f862e8013e177a004f80fb8013e03fe004f85e283642004f004b0013c1014004f05730013c1174004f00010013c2894004f02c10013c0ffc004f002b0013c0784004f00290013c0e3c004f00030013c0ff4004f0b070013c02bc004f00590013c0144004f03f90013c0cac004f052b0013c1184004f07d70013c0fec004f06bd0013c0f7c004f03e30013c0f9c004f03eb0013c0fbc004f0c670013c2604004f04190013c0024004f007d0013c0884004f03690013c0edc004f01c10013c0a04004f07b70013c2ef4004f08af0013c08dc004f01ff0013c018c004f037f0013c013c004f02b70013c0204004f05f70013c13b4004f0be90013c0894004f00930013c12e4004f05310013c192c004f01850013c11d4004f02090013c009c00ef0917003bc0a8400ef0739038c4013e07fe004f81c78013e0382004f81db8013e0f6e004f811b8013e080a004f82b98013e08ba004f81f88013e0002004f85128013e059a004f81418013e048a004f86368013e11ba004f814d8013e0462004e8031c289400c700010031c1af400c703df0031c0f8c00c703e70031c0fac00c703ef0031c088400c704050031c15cc00c702810031c22bc00c709810031c097c00c704ad0031c140400c7020502844013e07fa004f81ff8013e160e004f80708013e00aa004f81fc8013e0656004f82958013e08d2004f81fd8013e144a004f80008013e0d7a004f81ef8013e07c6004f81f38013e06fe004f80168013e08a2004f82038013e040e004f80428013e13c2004f85d58013e0be2004f81dd8013e016e04428025c0ffc0097002b0025c0784009700290025c000c009703fd0025c2c1c009700e10025c2894009700010025c1af4009703df0025c0f8c009703e70025c0fac009703ef0025c10c40097004b0027c1074009f074b0027c2014009f004f0031c018c00ef02b3003bc01d400ef0b97003bc29c400ef0cb3003bc03040899) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3fb0006c0fe4001b0a250006c0004001b06bd0006c0f7c001b03e30006c0f9c001b03eb0006c0fbc001b0c670006c2604001b00290006c00ac001b06cb0006c009c001b04b30006c013c001b02c10006c0b44001b04050006c15cc001b045d0006c0fc4001b03ed0006c0fa4001b03e50006c0f84001b000d0008c1064002300790008c199c002306090008c20bc002302810008c27bc002300a10008c0a84002306cf0008c2fa40023080b0008c2ef4002300950008c2dfc002301ff0008c14bc00230a930008c2f140e1d000d802780036080a000d82b980036144a000d8013800360002000d8168800360582000d82958003618ce000d8259800360056000d81ff800360052000d81c7800360006000d81fe80036160e000d80578003600a2000d82308003607f6000d81fc800360d7a000d81ef8003607c6000d81f38003607d6000d81f7800361302000d83ff800361306000d84a68003616fe000d81108003606d2000d8140800360456000d85de8003616ee000d815b80036037e000d800880036055e000d80068021604be00858256802160a0200858102812da002303fd0008c0ffc00230b070008c02bc0023052b0008c118400230a250008c0004002306bd0008c0f7c002303e30008c0f9c002303eb0008c0fbc002309810008c0214002304ed0008c2fa400230089044b4003607f6000d81bf8003607fe000d81c78003606d2000d80df800361126000d8512800360002000d820280036113a) (ReplayFast.packedGroup 1 0x1b00030006c0ff4001b03ff0006c2c1c001b00af0006c0144001b052b0006c1184001b))))
def a11 : List (Nat × Nat) := [(6,0x7101f00e40700200082030), (37,0x2fd07101aa0cd064827413208003c81c4082030), (49,0x5d20e2033419209d04c82000f2071030813c082030), (59,0x18d83880e004001e40e20610280104060019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85864280216010a008982908022613ce00898018802260036008984f8802260d72008981fa8022606ae0089821d802260bea008982928022618360a388042c0034010b0a250042c2a6c010b00010042c000c010b00110042c0fc4010b03ed0042c0fa4010b03e50042c0f84010b060d0042c0014010b0c850042c1b2c010b02450042c1af4010b03df0042c0f8c010b03e70042c2604010b03fd0042c0ffc010b0b070042c20ac010b06090042c27e4010b04070042c0fe4010b004d0042c2054010b060b0042c19d4010b07d70042c14ac010b04610042c2fec010b022d0042c03f4010b00f10042c0cac010b03fb0042c0fac010b03ef0042c171c010b03dd0042c1064010b07ff0042c0714010b01a90042c02140113040f0044c0224011709f10045c1ae4011703f50045c0d5c011707db0045c11e4011703550045c201418b1008985128022600020089835e8022607be008981f18022607ce008980088022607e2008984c08022607fa008981ff80226160e008981f68022607d2008981f28022607c20089854d802260c1a00898415802260c12008984fc80226080e008980d4802260ffe00898642802260d96008981fc80226102a0089830580226002e0089807e8022600b6008980298022600a2008980268022608c2008983eb802260b920089800d802260796008981a28022607ea0089831a8022607ae0089844e8022603fe008981068022606260089860280226182e0089856d8022603ee00898286802260cee04248042c0ff4010b03ff0042c2c1c010b00fd0042c0144010b07d70042c0fe4010b0a250042c0004010b05c70042c0f74010b0a9b0042c0874010b00290042c07fc010b062d0042c18d4010b00310042c006c010b06b90042c13d4010b0a1d0042c029c0b890029844a800a60342002980c8800a6033607f68002c000c000b000d0002c0044000b03f10002c0fb4000b03e90002c0f94000b03e10002c0004000b0a250002c2a6c000b060d0002c20ac000b06090002c0fe4000b03fd0002c0ffc000b0b070002c0134000b09810002c2054000b060b0002c19d4000b07d70002c14ac000b04610002c2fec000b01010002c0144000b03fb0002c171c000b03dd0002c0014005305210014c17e40053001b0014c0fdc0d71000585128001600020005835e8001607be000581f18001607ce0005800180016001a000580088001607e2000584c08001607fa000581ff80016160e000581f68001607d2000581f28001607c20005854d800160c1a00058415800160c12000584fc80016080e000581fc80016009a0005840a800160c160005833a800160fae000582958001608c2000585fd80016002e000580288001607d6000582e38001607ba00058633800160832000580d480016000a002983a0800a6095e0029856e81ae2000b0a250002c0004000b06bd0002c0f7c000b03e30002c0f9c000b00030002c0034000b00110002c0fc4000b09810002c0ff4000b03ff0002c2c1c000b03ed0002c0fa4000b03e50002c0f84000b0a9b0002c1834000b082b0002c1824000b09f90002c101c000b03eb0002c1064000b01a90002c0fe4000b004d0002c2054000b060b0002c19d4000b07d70002c14ac000b04610002c2fec000b00170002c0e3c000b01010002c03c4000b00590002c015c000b00550002c0144000b032b0002c11a4000b03fb0002c0fbc000b05c70002c0f74000b00290002c103c000b00050042c27c4010b06b90042c312c010b03f70042c259c010b04250042c2de4010b00eb0042c0824010b076d0042c1b6c010b07fd0042c13fc010b0c290042c08ac010b0d5f0042c2b6c010b0a390042c0df4010b002b0042c013c010b08290042c07fc010b01150042c0564010b06350042c1c8c010b02050042c325c16d1004f81b48013e076e03788015c081c0057036b0015c11cc0057020d0410400160022000585128001600020005835e8001607be000581f18001607ce000581f580016081e0005854d8001607e2000581f68001607d2000581f28001607c2000583068001603760005820c800160352000581fc80016102a000583058001610560005830480016002e000581ff80016071e000581fe80016160e000580808001601c20005802d8001600aa000580298001600a2000580268001608c2000583eb8001608d2000581fd80016130200058113800160eca0005800d8001607960005849b8001607ee0005831a800160456000581a280016113a000580ff8001607ae0005818980016180a00058147800160056000581b480016076e000580028013e018e0c6e8015c20a4005707f90015c08e40057018f0015c112c0057023304b44001606fa000581c78001606d2000581db8001606f20005863780016040e000581b58001609c2000580fe80016000a002b83c48102a00530a250014c2a6c005300010014c0044005303f10014c0fb4005303e90014c0f94005303e10014c1834005301bb0014c1af4005303df0014c0f8c005303e70014c0fac005304190014c2604005303fd0014c0ffc00530b070014c20ac005306090014c27e4005304070014c20540053060b0014c0404005300f10014c015c005300550014c0fe40053032b0014c1184005307d70014c0fec0053021d0014c31b4005308e30014c108c005300270014c312c0053006d0014c10940053013d0014c1b6c1981002781fc8009e002e002781fe8009e07fe002785838009e0202002780708009e00b60027802a8009e00a2002781958009e08c2002783f88009e0fae002785128009e00020027835e8009e07be002781f18009e07ce002781f58009e07de0027854d8009e1302002782ba8009e13e2002783b28009e0036002781fb8009e0c6a0027851e8009e113a0027837f8009e0b120027851b8009e0bc60027805a8009e06b20027832b8009e061e002782778009e01ae08e08008c0ff4002303ff0008c2c1c002301010008c03c4002303f90008c0cac002304610008c319c002309810008c2f7419bd) (ReplayFast.packedGroup 3 0x5330042c0cfc010b01bb0042c201c010b008f0042c280c010b02af0042c0a84010b01a90042c1ff4010b08290042c07fc010b071b0042c18d4010b07570042c0d9c010b02050042c00c4010b002f0042c24ec010b052d0042c10b4010b04490042c219c010b01fd024a4001600020005851280016000600058006800160022000581f88001607da000581f48001607ca000581f08001615360005830680016102a00058305800161056000583048001607fa000581ff80016160e0005807e8001600aa0005802880016009a000582958001608c2000583eb8001607f20005835e8001607be000581f18001607ce000581f58001607de000582e38001607ba000584c08001617f60005833a80016000a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x60d0042c2054010b060b0042c20ac010b06090042c0ffc010b038f0042c0ff4010b0b070042c0404010b00550042c0144010b004d0042c0fe4010b032b0042c1184010b03fb0042c1af4010b03df0042c0f8c010b03e70042c0fac010b03ef0042c171c010b03dd0042c2604010b05cb0042c17e4010b0ad50042c0b44010b04190042c0884010b) (ReplayFast.packedGroup 1 0x10b0a250042c0004010b00050042c1014010b089d0042c000c010b000d0042c0044010b03f10042c0fb4010b03e90042c0f94010b03e10042c2a6c010b))))
def a12 : List (Nat × Nat) := [(2,0x7101f00e404001e4082030), (8,0x1ac43880e407082000e2041), (19,0x7020e203f8100079038819809804101800b403e019), (20,0x3880ee07203781a00cf066832411c04e), (21,0x96039019e0be05782a414c0a502680f006002d), (39,0x3f41aa0bc05c02c814809d), (66,0x7101f00e404001fc082030)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f0032c1d2c00cb08050032c0194010b04250042c3614010b0d81003640196060e006581178019600ae006582308019607fa006581fc80196144a00658000801960d7a006581ef8019607c6006581f38019607d6006581f78019614020065821e801960c8a0065822380196017a0065807d8019600ca051e803fc020400ed004780088011e001e004783658011e0006004781178011e07fa004781ff8011e160e004780708011e015e0047802d8011e08c2004781fd8011e07f2004780008011e1536004785128011e1302004781398011e04de004783068011e100a004781f08011e07ca004781f48011e07da004781f88011e08ba004785208011e060e004781da8011e03c200478023801fe04d6007f8505801fe0102007f8115801fe19d2007f83f7801fe0472007f821f801fe087a007f8434801fe093a007f8136801fe04ce007f8130801fe02c6007f80b082f3a008f03ff0023c003c008f00010023c2894008f0a9b0023c09bc008f03fd0023c2c1c008f03f90023c1834008f03e10023c0f94008f03e90023c0fb4008f03f10023c2904008f01e10023c0e44008f09810023c1af4008f03df0023c0f8c008f03e70023c0fac008f03ef0023c0cac008f00110023c27ec008f02690023c000c008f00f10023c0384008f00af0023c016c008f00530023c0144008f04610023c0fec008f07330023c184c008f02290023c06f4008f01b10023c1564008f0b590023c2544008f08b30023c02ec008f0aa10023c0234008f00910023c1b34008f01f90023c2824008f02510023c174c008f05610023c2884008f02050023c0d94008f026d0023c297404c100118007800460d96001180018004607fa001181ff80046160e0011807e8004601e2001185128004600020011835e8004607be001181f18004607ce001181f58004607de00118633800461536001184c0800460bca0011813880046057e001181f880046071e001186b68004607da001181da8004603c20011846d8004607d2001184a28004600220047813f8011e18660047812e8011e06c6004786b98011e154a004785538011e06de0a228008c0ffc00230a9b0008c2894002300010008c319c002302710008c0e3c002306f10008c0ff400230b070008c02bc0023005b0008c1184002307d70008c11a4002306bd0008c0f7c002303e30008c0f9c002303eb0008c0fbc002309810008c20bc002301270008c0974002301710008c27c4002300910008c0834002300930008c13ac002303470008c0d1407ad000f80018003e045e000f81fe8003e07fe000f85838003e0202000f80788003e00ae000f81fc8003e0656000f82958003e08c2000f85128003e0002000f835e8003e07be000f81f18003e07ce000f81f58003e07de000f86338003e1536000f82588003e10e6000f81f88003e07da000f81f48003e07ca000f81f08003e0c1a000f81c78003e000a000f80248003e076a000f82fe8003e081e000f80068003e0ae6000f86258003e07ee000f85bc8003e1836000f82108003e1472000f81b68003e154a000f83048003e140a000f819c8003e01f2000f822481baa001b0a250006c2a6c001b00010006c1834001b06bd0006c0f7c001b03e30006c0f9c001b03eb0006c0fbc001b04310006c011c0839000581fe8001607fe000585838001602020005807880016015e000582958001608c2000581fc80016144a00058000800160d7a000581ef8001607c6000581f38001607d6000581f7800160b8e000581ee8001614ce0005863380016130200058462800161ab207408001c0ff4000703ff0001c2c1c000700fd0001c0154000700510001c0fe40007032b0001c2894000700010001c1af4000703df0001c0f8c000703e70001c0fac000703ef0001c2a6c000709810001c000c000b000d0002c0044000b03f10002c0fb4000b03e90002c0f94000b03e10002c1834000b082b0002c2054000b06090002c182c000b00050007c1014001f089d0007c1df4001f00850007c0b4c001f0c850007c0b44001f00890007c01fc001f00130007c003c011705210045c0a84011705f5049d401fe0006007f8006801fe0022007f81f8801fe07da007f81f4801fe07ca007f81f0801fe0002007f8512801fe1536007f8306801fe1056007f8304801fe102a007f8305801fe000a007f8202801fe113a007f835e801fe07be007f81f1801fe07ce007f81f5801fe07de007f83be801fe010a007f8169801fe190a007f8168801fe0112007f80ff801fe059a007f8141801fe07f2007f800b801fe07fa007f81ff801fe160e007f807e801fe01c2007f802c801fe009a007f8195801fe08c2007f83f8801fe0862007f84c0801fe0832007f8045801fe056e007f8061801fe012a007f8203801fe00fe009783718025e13c2009782da8025e0652009782388025e0882009782928110a012b01c5004ac1ffc012b06cb004ac2894012b0001004ac1014012b089d004ac0ffc012b03fb004ac0fe4012b0981004ac06a4012b0895004ac305c012b0191004ac07dc012b07f7004ac2ed4012b01e5004ac0a84012b0bc5024e4022e144a008b80008022e0d7a008b81ef8022e07c6008b81f38022e07d6008b80088022e0832008b80e28022e0ffe008b83658022e07e2008b81f68022e07d2008b81f28022e07c2008b854d8022e0c1a008b840a8022e0c16008b84158022e0c12008b81fe8022e07fe008b85838022e01fa008b80268022e0fae008b81fd8022e07f2008b81f78022e1302008b80d38022e0052008b80d08022e080e008b80cd8022e0dc6008b83fb8022e0652008b81188022e03b6008b82d08022e093a008b8120813ca011303fd0044c0ffc01130b070044c03f4011300570044c0154011300530044c01440113004d0044c1184011307d70044c2894011300010044c1af4011303df0044c0f8c011303e70044c0fac011303ef0044c10c4011309810044c18d4011307570044c00c40113002f0044c17d401130c050044c10ec01130a390044c11c40991) (ReplayFast.packedGroup 3 0xe10042c02bc010b005b0042c14ac010b04610042c1f5c010b04690042c0fec010b03f90042c0004010b0a250042c2604010b00850045c282c011700810045c08ac01170ce90045c35dc011702390045c127401170d790045c0d8c011703670045c094c01170d69012c402160002008585128021604f2008584178095a00cb03ff0032c236c00cb01e10032c0e3c00cb06cb0032c0ff400cb0b070032c11a400cb03fb0032c289400cb00010032c1af400cb03df0032c0f8c00cb03e70032c0fac00cb03ef0032c260400cb03f10032c103c00cb04190032c0fb400cb03e90032c0f9400cb03e10032c182c00cb000d0032c20bc00cb01270032c182400cb01710032c27e400cb020d0032c101c00cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8582e180216010a008b85fd8022e140e008b844d8022e0e76008b80488022e0c66008b84318022e0176008b85dd8022e0ade008b82ef8022e0ece008b851c8022e0102008b81f48022e0aa203ec8042c000c010b000f0042c0044010b00470042c0194010b05c30042c0ffc010b08db0042c0784010b03b50042c1b2c010b03fd0042c2c1c010b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6585838019601e2006580578019600ae0065802a80196009a006582958019608c2006583f8801960fae006581fc80196144a00658000801960d7a006584c08019600ca) (ReplayFast.packedGroup 0 0x1960006006581ff80196008e006580078019611b6006580088019607fa))))))
def a13 : List (Nat × Nat) := [(1,0x3880f80720200082030), (2,0xe203f81c00bc04001e40e0041), (6,0xe045d20e203801000790388134082030), (7,0xe203f81f00e004001e4082030), (8,0xe203e01c008003c81c0082030), (35,0xe203e01c009c04001e4082030), (50,0x3880fd07c0380100079027010406001e), (63,0x18d83880e004001e40e20610268104060019), (68,0x3a018d8aa81c404001f40e2041018007c03200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9b0013c2894004f060d0013c09ac004f02770013c0f84004f0b790013c0f94004f03e90013c0fb4004f03f10013c20fc004f0863022540046001a00118007800460006001181fe8004607fe001185838004601fa001180788004600a200118026800460a5600118230800460fae001181fc80046144a00118000800460d7a001181ef8004607c6001181f38004607d6001181f7800461536001184c0800460022002781f88009e07da002781f48009e07ca002781f08009e0c1a002784158009e102a002783048009e0c16002785fd8009e13f20027833a8009e002e002782038009e1b12002780d58009e0846002780138011e008e004b81228012e00c6004b84f88012e00960065805280f2a00c7022f0031c1f5c00c703fd0031c0fe400c705730031c27d400c703570031c031400c7047904b64012e144a004b80008012e0d7a004b81ef8012e07c6004b81f38012e07d6004b80018012e001a004b80088012e0832004b81fe8012e07fe004b85838012e00a2004b854d8012e07e2004b81f68012e07d2004b81f28012e07c2004b83068012e102a004b83058012e0fae004b81fc8012e0a56004b82308012e1056004b83048012e17f6004b80268012e1302004b833a8012e002e004b80078012e13f2004b82038012e0356004b80138012e008e004b83658012e1b12004b82118012e045e004b807e8012e01e2004b802d8012e00a6004b81fd8012e07de004b82ba8012e13e2004b800d8012e0796004b851e8012e16e2004b84518012e07ea004b856d8012e13e6004b86c080a8a008f052b0023c1184008f03fd0023c2894008f00010023c171c008f03dd0023c319c008f09810023c1d04008f04af0023c2b740d71002785128009e00020027835e8009e1536002781f08009e0c1a002786c48009e08460027840a8009e0c16002784158009e0c120027810e8009e07fa002781ff8009e160e002780788009e00a6002780288009e07f20027858b8009e0c260027856d8009e00da0027839e8009a0023000f0008c08bc002303fd0008c0ffc00230b070008c0404002304610008c319c00230bdd0008c1e3c002307c10008c3574002303b50008c0e44002301d10008c06dc00230241024d4003e144a000f80008003e0d7a000f81ef8003e07c6000f81f38003e07d6000f81f78003e18ce000f854d8003e04e2000f84158003e102a000f812e8003e1866027e8006c000c001b022f0006c0ff4001b03ff0006c2c1c001b00fd0006c0fe4001b0a250006c0004001b06bd0006c0f7c001b03e30006c0f9c001b03eb0006c0044001b00650006c012c001b0a410006c0fc4001b03ed0006c0fa4001b03e50006c0f84001b000f0006c103c001b000d0023c15cc008f03f50023c0d5c0ec5000f80328003e07fa000f81ff8003e160e000f81fc8003e0006000f81178003e0022000f80258003e1482000f81f88003e07da000f81f48003e07ca000f81f08003e144a000f80008003e0d7a000f81ef8003e07c6000f81f38003e1302000f81f58003e07de000f81958003e13f6000f82038003e008e000f81c78003e01fa000f80788003e009a000f82958003e08c2000f83f88003e0fae000f82348003e07f6000f80c18003e001e006383048018e17f60063844d8018e0e76006380488018e0c9e0063803b8018e0c66006381198018e01620063805d8018e01b2006384588018e03f20063810f8018e00f2006382508018e0842006384b58018e09260063820c8018e031e006381b68018e06fa006381f98018e0d4e041a8007c0194001f03fd0007c0ffc001f0b070007c0fe4001f00030007c08bc001f00110007c012c001f0a410007c0fc4001f03ed0007c0fa4001f03e50007c0f84001f0a250007c0004001f06bd0007c0f7c001f03e30007c0f9c001f09810007c0fac001f03ef0007c0cac001f09fb0007c101c001f00470007c003c00c70063020c4012e07fa004b81ff8012e160e004b807e8012e01e2004b83eb8012e07f2004b85128012e0002004b835e8012e07be004b81f18012e07ce004b81f58012e07de004b82188012e083a004b83a58012e0586004b84028012e06ae004b823c8012e0b9e096c8007c14ac001f0c670007c0194001f04b30007c011c001f00110007c003c009706cb0025c0ffc009703fb0025c012c00f70803003dc2e2400f70075003dc1b1400f701dd003dc1fe400f7012b003dc06cc00f70199024f401d61006007581ff801d607f6007580f3801d603d60075856881fe200cb00470032c004400cb000f0032c1b2c00cb00030032c08bc00cb03fd0032c0ffc00cb0b070032c038400cb09810032c078400cb08db0032c019400eb007f003ac0fb400eb03e9003ac021400eb09f9003ac01d400f705c3003dc01e400ed007581fe801d607fe00758583801d601c200758512801d600020075835e801d607be007581f1801d607ce007581f5801d607de00758218801d600f600758207801d6083a007583a5801d600ea008d85cb8023614e206ea803fc0fc400ff0551003fc117400ff05d9003fc10fc12fd006580018019607fe0065802380196001e0065846d801960022006581fe80196160e006580578019600a200658026801960a5600658230801960fae006581fc80196130200658032801fe0116007f81f6801fe07d2007f8042801fe17f6007f833a801fe00fe008d82e1802360e16056e803fc289400ff0001003fc1af400ff03df003fc0f8c00ff03e7003fc260400ff03fd003fc0ffc00ff0b07003fc02bc00ff08db003fc022c00ff03ed003fc0fa400ff0085003fc27e400ff0407003fc0f9400ff03e1003fc1b2c00ff03fb003fc0fac00ff040f003fc106400ff007f0046c0034011b0b570046c0a74011b0d850046c360400d9008b81f88022e0aa2008b82e18022e1416008b80408022e0fde08688042c0ffc010b08db0042c0ed4010b038f0042c2894010b00010042c1af4010b03e50042c0f84010b06090042c0d8c010b0d730042c2a94010b0aa70042c0dbc1445) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4780018011e045e004780078011e00220047858b8011e004e0047840a8011e1056004781ff8011e0722004781da8011e07fa004785838011e00a2004782308011e07f2004785128011e00020047835e8011e07be004781f18011e07ce004781f58011e07de004784c08011e07e2004781f68011e07d2004781f28011e07c2004783048011e0c16004784fc8011e002e004782038011e0096004784f88011e008e0065800d80196079a04188025c0fe4009700170025c0ffc009703910025c0ed400970b170025c090c0097022f0025c0404009700590025c01440097004d0025c1184009703fb0025c0004009709810025c15cc009709f50025c259c00970b790025c082400970c1b0025c2b6c00970aa70025c2ce4009702010025c07e41149004780d48011e07f20047800b8011e07fa004781ff8011e160e004780268011e13020047833a8011e0fae004782958011e08c2004785fd8011e02020047802d8011e00a6004780288011e08d2004781fd8011e144a004780008011e0d7a004781ef8011e07c6004781f38011e07d6004781f78011e07e6004784f88011e044e004783b28011e0036004781e58011e126e004781fb8011e0c6a004781a28011e113a004781eb8011e0626004786028011e051e004781b68011e06fa004780e68011e154e004786bf8011e04020047820d8011e114a004780c78011e03f204908013c0ff4004f03ff0013c2c1c004f01010013c0384004f04610013c0004004f) (ReplayFast.packedGroup 0 0x11e001a))))
def a14 : List (Nat × Nat) := [(6,0x7101f00e004001e4082030), (7,0x7101f00e104001e40e0041), (8,0x7101f00cd04001e4082030), (19,0x3880fe06602701000790388190082030), (35,0x35807101fa0f804001e4082030), (49,0x38187102f817807e03941c208003f01e40e202d), (58,0xe203fc1f60ef06a033c192099), (63,0x6890b80330100079038819009e030), (66,0xc6c1c40a083fc1fa0e504e8104060018), (69,0x6890b0038019808003c81c404001f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x218169800861546002183e18008615aa002181508008608960021829980086062e0021838380086011e0021819e80086114a0021822f80086055e002182148008603f2002180108011e051a0047851c8011e027a0c40800dc0fe400370001000dc28940037000d000dc2a6c00370275000dc00440037082b000dc097c00370815000dc0a0400370017000dc101400370573000dc1174003703f1000dc0fb4003703e9000dc227400370c67000dc0b1c00370003000dc0ff4003703ff000dc2c1c0037004d000dc0cac0037052b000dc1184003706bd000dc0f7c003703e3000dc0f9c003703eb000dc0fbc00370981000dc006c008f02d10023c009c008f029b0023c3624008f0d7b0023c101c008f020b0023c1b8c008f0a390023c0c541769002780708009e00b2002783f88009e07f2002785698009e018a002783838009e088204d0800dc000400370a9b000dc28940037000d000dc09d400370011000dc06e400370815000dc0a040037082b000dc097c00370405000dc15cc0037045d000dc0fc4003703ed000dc0fa4003703e5000dc0ffc0037038f000dc1af4003703df000dc0f8c003703e7000dc0fac003703ef000dc1df400370c67000dc0b1c00370003000dc08bc003703fd000dc2c1c00370101000dc015400370051000dc013400370461000dc0fe400370431000dc171c003703dd000dc260400370b17000dc31b400370733000dc0b4c0037029b000dc090400370ad5000dc112400370533000dc117c0037008f000dc17c4003702af000dc184c0e110011800680046080a001180008004618ce0011851280046058e001181fe8004607fe001185838004601fa00118057800460b8e001181ee80046130200118160800460022001b81688006e00360027815b8009e0ec6002782e48009e0c76002781ae81ae200370a25000dc003400370001000dc0044003702d1000dc0b0400370405000dc15cc0037045d000dc0fc4003703ed000dc0fa4003703ff000dc2a6c00370275000dc0e3c003706bd000dc0f7c003703e3000dc0f9c003703eb000dc0fbc0037077d000dc319c003702c7000dc000c0037022f000dc0ff400370b07000dc015c0037052b000dc1184003703fb000dc0fe400370431000dc006c004f025f0013c009c008f029b0023c35ec008f01130023c082c008f037d0023c1454008f0a390023c0834008f014f0023c11c4008f06450023c1684008f07210023c2784080d002781fe8009e07fe002785838009e01fa002780268009e0fae002781fc8009e144a002780008009e0b8e002781ee8009e1302002780628009e0c86002782948009e0c5e0027827c81ae200370001000dc319c00370a25000dc0034003702c7000dc004400370049000dc1b2c003702d1000dc14ac003704b3000dc0b04003703ff000dc2a6c00370275000dc0e3c00370405000dc000c003703fd000dc0fec003703f9000dc20bc00370281000dc006c004f029b0013c0dbc004f0d7b0013c044c004f0aa50013c1f4c004f0d6f028a4006e07fa001b81ff8006e160e001b807e8006e00aa001b80288006e08c2001b83eb8006e07f2001b85128006e0002001b82e38006e07ba001b84c08006e018a001b82fa8006e0a52001b829a8006e0c5e06b88008c00040023000d0008c2894002302c10008c1014002305730008c1174002303f10008c0fb4002303e90008c0ffc00230a9b0008c09d40023038f0008c319c002302c70008c000c002303fd0008c2c1c002300af0008c01440023004d0008c14ac002304610008c1f5c002304690008c0fec002303f90008c1af4002303df0008c0f8c002303e70008c0fac002303ef0008c171c002303dd0008c2604002303b50008c0044003706cb000dc236c003701e1000dc0214003702b7000dc020400370d77000dc167400370cb9000dc195400370281000dc08ac00370567000dc0af400370d69000dc0dc400370367000dc0de400370d79000dc1ed409390011800080046001a0011851280046058200118202800460ae60011822e8004607e2001181f68004607d20011854d8004604ea0011863380046058e0011800180046045e001181fe8004607fe001185838004601c2001181fc800460656001182958004608c2001183eb800460d7a001181ef8004607c6001181f38004607d6001181f780046096200118551800460f86001182fe80046056e00118040800461386001182fb800460f260a388006c000c001b022f0006c0ff4001b03ff0006c2c1c001b00f10006c016c001b00530006c0144001b004d0006c14ac001b04610006c1f5c001b03fb0006c0fe4001b0a250006c0004001b06bd0006c0f7c001b03e30006c0f9c001b03eb0006c0fbc001b05c70006c0f74001b0c670006c2a6c001b09810006c00340023000f0008c004400370047000dc1f1c00370027000dc1b2c00370bdd000dc0fc4003703ed000dc0fa4003703e5000dc0f840037060d000dc20ac00370815000dc18240037060b000dc2fec003709f9000dc362c00370675000dc005c00370407000dc0b3c003703f5000dc1ae40037089d000dc006c009703cb0025c0f34009706350025c0d14009704190025c0f5c009703130025c301400970adb0025c3604009704250025c27b413e5002780068009e001e002780018009e045e002781fe8009e07fe002785838009e144a002780088009e0002002780238009e0f8e002780808009e01e2002780288009e0d7a002781ef8009e07c6002781f38009e07d6002781f78009e0b8e002781ee8009e14ce002786338009e1302002783a08009e004e004b83e08012e0ae6004b84158012e102a004b81f88012e07da004b81f48012e07ca004b81f08012e0c12004b83058012e1b16004b84f88012e0eca06148023c0034008f000f0023c000c008f03fd0023c0ffc008f0b070023c0404008f00510023c1184008f00010023c319c008f02430023c2c5c008f03b50023c0e44008f00470025c2f6400970d5d0025c2a7c009702410025c074c0fd5) (ReplayFast.packedGroup 3 0x37d0017c28e4005f0d7f0017c11c4005f05d10017c27f4005f080d0017c1fe4005f045f0017c0814005f00310017c00bc008f01e70023c127c008f021b028f40086001a002185128008600020021800d80086056e002181fc8008615360021813a800860022002184158008604be0021840a8008605020021800b80086080a002182b98008608ba002181f88008607da002181f4800860d7a002181ef8008607c6002181f38008607d6002181f7800860efa0021863380086058e0021800180086045e002181fe8008607fe00218583800860202002180708008600b20021802a8008600a20021802680086065600218230800860fe2002183eb8008607f600218218800860b8e002181ee800861302))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa250017c0004005f06bd0017c0f7c005f03e30017c0f9c005f03eb0017c0fbc005f05730017c14bc005f081b0017c171c005f03dd0017c1ae4005f045d0017c0fc4005f03ed0017c0fa4005f03ff0017c0e3c005f077d0017c08bc005f00590017c0fe4005f032b0017c1184005f04690017c0ff4005f03fb0017c10c4005f09810017c082c005f) (ReplayFast.packedGroup 0 0x5f))))
def a15 : List (Nat × Nat) := [(6,0x3880f804001e4082030), (8,0x3880f80700200082030), (13,0x3880f80668200082030), (16,0x3880fe07c0200082030), (19,0x3b51abc38814104001f40e203e01c00c005a016), (23,0xed41c40a083fc1ca0e1054829013a07d03881b00b405402080b003e016)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27814f8009e03c200278609833ba00430af90010c2894004300010010c1af4004303df0010c0f8c0043041f0010c086400430a9b0010c0fa4004303e50010c0f840043060d0010c0e6c004303e70010c319c004305e50010c1a1c0043066f0010c1b64004301270010c0084004f02cb0013c0784004f08010013c1a24004f0b8b0013c100c004f0c810013c052c19a500218512800861536002180008008615f2002181f48008607ca002181f0800860c1a00218093800860d7a002181ef8008607c6002181f38008618ce002182f2800860d0e002183378008611da0021801f8008616ba002182018008608de0021819a800860ff60021850c80a62002f0091000bc2894002f0001000bc1af4002f03df000bc0f8c002f03e7000bc319c002f05e5000bc1a1c002f068b000bc2bfc002f060f000bc0c24002f0af9000bc0fa4002f03e5000bc0f84002f0a49000bc0cc4002f0981000bc2c74002f0b67000bc2aac002f0323000bc0c94002f0333000bc0cd4002f0905000bc1304002f067b000bc137c002f041f000bc22f4002f027f000bc080c002f03db000bc02cc002f00170010c22ec004304150010c052408dd001f85128007e0002001f835e8007e07be001f81f18007e07ce001f81f58007e07de001f82188007e18ce001f83788007e083a001f82f28007e0cfe001f81248007e1302001f85548007e157a001f8482809fa00370003000dc289400370001000dc1af4003703df000dc0f8c003703e7000dc319c003705e5000dc0fac003703ef000dc10c4003706f1000dc10740037000d000dc1a4c003702b5000dc2a6c00370af9000dc0fa4003703e5000dc0f840037060d000dc0e6c00370687000dc19bc003706d9000dc0cc40037025d000dc2abc0037027f000dc26340037001b000fc007c004302190010c0044004300050010c00f4004300410010c107c004302cb0010c11bc0043029f0010c078400430b8106774007e144a001f854d8007e0002001f81f48007e07ca001f81f08007e0c1a001f86338007e04ba001f81b18007e0d7a001f81ef8007e07c6001f858e8007e16ce001f845a8007e0666001f819a8007e083e001f814c8007e0dee001f82c88007e12f60718800dc000c00370a25000dc0004003706bd000dc0f7c003703e3000dc0f9c00370c67000dc179400370687000dc1a2c0037066f000dc1b64003705c7000dc0f7400370a67000dc2314003706f1000dc2a6c00370af9000dc0fa4003703e5000dc0f840037060d000dc092c00370981000dc0144003700af000dc2aa400370401000dc2f0c0037061d000dc080c0037001b000fc2d24003f072f026b4006e18ce001b85128006e0002001b815d8006e0006001b82008006e0d7a001b81ef8006e07c6001b81f38006e0bca001b83438006e0cde001b836c8006e15f2001b81f48006e07ca001b81f08006e1492001b81258006e0492001b81f58006e07de001b84c08006e1216001b841a8006e043e0c448006c090c001b0a250006c0004001b06bd0006c0f7c001b03e30006c0f9c001b0c670006c1794001b06870006c19bc001b06d90006c171c001b03dd0006c299c001b08c50006c1bc4001b03310006c2be4001b02490006c2604001b021d0006c16ac001b09150006c2aa4001b00af0006c02ac001b00f30006c2aac001b02190006c00340037025d000dc2d94003708eb000dc08f400370011000dc107c0037001b000fc0b2c003f01e1000fc20c4003f0403000fc23c4003f080b05a44006e0432001b85128006e0002001b835e8006e07be001b81f18006e07ce001b86338006e0bca001b83438006e0db2001b857c8006e07d2001b84768006e0086001b85ae8006e0806001b814f8006e066a001b838d820da002300010008c319c00230a250008c0ccc002300350008c00dc002300390008c2d3c0023029f0008c09fc00230d3d01654003618ce000d82f280036144a000d8000800360d7a000d81ef8003607c6000d81f380036043a000d82d580036122a000d8555800360486000d8343800360cde000d836c800360b8e000d81ee8003614ce000d8462800361536000d857c8003607d2000d81f28003607c2000d830680036000a000d816580036001a0011823780046001e0011820f800460c2e0011860980046080600118663831f2001f00010007c0ccc001f0b4505a740036144a000d854d800360002000d81f48003607ca000d81f0800360c1a000d835e8003607be000d81f18003618ce000d801e800360066000d813f800360c2e041e8002c2894000b00010002c1af4000b03df0002c0f8c000b03e70002c319c000b05e50002c1a1c000b06d90002c2a6c000b0af90002c0fa4000b03e50002c0f84000b060d0002c23b4000b003f0002c010c000b00390002c100c000b0cc7014f4000e144a000380008000e0d7a000381ef8000e07c6000381f38000e07d6000381f78000e0862000386338000e1536000384c08000e07fa000381ff8000e160e000380788000e01fa000380018001604260005858c80016141e00058202800160bca000583788001604e2000580078001607e2000581c780016083a000580028003607da000d86b68003616de000d81f4800361612000d81f2800360f920b0c8001c0ff4000703ff0001c2c1c000700fd0001c016c000700590001c014c000700510001c0134000703f90001c0cac000704610001c1f5c00070a250001c0004000706bd0001c0f7c000703e30001c0f9c000703eb0001c0fbc000705c70001c0f7400070c670001c2a6c000709810001c000c001b022f0006c0034002302c70008c1014002302750008c15cc0023089d0008c1df40023045d0008c0fc4002303ed0008c0fa400230011000dc20ac00370815000dc097c00370281000dc005c0037001b000fc0adc003f0021000fc3214003f02d1000fc0224003f0027000fc1724003f00c3000fc0a6c003f05cd000fc0dbc003f06b9000fc00bc003f028d000fc3014003f0311000fc10e4003f085b000fc007c0b11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x981000bc02bc002f00f1000bc03f4002f0aa9000bc33fc002f0905000bc1004002f0915000bc0aec002f02cb000bc09fc002f0901000bc0aac002f0d37000bc087c1281000d8512800360002000d835e8003607be000d81f18003607ce000d81f58003607de000d82188003618ce000d837880036083a000d8001800360bca000d8343800360cde000d836c800360b8e000d81ee8003614ce000d8462800360662000d854d8003615f2000d81f48003607ca000d81f0800360c1a000d8121800360736000d80068005e056a0017800d8005e003e001780578005e0156001780798005e002e0021810c8008600220021820f8008600420027813f8009e008a0027801e8009e0082002781658009e08de) (ReplayFast.packedGroup 2 0xbc319c002f0a25000bc0004002f02c9000bc000c002f06bd000bc0f7c002f03e3000bc0f9c002f05e5000bc1a1c002f066f000bc1b64002f05c7000bc0f74002f0a67000bc2314002f06f1000bc2a6c002f0af9000bc0fa4002f03e5000bc0f84002f060d000bc0924002f03eb000bc0fbc002f))))
def a16 : List (Nat × Nat) := [(1,0xe203e0100041), (2,0x38a09903f81c008203f), (6,0x7e83e01c008003c81c0082030), (7,0xa0026410004101f80ec070030), (8,0x5001c80d404202000e004101f80ec070030), (11,0x14107e03e013208003c81c00c2041), (15,0x1c50b003801000790380134082019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2184c080086059600218681800860036002184038008610da0021848280086106a0021813f80086053e002182dc800860bd20c34800fc319c003f0a25000fc0004003f001f0010c0b24004301010010c0144004306bd0010c0f7c004303e30010c0f9c004305e50010c19fc0043068b0010c19bc004306910010c2be4004303e90010c0f94004303e10010c2924004306f10010c183c004303eb0010c0fbc004309810010c10040043001b0010c0b2c004300210013c09fc004f08450626400860806002185128008600020021835e8008607be002181f18008607ce00218633800860bca0021836c800860ffe00218337800860d0e002181258008610da0021854d8008615f2002181f48008607ca002181f0800860c1a0021809b8008619b200218646800860f66002180bf8008612ee029e800fc0404003f0a25000fc0004003f06bd000fc0f7c003f03e3000fc0f9c003f0c67000fc1794003f0687000fc19bc003f06d9000fc1bc4003f060f000fc2a6c003f0af9000fc0fa4003f03e5000fc0f84003f060d000fc092c003f03eb000fc0fbc003f039b000fc007c004301f50010c04ec004308e70010c23a400430d530010c340c0595001f80808007e00a2001f85128007e0002001f835e8007e07be001f81f18007e07ce001f86338007e0bca001f833f8007e0d16001f83378007e0d22001f857c8007e07d2001f81f28007e07c2001f85248007e0de2001f83078007e1536001f83068007e0496001f81f58007e07de001f84c08007e0802001f82018007e0036001f81658007e1912001f813f8007e108a0c4c800dc0fcc00370431000dc160c0037056b000dc136c003704d9000dc039c003700e9000dc33ec083500058006800160662000580018001600020005863380016144a0005800d8001605920005819b80016000a001f800f82d32000b0a250002c0004000b06bd0002c0f7c000b03e30002c0f9c000b0c670002c1794000b06870002c19bc000b06d90002c171c000b03dd0002c299c000b08c50002c2a6c000b0af90002c0fa4000b03e50002c0f84000b060d0002c092c000b02190002c0014004302cb0010c0084004f04030013c31241691002185128008600020021835e8008607be002181f18008607ce00218633800860bca0021833780086000a0021816580086101a00218343800860db20021854d8008615f2002181f48008607ca002181f0800860c1a002181258008610da002186088008604fe002180208008619ba029e800fc0404003f0051000fc319c003f0a25000fc0004003f000d000fc006c003f02c9000fc1af4003f03df000fc0f8c003f03e7000fc000c003f05e5000fc19fc003f0687000fc1a2c003f066f000fc1b64003f0af9000fc0fa4003f03e5000fc0f84003f0a49000fc1bc4003f0a9b000fc1834003f024b000fc0fac003f03ef000fc2604003f001f0010c2404004300210013c07c4004f0b7d0013c2f7c004f027f0013c1a64004f08450013c1354004f04d70013c0814004f0203037240086144a0021854d8008600020021857c8008607d2002181f28008607c200218306800860d7a002181ef8008607c6002181f38008618ce002182f2800860d0e00218480800860cfe0021836c800860d2200218378800860c1e00218125800860492002181f58008607de00218165800861a060021860880086049a0021813f80086150e002182dc8008604720662800fc03f4003f00f1000fc0144003f0c67000fc2894003f0001000fc0b24003f0357000fc0cdc003f06bd000fc0f7c003f03e3000fc0f9c003f0003000fc1794003f067f000fc1a1c003f068b000fc2be4003f03e9000fc0f94003f03e1000fc2924003f06f1000fc0cc4003f0a9b000fc1834003f03eb000fc0fbc003f05c7000fc0f74003f0a67000fc2604003f0401000fc100c003f0c11000fc09fc003f0699000fc2114003f04d5000fc135c003f04fd000fc1e6c003f0349000fc0d0c1345001b80018006e144a001b80008006e0d7a001b81ef8006e07c6001b81f38006e18ce001b82f28006e0d0e001b83378006e0db2001b82e38006e07ba001b85338006e118a001b854d8006e15f2001b81f48006e07ca001b81f08006e0c1a001b81258006e002e001b82008006e0806001b86118006e100e001b84368006e1822001b80088006e03da001b813f8006e19ba0b20800bc06ec002f039b000bc04e4002f0bc3000bc07d4002f08e7000bc2304180d00118512800461536001180008004600060011857c8004607d2001181f28004607c2001183068004603760011809c800460d7a001181ef8004607c6001181f3800460d0e00118337800460db2001181258004618ce001184038004612f200118474800460aca0011852f8004608da06928006c000c001b0a250006c0004001b06bd0006c0f7c001b03e30006c0f9c001b0c670006c1794001b06870006c19bc001b06d90006c171c001b03dd0006c299c001b08c50006c1bc4001b03310006c2a6c001b0af90006c0fa4001b03e50006c0f84001b060d0006c0924001b03eb0006c0fbc001b04310006c1074001b000d0008c0b24002303370008c005c0023025d0008c006c002300af0008c03cc002300ff0008c2d3400230b4f0008c33fc00230011000fc2d24003f02cb000fc107c003f0d3d000fc202c003f0d43013f4006e144a001b80008006e0d7a001b81ef8006e07c6001b81f38006e07d6001b81f78006e0862001b86338006e0de2001b820e8006e0bca001b84c08006e1552001b800f8006e122a05aa800bc319c002f0a25000bc0004002f000d000bc0b24002f0337000bc1af4002f03df000bc0f8c002f03e7000bc0fac002f03ef000bc10c4002f06f1000bc1074002f0003000bc1794002f0687000bc19bc002f06d9000bc171c002f03dd000bc299c002f08c5000bc0cc4002f0a9b000bc2be4002f03e9000bc0f94002f03e1000bc1834002f024b000bc005c00370b4d000dc2d3c00370219000dc001400370b49000dc31240595) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2180108009e101a002780f88009e184e0027820c8009e004e002f813f800be108a0c4c8013c2894004f0a9b0013c0004004f0af90013c0fa4004f03e50013c0f84004f060d0013c0e54004f06bd0013c0f7c004f03e30013c0f9c004f0c670013c1794004f06870013c1a2c004f0aff0013c1a44004f0a490013c183c004f03eb0013c0fbc004f04310013c2d2c004f0b8b0013c0a7c004f041f0013c10bc13210021808080086144a00218000800860d7a002181ef8008607c6002181f38008618ce002182f2800860cfe00218343800860d1600218337800860db2002183488008615f2002181f48008607ca002181f080086149200218378800860c1e002181258008607d6002181f7800860862) (ReplayFast.packedGroup 2 0x7e00ae001f80288007e144a001f80008007e0d7a001f81ef8007e07c6001f81f38007e18ce001f82f28007e0cfe001f83438007e0d16001f83378007e0db2001f857c8007e07d2001f81f28007e07c2001f85248007e0de2001f854d8007e0c1a001f81258007e07d6001f81f78007e1302001f800f800860276))))
def a17 : List (Nat × Nat) := [(2,0x3e013208003c81c0082030), (6,0x3e01c008003c81c0082030), (8,0x1dacd600fd07c038419e099040010407c030), (11,0xfd07203841a80c50608274132084), (13,0x3a01c08d5e17e06a02000fe079032015009e03e), (15,0x38a14107082000f207002080f8060019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6288018c000400630a250018c2be4006303e90018c0f94006303e10018c24140063060b0018c24540063024b0018c0924006306bd0018c0f7c006303e30018c0f9c006309810018c0624006301870018c022c080d001f80578007e0662001f81248007e144a001f80008007e0d7a001f81ef8007e07c6001f81f38007e1302001f855c8007e003e003182e1800c600f200318048826c2003f00f1000fc0384003f03eb000fc0fbc003f068f06a04003601c2000d805780036000a000d8512800361536000d8000800360006000d857c8003607d2000d81f28003607c2000d8306800360496000d835e8003607be000d81f18003607ce000d84c0800360c12000d80068007e116a001f81c28007e14c2001f800f800c60c1600318013800c600620047801a8011e0232004784e78011e0072004782128011e01aa09d6801cc05d4189100358125800d6049200358512800d600020035835e800d607be003581f1800d607ce003581f5800d613020035820c800d605720035858d800d600ba003584348282a006300af0018c092c006302490018c2894006300010018c1af4006303df0018c0f8c006303e70018c26040063024d0018c245400630031001ac0f3c006b03d1001ac022c080d00318125800c6049200318126800c6144a0031854d800c600020031857c800c607d2003181f2800c607c200318306800c61202003181ca800c60d7a003181ef800c607c600318633800c6178600318018800d608ba003582ec800d61086003582b9800d6006600358122800d60ffe00358488800d610660035810f800d61a4200358691800d6181a00358461800d6117a003580ba800d6083e003584e2810920067045d0019c15cc00670af90019c0fa4006703e50019c0f84006700010019c2894006708430019c170c0067024b0019c09240067024d0019c0404006700e10019c02bc006706bd0019c0f7c006703e30019c0f9c00670d0b0019c0fdc0067021f0019c028c006708350019c20cc006709890019c1094006702390019c19ac185d00318125800c6049200318126800c6122a00318057800c6144a0031854d800c600020031857c800c607d2003181f2800c607c200318306800c60d7a003181ef800c607c6003181f3800c607d6003181f7800c607e20031833f800c60b5600318203800c608220031830e800c6040600318017800c60ae600318018800ce07ee003384a0800ce032e003380ca81202006300af0018c00bc006305730018c2894006300010018c1af4006303df0018c0f8c006303e70018c19fc006306910018c0404006300fd0018c03c4006300e10018c014400630a9b0018c2be4006303e90018c0f94006303e10018c1834006303eb0018c0fbc006309810018c188c0063069d0018c156c006303c10018c2bdc006308050018c0814006303f50018c1b84006305b10018c0f64006304350018c30f4006304d90018c06d4006300f7029e400be0492002f8512800be0002002f835e800be07be002f81f1800be07ce002f81f5800be07de002f8218800be1302002f820e800be0e7e002f8441800be01260d1e8013c0e14004f0a250013c2a6c004f00010013c2be4004f03e90013c0f94004f03e10013c1834004f06c30013c1e8c14b1001f85128007e1536001f80008007e0006001f857c8007e07d2001f81f28007e07c2001f83068007e1202001f80708007e0492001f835e8007e07be001f81f18007e07ce001f84c08007e120a001f83c18007e1a4e001f808c8007e16fa09ce8006c0384001b00050006c000c001b0af90006c0fa4001b03e50006c0f84001b02490006c2894001b00010006c1af4001b03df0006c0f8c001b03e70006c319c001b04010006c100c001b07830006c0464001b000d000fc182c003f001f0013c1174004f05d90013c170c004f043f0013c01e4004f09d10013c1a7c004f0cf50013c3514004f04250013c1084004f0ba302114007e144a001f80008007e0d7a001f81ef8007e07c6001f81f38007e1316001f81248007e01c2001f83c18007e015e001f80288007e1536001f857c8007e07d2001f81f28007e07c2001f83068007e1302001f83478007e1a52001f85388007e0ef6001f85548007e142a001f83638007e0792001f861e8007e0dd6001f81dc8007e044a001f80358007e00e6001f81568007e0c56001f826b8007e0516001f810182d1a001b09810006c000c001b00050006c2894001b00010006c1af4001b03df0006c0f8c001b03e70006c0384001b04010006c0464001b02490006c1e0c001b0d270006c273c001b04030006c016c001b0a9b0006c2be4001b03e90006c0f94001b03e10006c1834001b024b0006c2e3c001b01350006c3234001b04250006c107c001b00d50006c1b74001b03330006c30ac001b07b30006c1e84001b000d000fc170c003f03c7000fc0f0c003f095d0431400360492000d8200800360f06000d8693800360806000d81f880036137a000d85598101a000b03310002c2894000b0a9b0002c0004000b00030002c2be4000b03e90002c0f94000b03e10002c1834000b024b0002c1af4000b03df0002c0f8c000b03e70002c319c000b05e50002c1b64000b066f0002c1a1c000b000d0002c0014003f025d000fc0084003f001f0013c2d34004f0b1d0013c231c004f03370013c04ec004f08e9016440086144a00218000800860d7a002181ef8008607c6002181f38008618ce002182f2800860cde0021836c800860b8e002181ee8008614ce00218462800860de20021854d8008615f2002181f48008607ca002181f0800860c1a002180108009e0806002781ca8009e11da002785a48009e1a36002781658009e10160027813f8009e03e20aea8010c086400430a250010c0004004306bd0010c0f7c004303e30010c0f9c00430c670010c1794004306870010c19bc004306d90010c2a6c00430af90010c0fa4004303e50010c0f840043060d0010c092c004308070010c21b400430c5f0010c09fc004300410010c3374053d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x49802b801260092004b83a58012e1246004b84028012e08d6004b82278318a00930a250024c0004009306bd0024c0f7c009303e30024c0f9c009306910024c03c4009300e10024c0cc40093073f0024c024400930d050024c22c40093080502274011e15f2004781f48011e07ca004781f08011e0bf6004783568011e144a004780008011e0d7a004781ef8011e07c6004781f38011e0cfe004783458011e0db2004783488011e0202004780708011e00a2004781f58011e07de004784c08011e0c460047834e8011e0ab6004783bb8011e100a004783708011e0b62004780588011e0176004784ba8011e186a0047861e8011e09b60047832c8011e0512004782378011e084a0047811e8011e03aa) (ReplayFast.packedGroup 2 0x1261302004985128012600020049835e8012607be004981f18012607ce0049833f8012615f2004981f48012607ca004981f080126003e00498482801260c16004981f58012607de004980578012604920049848a801260b560049855e801260d1600498348801260802))))
def a18 : List (Nat × Nat) := [(2,0x1f008003c81c0082030), (6,0x14107c038010007902080f8060018), (15,0x38a14107002000f20710278104060019), (16,0x1c507081c008203f), (19,0x38a0d50608280132041), (23,0x1c08d601c50b00380100079038813408201f), (24,0x1c50b003801aa08003c81c409c041), (25,0xd621c50a083f81c80e006f035019e0c10470210100079038810406001f), (26,0x38a1600700338100079038813808201f), (28,0x3fc1f00e406a03141820af04e8264108041), (35,0x3819ac038a141070033c19208003f81e40e204d02080f806001f), (36,0x35807142820e004001e40e204101f00c005e019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f806e800be015a002f8402800be19e20ab88013c2894004f00010013c1af4004f03df0013c0f8c004f03e70013c1a1c004f066f0013c1b64004f02190013c2a6c004f0af90013c0fa4004f03e50013c0f84004f060d0013c003c004f001f0013c182c004f003d0013c0104004f004902124007e0496001f85618007e0806001f85e18007e120208d8800ec0034003b0005000ec0cc4003b0003000ec2be4003b03e9000ec0f94003b03e1000ec2894003b0001000ec1af4003b03df000ec0f8c003b0981000ec2d34003b0b1d000ec2aac003b0321000ec0c8c003b0325000ec231c003b0333000ec0cdc003b0335000ec2414003b0915000ec107c003b0423000ec22f4003b060b000ec02ec003b001d000fc007c004f05c30013c0244004f0bb90013c137c004f046f0013c03b4004f00ef0013c05cc004f03730013c0dec004f04c10013c139c004f02030013c082402d1001f805d8007e0662001f85128007e1536001f80008007e15f2001f81f48007e07ca001f81f08007e0c1a001f835e8007e07be001f81f18007e07ce001f81f58007e07de001f83488007e0db2001f83378007e0d16001f83438007e0b56001f83de8007e084a001f80438007e10a6001f82258007e14f6001f85d98007e08d6001f80488248a003b0005000ec2894003b0001000ec1af4003b0003000ec2be4003b03e9000ec0f94003b000d000ec2c74003b0331000ec2d34003b0335000ec22f4003b00bb000ec108c003b03df000ec0f8c003b0333000ec107c003b0aab000ec2454003b0337000ec0c84003b0a9b000ec0f84003b060d000ec092c003b0249000ec0f9c003b0981000ec1824003b08b5000ec0d8c003b0385000ec2984003b0027000ec1644003b0719000ec2404003b0b81000ec11bc003b001d000fc1174003f05c3000fc15cc003f03f5000fc1bdc003f0b1f000fc25ec003f088f000fc2204003f08f3000fc0e74003f0463000fc0a94003f0c43000fc0eac0f59001d81ef8007607c6001d820f8007607ce001d81f58007607de001d8348800760b56001d85e380076010e001d800e81bea001b00050006c2894001b0a9b0006c0004001b00030006c2be4001b03e90006c0f94001b03e10006c1834001b06bd0006c0f7c001b03e30006c0f9c001b03eb0006c02bc001b000d000fc0864003f0047000fc1824003f001f0017c2414005f04010017c2454005f00310017c0194005f060b0017c0e54005f08ed0017c00f4005f00410017c00dc005f00350017c11bc005f04250017c107c005f0d3f0017c0dec005f08f70017c26cc005f03f70017c0ac4005f071b0017c15cc005f03c50017c00cc005f002f02074011e001a0047810c8011e01c2004780578011e000a004785128011e1536004780008011e00060047857c8011e07d2004781f28011e07c2004783068011e0d7a004781ef8011e07c6004781f38011e008e005d830580176008a005d801e801760082005d801b8017608de005d821280176083e005d81b9801760092005d822e801760ae6005d81fb80176199e005d85b0801760ff2005d8546800c20093024b0024c2be4009303e90024c289400930a9b0024c0004009303e50024c0f840093060d0024c1af4009303df0024c115c009303e30024c107c0093046f0024c0f9c0093066f0024c1a1c00930b810024c331c0805004780068011e0432004780708011e000a004785128011e1536004780008011e00060047857c8011e07d2004781f28011e07c2004783068011e04920047835e8011e07be004781f18011e07ce004784828011e0f060047808c8011e1a4e004780238012608ba004982ec801260b860049821f8012600f2004986158012618020049834f8012615860049845e8100a008f02490023c2414008f07830023c2894008f0a9b0023c0004008f0af90023c0fa4008f03e50023c0f84008f060d0023c04d4008f02190023c092c008f06bd0023c0f7c008f03e30023c0f9c008f03eb0023c0fbc008f06870023c1a3c008f0d290023c229c008f0a710023c100c008f05890023c2d24008f0bc3052d4003601fa000d807880036015e000d802b80036009a000d8002800360662000d80018003615f2000d81f48003607ca000d81f0800360492000d8512800360002000d835e8003607be000d81f18003607ce000d84c080036001a0047800f8011e120a004782008011e122a004783058011e006a004780188011e00ca004780238012608ba004982ec801260b8600498421801260ae60049804880126159200498025801260092005d802d801760ffe005d840180176084a005d80ba8017600ba006b8606801ae14f2006b81ab81d8a008f00030023c2894008f00010023c1af4008f03df0023c0f8c008f03e70023c1a1c008d0065800080196144a0065857c8019607d2006581f28019607c200658482801960c160065848a801960d7a006581ef8019607c6006581f3801961302006581e78019607a2006580458101a00bb0803002ec117400bb0573002ec2be400bb03e9002ec0f9400bb03e1002ec000400bb0a25002ec210c00bb0401002ec092c00bb0249002ec319c00bb090b002ec20d400bb03f5002ec087c1a41005b85128016e0002005b835e8016e089e005b84e08016e13b208bc8025c0c540097030b02614012608ba004982b9801260b860049808080126015e004985128012600020049835e8012607be004981f18012607ce004984c08012607ee0049841f80126014609a88023c000c008f00050023c02bc008f000d0023c007c008f00310023c0004008f0a250023c2be4008f03e90023c0f94008f03e10023c2414008f060b0023c00d4008f09150023c1004008f02490023c1af4008f03df0023c0f8c008f03e70023c0fac008f03ef0023c319c008f09810023c0fc4008f06d90023c19fc008f05ab0023c101c008f0abd0023c15cc008f00470024c0fdc009307ff0024c200c009309110024c0124009704250025c242c0097071b0025c2224009701750025c209c142d) (ReplayFast.packedGroup 3 0x3e10018c000400630a250018c0cc4006300270018c1824006306bd0018c0f7c006303e30018c0f9c0063066f0018c319c006304250018c2d24006306850018c2c540063003b0018c2f8c1369002f8512800be0002002f835e800be07be002f81f1800be07ce002f8482800be0d1e002f857c800be07d2002f81f2800be07c2002f8198800be004e002f8304800be0d0e002f8337800be0db2002f810c800be1536002f8306800be0492002f84c0800be0806002f85a7800be0ff6002f8404800be0e4a002f8190800be0666002f819a800be025e002f820f800be0846002f850c800be08de002f8342800be0076002f80a5800be106e002f840f800be0176002f8104800be0f9a002f8273800be06a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f8000800be144a002f8198800be001a002f800e800be004e002f8304800be0d7a002f81ef800be07c6002f81f3800be0d0e002f8337800be0db2002f8002800be18ce002f8482800be005e00318476800c600620033869e800ce07ee09b48018c000c006300050018c00340063001d0018c00bc006309050018c2be4006303e90018c0f940063) (ReplayFast.packedGroup 0 0xbe0006002f857c800be07d2002f81f2800be07c2))))
def a19 : List (Nat × Nat) := [(6,0x5041f00e004001e4082030), (14,0x3e01c008003c810407c030), (15,0xe283901a80be04f8274132084), (19,0x6b00e2850013208002080fc070030), (23,0x35803e01c009f04001e4082030), (36,0x358071415e09902080fc074036), (37,0x4600b004501c0080032005), (45,0xeac7032fd155025c0c1038819008203e01800bc03e004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1000bc0014002f0401000bc34a4002f068f000bc29c4002f0589000bc19bc002f0687000bc1b64002f024b000bc0034002f0403000bc21b4002f0807000bc003c002f0057000bc0144002f068b000bc0fc4002f0a9b000bc1834002f0981000bc284c002f00d5000bc004c002f06dd000bc26e4002f04cd000bc1a5c002f0acb000bc101c002f01bb000bc08dc002f01ed000bc11fc002f055f000bc077c126d001185128004600020011835e8004607be001181f18004607ce001181f58004607de00118001800460d220011807080046000a00118200800461a52001183478004614e2001182c480046080600118080800460cfe001180068004615360011857c8004607d2001181f28004607c2001183068004618be001180088005e084a001780bf8005e02f60017832e8005e1376001781fb8005e08de001782b5825d200230a250008c2a6c002300010008c000c00230af90008c0fa4002303e50008c0f840023060d0008c0034002301370008c1af4002303df0008c0f8c002303e70008c0fac002303ef0008c1a44002300e10008c0014002304010008c34a40023068f0008c29c4002305890008c19bc002306870008c1b640023024b0008c100c0023086d0008c201c002301010008c03c40023067f0008c0fc4002303310008c171c002303dd0008c299c00230c670008c0354002306dd0008c26e4002304070008c157400230c890008c0894002309370008c29f4002309bb0008c22c4002302270008c15ac00230bf70008c03a411c9000f80708003e0006000f85128003e0002000f835e8003e07be000f81f18003e07ce000f83438003e0cde000f836c8003e001a000f80028003e1536000f857c8003e07d2000f81f28003e07c2000f83068003e0496000f81248003e18ce000f81b18003e0272000f800780046002e00118480800460022002f8126800be137a002f8464800be01aa002f801c81092002303df0008c0f8c002303e70008c1b64002303f10008c245400230a870008c16ac002304070008c08e40023097d0008c112c002300bb02104003e0002000f85128003e0006000f857c8003e07d2000f81f28003e07c2000f80708003e001e001183058004601fa001180788004600a20011835e8004607be001181f18004607ce0011834880046001a00118002800460662001181f58004607de001186338004613020011820080046080600118347800461a5200118538800460b1200118008800be07ea002f84dc800be1522002f819b800be06ae002f8039800be09aa002f826b800be09fa002f800e800be11ca002f81aa800be0e06002f83ed81de2003b0343000ec0d2409e1000f80018003e144a000f80008003e0d7a000f81ef8003e07c6000f81f38003e0d0e000f83378003e0db2000f83488003e001a000f80028003e1536000f857c8003e07d2000f81f28003e07c2000f83068003e07d6000f81f78003e120a000f86088003e003e000f83478003e1a52000f82018003e14e2000f80bb8003e0b12000f868780fda001b00050006c0cc4001b0a250006c2a6c001b00010006c000c001b0af90006c0fa4001b03e50006c0f84001b060d0006c092c001b02490006c1af4001b03df0006c0f8c001b000d0007c0074001f02190007c00bc001f045d0007c170c001f05730007c003c006706090019c024400670033001ac182c006b0045001ac00f4006b0041001ac00dc006b03f7001ac11bc006b0425001ac107c006b0035001dc23dc00770d4d001dc0da40077018b001dc0e841a910035822e800d60ae6003582ec800d6000600358124800d6144a00358000800d60d7a003581ef800d607c6003581f3800d6130200358200800d60806003585b1800d600f2003584d8800d607ea00358072800d602320cf28019c00bc006705c30019c000c00670af90019c0fa4006703e50019c0f84006700010019c28940067000f0019c1824006700910019c17640067045d0019c0074006702190019c0034006700050019c0cc400670a9b0019c1834006702490019c1af4006703df0019c0f8c006703e70019c2604006709050019c26ac006700790019c26c4006700ab0019c039400670cf10019c1e0c00670d450019c02ec0067043f0019c22f400670c2b0019c100c00670b4f0019c1fec006708090019c1c94006703230019c04bc006704970019c080c0981000f80178003e08ba000f82b98003e003a000f810c8003e001a000f80028003e0662000f85128003e1536000f80008003e0006000f857c8003e07d2000f81f28003e07c2000f83068003e0496000f835e8003e07be000f81f18003e07ce000f8007800ce083e00338019800d60c1600358022800d6007a00358020800d607ee00358237800d608ae00358212800d61016003581b9800d6199e003585b0800d60ff20035847a800d61a9600308019c289400670a9b0019c000400670af90019c0fa4006703e50019c0f840067060d0019c1af4006703df0019c0f8c0067041f0019c0e3c006705c30019c08640067024b0019c0f9c006709810019c2414006701350019c1d54006701270019c12f40067001f0019c20240067022f0019c0f3c0067078b0019c115c006704030019c1dbc0067003f0019c2adc00670ae90158400be003a002f810c800be001a002f8002800be0662002f8512800be1536002f8000800be0006002f857c800be07d2002f81f2800be07c2002f8306800be0d7a002f81ef800be07c6002f81f3800be07d6002f81f7800be1302002f836c800be0cde002f8343800be0cfe002f8013800be0c12002f8017800ce0c1600338022800ce007a00338020800ce006e00338237800ce084a0033820f800ce06e6003384cc800ce0e32003380a2800ce0062003386a6800ce12de0033845d800ce07ee00338162800ce047a00338101800ce0ae60033839f800ce0c3e07428018c289400630a9b0018c000400630af90018c0fa4006303e50018c0f840063060d0018c1af4006304030018c2d3c00630ca30018c0cd40845) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1180708004600a20011835e8004607be001181f18004607ce00118343800460cde0011836c800460d22001181f880046001a0011800280046153600118306800460496001181f58004607de0011820080046080600118347800461a52001184038004610da00118538800460b12001180088005e0c160017800b80066084a0019801780066002a001984d78006613720019826680066080e001980dd8006603da0019811b800660abe0019823f8006603be0936800ac2894002b0001000ac1af4002b03df000ac0f8c002b03e7000ac1a1c002b068b000ac19bc002b06d9000ac1a44002b0a9b000ac2be4002b03e9000ac0f94002b03e1000ac1834002b0981000ac01c4002b0073000ac18b4002b05f3000ac1354002b04d7000ac11bc002b0015000cc2bc40033041f000cc15a4003300190019c23940067034b042b400be144a002f8000800be0d7a002f81ef800be07c6002f81f3800be07d6002f81f7800be0d22002f8200800be1a52002f8347800be14e2002f82c4800be0cfe002f81f8800be15f2002f81f4800be07ca002f8125800be0cba002f8456800be07ee002f84d7800be0d3e002f8266800be0e62002f82d5800be080e002f8210800be018e002f8237800be0846002f81be800be027a002f80ad81ba2002f0001000bc2894002f0003000bc2be4002f03e9000bc0f94002f03e1000bc0044002f060b000bc1af4002f03df000bc0f8c002f03e7000bc0fac002f03ef000bc1a44002f) (ReplayFast.packedGroup 1 0xf80018003e15f2000f81f48003e07ca000f81f08003e0002000f85128003e001e00118304800460202))))
def a20 : List (Nat × Nat) := [(6,0x1f00e004001e4082030), (7,0x6b00a083e018008003c810407c030), (10,0x1ac038a11e06f034019e0af03781a80cc04f02080f803e019), (14,0x5f010007d03a016c07801b), (24,0x1c50a003901800be05d82dc15e0840400104070030)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358306800d60276003581ca800d601c20035822e800d60ae600358125800d604920035835e800d61a16003581fb800d6043e00358686800d60cd600358019800d607ea003580fa800d60eb208e68019c03f4006700f10019c0cc4006703370019c0d5c006706370019c1774006708630019c039c08c90019800080066144a0019857c8006607d2001981f28006607c200198482800660c160019802b800661086001982ec8006608ba0019835e8006607be001981f18006607ce0019800c800ce005e00338117800ce079e003381e8800ce12a6005a8017c1174005f05730017c21fc005f03f50017c2414005f0a250017c2a6c005f00010017c2be4005f03e90017c0f94005f03e10017c1834005f013b0017c092c005f02490017c1af4005f03df0017c0f8c005f03e70017c319c005f0d210017c008c005f021f0017c21ac137d002380f88008e0276002381ca8008e038a002383528008e1226002385b58309a00330001000cc289400330af9000cc0fa4003303e5000cc0f8400330905000cc182c00330915000cc0404003300e1000cc015c0033045d000cc15cc00330843000cc176400330a9b000cc18340033024b000cc0924003306bd000cc342c003303f7000cc34340033066b000cc016c003306ed000cc017c00330a73000cc176c0e21001180708004600060011857c8004607d2001181f28004607c20011800080046144a0011800780046108600118351800460bb20011822e80046001a001180028004615360011830680046049600118124800460d7a001181ef8004607c6001181f380046080200118201800460f060011808c800461a4e0011821f80046100e001186158004610da00118008800660c160019800c8008e084a00238011800be005e003384db800ce03da003380bc800ce02fa003385eb800ce19ee00338237800ce0c12003380378264a005f04030017c1004005f00fd0017c03c4005f00510017c1174005f05730017c0cc4005f02490017c2604005f0cf50017c0fd4005f067d0017c01bc005f03370017c0d5c005f04d50017c135c005f001d0017c13f4005f056f0017c0cec005f034104b84008e0202002380788008e08ba002382b98008e0662002385128008e1536002380008008e15f2002381f48008e07ca002381f08008e0c1a002381258008e04920023835e8008e07be002381f18008e07ce002385088008e07ee002383988008e1862002382378008e1096002385788008e1196041e800cc17640033045d000cc100400330249000cc038400330783000cc10fc00330403000cc015c0033004d000cc15cc00330af9000cc0fa4003303e5000cc0f8400330001000cc289400330843000cc0cc400330a9b000cc18340033024b000cc1af4003303df000cc0f8c003303e7000cc260400330acd000cc004c003307ff000cc1324003300190011c0fd4004701bb0011c07b4004704b50011c2f5c00470ac70011c08940047004b03044006601fa001980788006601c20019802b8006606620019819b8006606ae00198547800660d2a0c3e8008c1004002300e10008c2894002300010008c1af4002303df0008c0f8c002303e70008c17640023045d0008c0924002307830008c10fc00230c2b0008c100c002301010008c03c4002300590008c015c002305730008c0cc400230a9b0008c2be4002303e90008c0f94002303e10008c1834002301370008c202400230011000cc109400330597000cc05fc0033017b000cc107c003303f7000cc11bc003307a1000cc1da400330c31000cc21240ebd00118512800461536001180008004615f2001181f48004607ca001181f0800460c1a0011809b800460806001182008004608ba001182b980046049600118124800460d7a001181ef8004607c60011863380046174e001181fb800460f66001184ce8004619120011823780046083e0011867a800460cfa0c148007c0034001f00050007c0cc4001f0a250007c2a6c001f00010007c000c001f0af90007c0fa4001f03e50007c0f84001f060d0007c092c001f06bd0007c0f7c001f03e30007c0f9c001f03eb0007c0fbc001f06910007c1b64001f066f0007c1a2c001f06870007c003c00230b4d0008c2c7400230aab0008c0c84002308c70008c0ccc002303370008c0cd40023013b0008c241400230d070008c23a40023041f0008c0a140023024f0008c22f40023060b0008c1094002306ad0008c1ddc002300bb0008c021c0023046b0008c214c14f5000f80018003e144a000f80008003e0d7a000f81ef8003e07c6000f81f38003e0cde000f836c8003e0d22000f80068003e000a000f857c8003e07d2000f81f28003e0496000f81248003e07d6000f81f78003e01c2000f80788003e01fa000f80078004600220019834780066049a001986948006614e200198463800660b120019800b80066084a0019800c8008e101a002380f88008e1016002380ba8008e1a66002382468008e181a0023845e8008e047a0b8c800cc289400330001000cc1af4003303df000cc0f8c003303e7000cc0fac003303ef000cc000c00330691000cc0044003300e1000cc00140033068f000cc29c400330d29000cc16240033024b000cc09240033000f000cc0934003306d9000cc343c07ed001785128005e00020017835e8005e07be001781f18005e07ce001783478005e15f2001781f48005e07ca0017806a8005e185a0017834f822f200230a250008c2a6c002300010008c000c00230af90008c0fa4002303e50008c0f840023060d0008c00340023000f0008c04ec002300e10008c0154002306bd0008c0f7c002303e30008c0f9c002306870008c19bc002306d90008c1a44002303f10008c0014002303310008c092c002302490008c0fac002303ef0008c2454002304190008c16ac002304070008c21b400230d070008c23a400230b910008c1094002308410008c112c002300b10008c02ec002308bd0008c2fc4002307530008c01a4002300670008c125400230be70008c008c0b11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3e90019c0f94006703e10019c1834006703950019c1af4006703df0019c0f8c00670b8b0019c23f40067041f0019c07fc131d002f81ca800be01c2002f822e800be0ae6002f8512800be0002002f835e800be1a16002f81fb800be043e002f8019800be11ce03f4800cc03f40033045d000cc15cc00330af9000cc0fa40033024b000cc092400330a25000cc0004003306bd000cc0f7c003303e3000cc0f9c00330905000cc2454003300190017c1094005f00350017c21fc005f01f10017c05d4005f002f001dc0fd4007703cf001dc0f440077018b001dc1e1c00770337001dc0a94007701d7001dc1f9c0077024103ed400d6144a0035854d800d600020035857c800d607d2003581f2800d607c2) (ReplayFast.packedGroup 2 0x4e0bb20013822e8004e0492001383c18004e087e0013857c8004e07d2001381f28004e07c2001380008004e144a001384218004e0d7a001381ef8004e07c6001380198004e0c1600138009800d6131e003585428107a00670a250019c2a6c006700010019c2be40067))))
def a21 : List (Nat × Nat) := [(7,0x1ac01f008003c810407c030), (8,0xa083e018008003c810407c030), (9,0x35887142e013609704a023c0ff06f035018208404001c409e04101f00e006002f), (11,0x1ac038a17006082000f2071027810406002f), (12,0x35887142820e106082000f2071027010407c030), (17,0x7f83901c20cf062830413c09d), (23,0x6b10a083f81c20d406082741000790388190082030)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1780008005e15f2001781f48005e07ca001781f08005e0c1a001781258005e04920017835e8005e07be001781f18005e07ce001783c18005e0232001786938005e087e001784038005e1856001784368005e002e001981fb800660ffe0019866c800660c16001980208006619ba0424800bc2894002f0a9b000bc0004002f0af9000bc0fa4002f03e5000bc0f84002f060d000bc1af4002f03df000bc010c002f0c5b02124004e0432001381988004e144a0013854d8004e00020013857c8004e07d2001381f28004e07c2001383068004e0d7a001381ef8004e07c6001381f38004e0db2001383378004e0d0e001380088004e118e001382018004e0026001780708005e01c60017800b800661a76001980f880066101a001983058006614da001984778006600820019840581092002f0a25000bc0004002f06bd000bc0f7c002f03e3000bc0f9c002f03eb000bc0044002f0419000bc1a3c002f0403000bc23b4002f0a9b000bc2be4002f03e9000bc0f94002f03e1000bc1834002f0395000bc1a1c002f068b000bc1a44002f0219000bc0fbc002f065d000bc0fdc002f0573000bc2274002f0d1b000bc182c002f0b21000bc00f4002f0037000bc22fc002f0845000bc11bc002f041f000bc3194002f0373000bc26640815001385128004e00020013835e8004e07be001381f18004e07ce001381f58004e00220013820c8004e0d1e001382018004e11da001383438004e0cde0013836c8004e0d220013854d8004e15f2001381f48004e07ca001381f08004e0c1a001381f78004e1a520013800b8004e14e2001382c48004e084a001381fb8004e1696001384058004e03e2001385758182a00230a250008c0004002306bd0008c0f7c002303e30008c0f9c002306870008c19bc002306d90008c086400230a9b0008c2be4002303e90008c0f94002303e10008c18340023024b0008c317c002308070008c21b40023060b0008c010400230cdd02124003e001a000f81988003e144a000f854d8003e0002000f80018003e15f2000f81f48003e07ca000f81f08003e0c1a000f81258003e0d7a000f80078004608ba001182b9800460022001385a68004e163a001385558004e042e001384638004e066e0013819a8004e0276001384828004e07ea001382118004e0376001380fa8004e10fe0013858f8004e12e6001383798004e0eb2001385bd80e720023000f0008c1174002305730008c17640023000d0008c0014002303310008c289400230a9b0008c0004002300030008c2be4002303e90008c0f94002303e10008c18340023024b0008c0924002306bd0008c0f7c002303e30008c0f9c002300510008c014c002300570008c0164002300e10008c03c4002300fd0008c0044002700190009c0934002707830009c0464002708c70009c349c0027043f0009c30ac0027002f0009c07c40027080d0009c004c006704250019c2e74006701750019c292c006703f50019c11bc006703570019c315c0f29) (ReplayFast.packedGroup 3 0x1780098005e08ba001782b98005e0432001781988005e144a0017854d8005e00020017857c8005e07d2001781f28005e07c2001783068005e0d7a001781ef8005e07c6001782018005e002e0019807080066169e001985b1800660666001981fa80066083e001980dd800660032002f81fb800be03da002f84b0800be0f72002f81db81d8200330219000cc289400330a9b000cc000400330af9000cc0fa4003303e5000cc0f840033060d000cc092c003306bd000cc0f7c00330045000cc010c0033060b000cc109400330137000cc045c0033075504084005e0006001782018005e0802001780028005e001a001780078005e00260017822e8005e0ae6001782ec8005e0432001785128005e1536))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x60d0002c092c000b06bd0002c0f7c000b03e30002c0014001b000d0007c003c002702190009c004c002f045d000bc15cc002f0017000cc23b400330b49000cc0fdc003308f7000cc07c400330b4b000cc182c0033003d000cc00dc0033046f000cc107c00330373000cc22e400330d4d000cc2c2c10a9001780018005e000a001780068005e001e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd815f800360596000d8348800360cde000d833f800361552000d80818006a000b0a250002c2a6c000b00010002c000c000b0af90002c0fa4000b03e50002c0f84000b) (ReplayFast.packedGroup 0 0x360c1e000d82f2800360de2))))))
def a22 : List (Nat × Nat) := [(2,0xf804001e4082030), (6,0xd5e65d0e283f81e00e004802000f207002780f8040010), (8,0xd601c5070833c08203f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1743 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1743 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1743 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1743 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1743 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1743 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1743 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1743 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1743 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1743 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1743 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1743 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1743 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1743 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1743 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1743 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1743 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1743 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1743 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1743 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1743 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1743 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1743 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1743 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1743 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1743 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1743 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1743 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1743 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1743 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1743 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1743 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1743 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1743 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1743 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1743 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1743 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1743 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1743 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1743 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1743 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1743 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1743 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1743 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1743 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1743 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1743 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1743 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1743 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1743 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1743 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1743 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1743 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1743 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1743 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1743 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1743 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1743 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1743 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1743 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1743 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1743 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1743 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1743 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1743 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1743 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1743 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1743 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1743 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1743 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1743 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1743 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1743 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1743 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1743 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1743 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1743 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1743 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1743 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1743 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1743 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1743 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1743 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1743 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1743 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1743 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1743 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1743 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1743 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1743 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1743 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1743 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1743 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1743 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1743 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1743 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1743 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1743 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1743 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1743 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1743 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1743 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1743 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1743 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1743 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1743 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1743 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1743 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1743 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1743 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1743 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1743 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1743 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1743 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1743 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1743 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1743 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1743 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1743 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1743 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1743 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1743 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1743 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1743 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1743 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1743 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1743 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1743 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1743 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1743 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1743 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1743 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1743 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1743 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1743 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1743 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1743 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1743 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1743 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1743 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1743 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1743 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1743 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1743 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1743 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1743 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1743 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1743 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1743 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1743 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1743 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1743 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1743 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 13, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1743 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9805) : outRef i%2≠0 → outRef i/2<1743 ∧ newAt (outRef i/2)=i := by
  by_cases he0_77 : i<4928
  · by_cases he0_38 : i<2432
    · by_cases he0_19 : i<1216
      · by_cases he0_9 : i<576
        · by_cases he0_4 : i<256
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
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
          · by_cases he4_6 : i<384
            · by_cases he4_5 : i<320
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
            · by_cases he6_7 : i<448
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
              · by_cases he7_8 : i<512
                · have h := routePg7 ⟨i-448,by omega⟩
                  rw [show 448+(i-448)=i by omega] at h
                  exact h
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
        · by_cases he9_14 : i<896
          · by_cases he9_11 : i<704
            · by_cases he9_10 : i<640
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases he11_12 : i<768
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
          · by_cases he14_16 : i<1024
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · by_cases he17_18 : i<1152
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
      · by_cases he19_28 : i<1792
        · by_cases he19_23 : i<1472
          · by_cases he19_21 : i<1344
            · by_cases he19_20 : i<1280
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
          · by_cases he23_25 : i<1600
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · by_cases he26_27 : i<1728
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
                · have h := routePg27 ⟨i-1728,by omega⟩
                  rw [show 1728+(i-1728)=i by omega] at h
                  exact h
        · by_cases he28_33 : i<2112
          · by_cases he28_30 : i<1920
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · by_cases he31_32 : i<2048
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
          · by_cases he33_35 : i<2240
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · by_cases he36_37 : i<2368
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
                · have h := routePg37 ⟨i-2368,by omega⟩
                  rw [show 2368+(i-2368)=i by omega] at h
                  exact h
    · by_cases he38_57 : i<3648
      · by_cases he38_47 : i<3008
        · by_cases he38_42 : i<2688
          · by_cases he38_40 : i<2560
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
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
          · by_cases he42_44 : i<2816
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · by_cases he45_46 : i<2944
                · have h := routePg45 ⟨i-2880,by omega⟩
                  rw [show 2880+(i-2880)=i by omega] at h
                  exact h
                · have h := routePg46 ⟨i-2944,by omega⟩
                  rw [show 2944+(i-2944)=i by omega] at h
                  exact h
        · by_cases he47_52 : i<3328
          · by_cases he47_49 : i<3136
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
            · by_cases he49_50 : i<3200
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · by_cases he50_51 : i<3264
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · by_cases he55_56 : i<3584
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
      · by_cases he57_67 : i<4288
        · by_cases he57_62 : i<3968
          · by_cases he57_59 : i<3776
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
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
          · by_cases he62_64 : i<4096
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
            · by_cases he64_65 : i<4160
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · by_cases he65_66 : i<4224
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
        · by_cases he67_72 : i<4608
          · by_cases he67_69 : i<4416
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · by_cases he70_71 : i<4544
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
          · by_cases he72_74 : i<4736
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · by_cases he75_76 : i<4864
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
                · have h := routePg76 ⟨i-4864,by omega⟩
                  rw [show 4864+(i-4864)=i by omega] at h
                  exact h
  · by_cases he77_115 : i<7360
    · by_cases he77_96 : i<6144
      · by_cases he77_86 : i<5504
        · by_cases he77_81 : i<5184
          · by_cases he77_79 : i<5056
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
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
          · by_cases he81_83 : i<5312
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · by_cases he84_85 : i<5440
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
        · by_cases he86_91 : i<5824
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · by_cases he89_90 : i<5760
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
          · by_cases he91_93 : i<5952
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · by_cases he94_95 : i<6080
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
      · by_cases he96_105 : i<6720
        · by_cases he96_100 : i<6400
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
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
        · by_cases he105_110 : i<7040
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · by_cases he108_109 : i<6976
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · by_cases he113_114 : i<7296
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
    · by_cases he115_134 : i<8576
      · by_cases he115_124 : i<7936
        · by_cases he115_119 : i<7616
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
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
        · by_cases he124_129 : i<8256
          · by_cases he124_126 : i<8064
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · by_cases he127_128 : i<8192
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
          · by_cases he129_131 : i<8384
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · by_cases he132_133 : i<8512
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
      · by_cases he134_144 : i<9216
        · by_cases he134_139 : i<8896
          · by_cases he134_136 : i<8704
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · by_cases he137_138 : i<8832
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
          · by_cases he139_141 : i<9024
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · by_cases he142_143 : i<9152
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
        · by_cases he144_149 : i<9536
          · by_cases he144_146 : i<9344
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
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
          · by_cases he149_151 : i<9664
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · by_cases he152_153 : i<9792
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9805 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9805 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9805 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9805 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9805 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9805 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9805 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9805 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9805 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9805 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9805 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9805 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9805 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9805 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9805 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9805 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9805 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9805 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9805 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9805 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9805 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9805 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9805 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9805 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9805 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9805 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9805 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 15, newAt (1728+i.val)<9805 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1743) : newAt i<9805 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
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
    · by_cases he7_10 : i<640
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
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
      · by_cases he17_19 : i<1216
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
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
