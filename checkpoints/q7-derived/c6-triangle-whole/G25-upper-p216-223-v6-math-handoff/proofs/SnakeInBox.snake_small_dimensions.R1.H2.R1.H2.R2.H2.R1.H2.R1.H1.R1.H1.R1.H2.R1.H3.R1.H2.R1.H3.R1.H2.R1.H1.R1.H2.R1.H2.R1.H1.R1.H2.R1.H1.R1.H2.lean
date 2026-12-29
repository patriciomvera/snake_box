import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x94064f693a0550943a50093d440f45351550d711510d6914e93fe4f49398fad3fd4ffe07d8ff607ccff32bf8aa793ce4e515089ae939040b24e44062f60bd52f7834a0d20bd62d249360b302d026ac2ce26a09b907909ad26a454b072c320103012804944010ff03120c3c2d70b481b8 else (if page < 2 then 0x3470d195928d2b346d652346964e5d4cb7a2e24b7957f8b8257e886b2158859591d5f257c485d5a7964257c250614c041456203650d8960f583a52757fd581569817055f8e0c4a3ce094a58e0b4f76526947250393e115e2f9e525946e510940a4f793a4976270100126fd0a8946a50f else 0x938a55b956654b94e252c948e517942a4fd93bd8a553b54ec53c2558955653194ae52294264fc93b981d62154115081747504141f508e52a948651593b56c75b252aa4b156cc4b012c247f91fd48352004829209444912458217f24441120581980d94a650793ea4ec38c4e4638c16b6)) else (if page < 5 then (if page < 4 then 0x50aa1470005dfe781dba684e21446c6a13d75a9d9976e1d597631fad704dc117e95b9b7a69b007a49afe7855b94724db887439bfb7411d0073fdae46b8dc927245a3568d1a336fa1be66e41b926e45a2d68a1a266b4d7c85f358a2957655c956a557953e53994ce52d9492518942e4fe else 0x8c9a3318b122cf8b4627e910a4b0892e25190f2422885242192821b186ba1b986e23f982a20a790ca47e906641e913e04e9071f7b8fbdf7e91763f178a9e237899e288fad67d5a1d6e85b896e574563ff8f4959a5689a9b6a663bc8ee54fd54114fa541d50353ed5028755e7d50b5430) else (if page < 6 then 0x594fac3d2493a052893705249350c241c9049258f961a3b055e58de63498c562998a4621d86f60e983060797fd5f5d7835dbd7665d697495c1561c56c95724d692cd484116644a100d3ef0f2c392cd2e2fc0b8e272094821f856110603660b7c20405de49292fa493930248d9212332 else 0x90261d990224b3847a3cf8f3a11f8f3649d927e49c90124747a9e3db9189ea58f6a45f80ca2038c1602287f5f58869229a7d3e19e7921e628a15a8684661156a0da5a6961e5d695da3668a5a30688572b5fd988061cd162603d7f0250972447c11084f64b6844049473eed52d3ec4166))) else (if page < 10 then (if page < 8 then 0x4001a24a09292498923248892724a8921247c92049a91b942697bd5a60c885fb963f608405757b5895628630252ba2974f4d8ce630258c9616584960e58195fa57d95f257b95e002e5519ce877d42642ece4238fee24d256d27e0e50ed03f50ecb554532879ddac9914a454928e4c2 else (if page < 9 then 0x6cae0de89be27389c62ec6d15cbf7301aca84021e291f21c02ac920896414133e3543378b408f8a31508638a26113c9e115f7a589568d0a42a5deaf73c5ce63bd00283309c594f783a43a211e14cfdf304ae130620e97df5b052c760dd1c84715816481658725d4bb23bc1bd86f5e45b else 0x546c39613bcecc0a303d30f6945151483f3554847d12184e84ce932c14188e0240439c8cce32a7311e3c7a1c2627471c49710e37b888e34b7aa1a226d9a1348439c8672223ad6f65d3174d1b7a72162eb7e7a3688d2a34e6cfdfc79031fc96c9a12c90fa26e0f99b7d6d01b326c95c36)) else (if page < 12 then (if page < 11 then 0x40cd6210d05eba2e80af35c297368c417138cda3240e890a0329cfd253a83985118fee3fb0feb3fa9144450d1423e94fa23e90bcf2f3914804591473f9c93106b0fe80c04fe9266c30224209128979b15628db68700110f77c83e26afe2fe5ba4a9c2cc14be51693183e4dcc209642a9 else 0xcfc3548c6d8635f74b5025f10b684d898024742b09628f6d2364f94538151611e4eec3238b510d489ac40110030689aef457c6495c3439f5eed6ad38f520737ecac496397dc87cc8de33b96c55c1a5915c2e2de10484ca5a2cb8725884a82be971457b969959011bb42713cf49b1711) else (if page < 13 then 0x32f93e52c7c0753dd8e800de42311230f9523911be081898232e12d932b072744b03be511619f6d9dddb4f090b090d429a50140fa86a85a428321293dc089201ac91a3e384ec246497212ac1134fac3dd3e18d06532c18812e51c4134828e4419e0c5a196ab78acaaa3e0d2bc261097f else 0x1fb83c609ace612a69e1289c160758045316dd97d98a38e2849ecd0e89064a5787e22a4a9a09d8dd904c4a9e2d62594a98370cc8a3cfcf4034c58eb436d32661f0263919956708c10b53b023b7268cadb77bc83d23be4a60f7caf47ae12bb13a8e2d024d7e22c0c3764a688dc2ed8b26)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2e34ab32e49c6725988f60c5c14c707dd462e18ab147e50af2b5141850391ce473e07a811ccf2739d97a3bed2a2061ce0337ddb2d8604b4568f4cea65d1b86012cf1872d9dd06e1594472c1b8765c1946229194563913f56d3d54913ccffd2aacb123ef499625b178663e5c483c55cd4 else (if page < 16 then 0x5f8517a865153160717a9131a18711fc28692f5d587dc14e63f5e3031500b4b5fa59ca639a1e96bb6467732c9c275154cc55c57ea794972f2cc584a15ac8db2df9b6b96219c601bc5631209129737d4343a4051732fd15742ecdd4238512a42a894a2d8c2840f7028f2af03e037f014f else 0x88795635a00090760631c5f9e4c69306267672dd5d8d15dfb6685a0f87e635b7c81f015a119c816459e681ba49576a5e04780dc61763dc8272264977fda44690b187190b60ab90e645982964439268f9b4dc65947675d778d343b075c9a422b60f7e72ace932c00e04373113d0982127)) else (if page < 19 then (if page < 18 then 0x742e3f78c658021358095021d50188a57b97841fb95f596be760a30851401c470816c455688c360492d63e1e21f4ae52d4516d7aa49f0b7f909944b38acce03dae2f02eee2ca73ecce9877d6af38d44758f20fbf4ff8f9c4a18e3a37da36c749257640f05ad2be4b8c4c1571c0f6408e else 0x2e6819c7ab0aa676bdd756ce00864f69c344525cde76da2bb0fc5d90783d4e50138f0325f804c251415d61b89c96318b206ac1aec53d4f00172556d721cf0178b1b8472b0f2544ee1fa3ca0f2b3c68f2a75ba2ac17b6266341000842f9f497d2002f65700022aa16850568df227a15d1) else (if page < 20 then 0x5e58cde07b0bb925f5e550ef501840f503576c9dbd76a0ef37834318058de0e2544af025402f22e71daa3bbc3a16d197353be997d6501943650894959c52d25a818cc766ddad8f15d7e62819af4fc8ce475692a57625e0076298794744adf770cbbd279c9cd39edd7c38c80f46734e29 else 0x50a14f747090d942b932f4a488e547193f11fb095f13dccc607c5da650a5af472b5938445541d2c391f28340e1a6d713d0860ccf380a9dba8989e022ab58b52ac1a5138a9da4758a4163bf10b46bce3cc7720adc50296fc402d7ce52f110e5304eeb3adde4e43b4f907f0a05e49ca437))) else (if page < 24 then (if page < 22 then 0x32cce5b76cda567e322bd80f12814c511d651661898025acd72f1a7280a08df3a05a7e1e4c8398a75f8d1ce168c683a07903a44bd0f5006503c8cbb2cf01087650056501d53638354f42b240d70ea8aa954dd2bf144d5382409d4e59f0e5647a8cd0097cbac4cb4e0275d92f970fd1ef else (if page < 23 then 0x33d0df137e0df542e50cb3738d032c84e06438082025a04875f011fa634caba3c105c03c085ca3328c9c7694e992d020812d1d6903971d9747acd6d7684bb72bd8577064c5c64154dee896623a3b8858c1521d2d24bd0c3342ccad333cd0a3324c933948d082ba094c3b8c3ce3254ca0 else 0x626d07841f0c24424862d16f06445720a38356d031493cd6945d8c414134a443a680fd3c3010913fc95a2d48b5524b0add25bcc1634c0d3b412cd6840a91f142e8efe32c8cb937f4d6c3800a1175f454912a44a24b3006925c0d0f2738cab2b2c579038cab424145bf056cdf02d5c4ac)) else (if page < 26 then (if page < 25 then 0x3da0f653d7c5e9175d0725e749eb3018a0a3531234362d7a662c17ab5e84a2946d91b2469d19f4669193425909436cca8f2a38a8a29f0a7357a55e757955d858e4c344904d9a59b166b59a9661574cc8131f4c6e3194c60316563b58dd62c588123a365126336f125f36d926136e8da8 else 0x32658da24c1ab2592c1a5140c4f1615d6451310f1463718d9636cb075f50e554a80c042d3c4e33ef926e3ca40dd2dae37f15cc56217acee8175456f191460224f978105e182f32118bf426526849a563e3214dc152a126742617b462f8e4990a63818e023825a6d4aa3644d3a423d085) else (if page < 27 then 0x5f2df228119e56833ccbc2c141502c4cfd07c8d0c9800a0d832444b314a50c8398a2282b090df42990c74318ccc242ce5f414a0a4445237d439494f1408aa52bb903e23b9062341cb5963744a113c04ad122c3e107b8e4d39652bd01440520e8caed037cc9a140596b3728f27034ddc4 else 0x965ce5d37f8d2f4fa03a876c5de97529dbb35add8874d6212635d8d61314b02681c26a2e5e26a7d1d7bf)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x923a48e923a48e923a48e9239e96923a48e92380004654d1c47a9fa445952713465f95453e0bb5d24d1b453915521f5041493515029f9153244d14332d114949047f13ab8ab43698d1a36a9c814544e1303f95e43a900673a9515b13720f51fc11743479b5d347487429e8d18455a27d else (if page < 2 then 0x9238e5f923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e92385ac923a48e3cca48e0fa248e923a48e else 0x923a48e923a48e923a48e9238c5b668648e923a48e923a48e923a48e923a48e923a48e052e48e0ba248e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e)) else (if page < 5 then (if page < 4 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e9238a7b923a48e923a48e263a48e923a48e923a48e923814a923a48e923a48e923a48e923a48e923a48e9238a78923a48e923a48e923a48e923a48e923a48e923a48e923a48e else 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e0bae48e923a48e923a48e923a48e923a48e923a48e923a48e) else (if page < 6 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e))) else (if page < 10 then (if page < 8 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else (if page < 9 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e2b1248e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e)) else (if page < 12 then (if page < 11 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e9238c63923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e) else (if page < 13 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else (if page < 16 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e)) else (if page < 19 then (if page < 18 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e) else (if page < 20 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e))) else (if page < 24 then (if page < 22 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else (if page < 23 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e)) else (if page < 26 then (if page < 25 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e) else (if page < 27 then 0x923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e else 0x248e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e923a48e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x25e11f9784765e119c405e02b007cb42532d08fcb423b880b405600dc405e02d015eb01d80bc057d80bc05600bd603b01680afb01680ac017d80bc05a02b94847e5211d948467480c4052025d2031014809f380dc05e027dc05e027003e701b80a404fb80a404e007dc05e029013e1010807c0330807c03a0198f84763e1198403e017007c201f00d805e3a119ba02100e8036e808403a0158403a015006dd01080740370807c03a01bb603b00f806fb00f806c017d807403600bec03e01d00de102c80840336404201900ac201900a8026c806402e009b202100c805e100c805c0130807c032017ae03700f805f700f805c00f5c06e01900bee01f00c805e780bc03e00f9e02f007801e7807c01e00b9a02d00e8036680b401a005b403a00d002cd016804401b6807402200d9a02d006802ed00e8034017a4092029004c9014806401348064012007,0xa460a300a1a0a0409d709c109ab09950968093b090d08e008b2088508580842082c081607e807ba078c075f0731070406d706a9067c06660650062305f605e005b205840557052904fc04ce04a104740447041903eb03be039003620335030802da02ad027f0252022401f601c8019a016c013f011100e400b60089005b002d0000) else (if page < 2 then (0x7d02e813403b740aa04d00efd02e815409bf40c205d00ee102e813403bf40c205d026dd02d813403bf40ba05b026c081e40c2059f20590248067c81840b2019c20590248067c81840b2049f205902a8067c81640aa049e2061028804788144092011e20510268047881840a204de205102681270814409a049e20510278047881840a204fc205102781368813c09a049a7847e9c0ce03701780a004f025003a8813408a00dba05102681175813c09600b9e04d025802f5813c09a04bb604f026812e9212ff206902c8126c8144092045ce04f024811e6812408a005aa04d0248117f80fc05e01ffe03f01b80bff01b80bc03ffc07e03b017fe03b017807ff80fc0760379d84be7612d9d847e7611dbb03d80ec0577603f01d806e6e12f9b84b66e1299b847e6e11d9b84666c07601f00e006e032013005adc0ee03700bdb81dc06e027b701f80dc02f880bc05a0299784b65e129,0xa9f0a710a430a1509e709b9098b095d092f090008d208a408760848081a07ec07be079007620734070606d806aa067c064e0620060a05a60578054a051c04ee04c00492047c044e042003f203c403960368033a030d02df02b20284026e02580242022c01fd01ce01b801a2018c01760160014a00e600b700880059002c00160000) else (0x5fc2237d0bcdf42e37d0a6df42777d097df425b7d094df423f7d08edf42330207f03e81eff81ec0d603bfa07b03580eff81f40f603bbc85c6f2161bc84def212fbc84b6f211fbc8476f21198103c81dc0d30207f03c81dff81dc0ae037fe07703380dff81dc0ce057f207702b80dfc81dc0ce037fe07903b80dee212fb884b6e2129b88467f81bc0ce04ffe06f035813f881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0d602ffa06d02680b7881b409a02dfa07103680b7881b40ca02dfa06d03580b7881b40d602df206902480a7c81c40d2029f20710348127c81c40d2065d206702480a7c81a40ce029f20690338127c81c40d2067b084bec211fb08476c2119fe05f027807ff81840be01fc205f027807ff81840be04f,0x8fb08e508cf08b908a3088d08770861084b0835081f080907da07ac077e0750073a0724070e06f806e206cc06b606a006710642061405e605b8058a055c052e0518050204ec04d604a8047a044c041e03f003c2039403660338030a02dc02ae02800252022401f601c8019a016c013e011000fa00e400ce00b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0xb7053825c06fee0b905b829fc41620a9048f882c415a091f105882bc123d20b10548226c415e0a9053f382dc15e0a7b7057829c10fce0b7054829f84142099048f0828413a091e1050827c1234209f04c82468413e09d048ed82ec13e09bbb04f826c1177609d04d822eec13e09d04dec826412a089d705b827c12f6e09f04b821f5c16e09904bdb826412e087f106882c4123a20a10488226c4142091046d0824411a089cf057827c11f9e09f047822f3c15e091047e7827c12208faf04f824411f9e091047821e7c12208f043e6827412208dad04e824411b9a0910468216b412208d042ce824411a085cd04882341173a091046822e84132091044e48264122089a904c8244113920a9044821724122089042cc8244112085a9048822410f0207d03c8186040fe079030c081fc0fa079bf85f6fe179bf85c6fe161bf853efe13bbf84defe12fbf84b6fe129bf847efe11d,0xa940a650a360a0709d809a9097a094b091c08ed08be088f08600831080207d307a407750746071706e806b9068a065b062c05fd05ce059f05700541051204e304b404850456042703f803c9039a036b033c030d02de02af02800251022201f301c4019501660137010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x1fa0fb06d82eff41f60eb05dfb839c1ae0b7ff07b839c16ffe0f907b82de020f107782c6020f10778346020f107783a7c41de0cf057ff83c41de0afff07883bc19ffa0ed0728337c41da0e5056f883b41ca0cdfd07883b41cbf20e906482a7a41ca0c9054fc83a41ca0a9f10748394153e20e90728327fc1be0cf04ff0837c19e09fff070837c19f0107e83841bbfa0dd06a8337f41c20dd066fe83841ba0d5fd06e836c13bfa0dd06d8337841b20d504cf083641aa0c9e106c835c133f20e106c835f841b20d7064f883841a2091f10688324123e20d10668247c41a20cf048f0834419e0c9de068033c1940c6047013bb81bc0d0067832811c04eef06f833c09fde0cf063813fbc19e0cb027e7832c18e08fdb0678334197ae0cf064831f9418a085022f2835418a045e5066831410bca0c90628217941aa0c9062f283341920c5fb05d826c077f60bb05580eeec15609b01dfd82fc17603bbf05d82ac0777a0bb04d80eef41760ab01dfd82f41760abf605f02e016e0b2053025bdc16e09701bfb82dc14e037,0xc390c0a0bdb0bac0b7d0b4e0b1e0aee0abe0a8f0a600a310a0209d309a409750946091708e808b9088a085b082c07fd07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04b604600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4005e002f0000)) else (if page < 6 then (0x14809400b680a404b5808ea807402bd00a8016a806402b900a8017a01900af80340173803c00f500680178b1c0f611abf8a0c4e2811202081ff03ffe81f7ec0f7f2079f703bf881c7bc0dfda06de9034f28197840c3be05fdd02eed816f640b3ae057d1028e5812f1c08f7e03fb1018d780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e00785002c041fa0f1070c041fa0f9078c041fe0f1070c041fe0fd078c041fe0f706fc041fa0fb06eff83ec1d60bb,0x66d064d062d061a05f905da05b9059a057b055d053d051e050604ee04d804c204ac04970482046d04580443042e0419040403ef03da03c503b0039b03860371035c03470332031d030802f302de02c902b4029f028a02750260024b02360221020c01f701e201cd01b801a3018e01790164014f011f00ef00bf008f005f002f0000) else (0xef075832fb41d60abed075832fbc1da0ebe50628297d41ca0c5ed0728317a41ca0a5e90728317b41d20e5eb072f38397741b60cbdf06e836fdc1ae097f706b831fdc1be0d7d906b825f641ae0c7db06bfe82f413bfa0bd056fe82f41777a0bb04ede82ec15bf20b904cfc82e4153f20b905bdc82dc133720b7054fa02f01700b205202529412b760b7059f2829410bca0ad052f282a414b520a5042ea825410b3a095042ea826412b32095042ca823410b2a089042c582161c10be40ea055f2075032fd03c81d7b81cf681ac057ac0cf9c0cb5408a015ba05902afa03b016f901c80a7c80e406fc80dc033c80dc053d402bd404bd407b9405a025b404a005,0x7f407d207b0078e076c074a0728070606e406c206a0068b067606540632061005ee05cc05aa058805730551052f050d04eb04c904a7048504630441041f03d603c1039f037d035b0339031702f502d302b1028f026d024b02360221020001df01be01aa0189017501610140011f00ff00de00bd009d007d00690055004100200000)))) else (if page < 10 then (if page < 8 then (0xe405a02b015004401200500180093101100480140060025e40e803c01c00c8048014be81d007803801900900293b03a00f007003201200525a07401e00e006402400a4a40e803c01c00c8048014b881d007803801900900297f03a00f007003201200523e07401e00e006402400a4640e803c01c00c80480148e81d007803801900900298d8bf20ae0175fa2e882b00597e8ba20a801470237683800c1ac0d0e0ce0275a82bf8270039cb0e060e40326b03438330099d58e5a0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807ce046dbd60689d5c687d1065fd0c65dc6c5fbc685f9bf45d3bf05d1b4c57faa808604200180097e04001fc0f407602780fbb81760b0057829811de20cf05f02bc1540918c015409203800c80580113a03d00f807803b015006b8a0e5066f141ca0c98003c41d80e806802be3c04f01f008003e01a00b5c0100071036018409e030017de01f00ec04001f00e805802800cb002000c205e02e01400412e03700f806002f015009ac006102f01700b00500105f80fe07a03b01b80bc03eb802000e206c0340140061bc0be050027c134096e606b033818e086f50728357f41ea0d5fd07a8397f41f20f5,0xe980e290ddf0d880d310cda0c830c2c0bd50b7e0b270ad00a790a470a1509e309b1097f094d091b08e908b708780846080707e207cc07b607a0078a076507400728071006f806e006c806b00698068006680650061105ba0571052804d1047a0457043403ea0393032f02c00269021201bb0164010d00c400880066004400220000) else (if page < 9 then (0x3401600a004882301110007083781b00d00504001e20ec07403401610007883b81d80d00584001e20ee07403401610007c83d01d00d805c6c02e014009904a0222f814009f04d025811dbc0a004f826812c08ec6053025811c088043f602f01600ad0550293c01da0ea07203301590007e83e81d80dce706782f816e0b005782ab8806102a807c03a019eac70303e81b40cc02de80703bc02000f2071033816006f2c02680f006002d01500938a0b701bec02e014009904b0252aa00bc03e00f002710167c505d80ef2015009804482181090007883b81ca0c50584b807c03701800bc0540290074001e20ee074038415e091e806ed03501980c9c08d63c406281165c06e01f00dc06002f01500a6d302600310007c03841b80d40680320140098ee05f02c015e0aa0477702f815e0aa053023b801bc0c005f027c13809a04c02580415500140060024700c205501d807c03bb80bc050027413408cfe07d03c813c09a03b01bde01d80dc03e01d00c8032000f207603a01840bc05c02c00e00417004001c40dc04f02680c005be00e806002e015c0ac0548298148030fd06a82f01700b20520267ab1c0c0e206f03200bee008003881b80d004d0185c0100071034019409a030008f5638181a80cc064eac70303881bc0c804feac71707281c40de02feac71707281fc0e206fb882000fa07a03880ec05e02d9601c40ca03b01780b7ab1c0c1c807903881a80d3d58e060e403881b40cc02ddd86af8003f81e80ec06e01f00e006e032013005a000fe07a03b01b807c03c01d80a8035c00d006002c013c09c0488238118020ea06d033819608aea06d033019608afe07c03dc1cc0d6,0x131212c9127f123511eb11a11157110e10c5107c10330fea0fa10f640f0e0ec40e780e600e090db20d8f0d460d070cf10cce0c850c3b0bd70b800b410b290b060aa20a7d0a0c09c3097a08fd08cb0881083807e3078e071106ad063005da058e053704d30494044803fc03b0034c030202a90250023801ae013100b40078003c0000) else (0xbe01f40f407403601700791c02e00f003a01a00a00325c06e01f00c005e02600758010006102e01600a00209401a007002901300900112c03600f005a02a01200325806c01e00c005a0240065e00f207603a01a00b0038bc02000f207403401600714c03601700a004d0250032fc08003f81d80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d2e03700f805e02a013003ae008003881b80d80680185c010007103701b00a00309701b807c03001780a801d1802c00e004001900b00523805c01e008003a01a00a4700b803c010007402800c8003f41f40f407602ee000fd07a03b01b80bbe105f027c1340960476e02f014009d04d0253d81bc0d806b831812d1802c008003201600470030014209c04c0243701780a004e8250119780a004e826812808c8083f81f80f80700303f81de0ea073033815d0007e83d01d80dc05e70030014209e04e026310148094046022010bd00b805802a4148088f607703a01ce0c60537a03b01d00e50620293b01a00cd0650310119d80dc068033418808cec06e034019a0ca0626502a813408e046022fc01800b105602a0121e00c005882b8158090e8068032418c0c40446e034019a0ca0620233e41ec0f40740360171f40de06e036c19409aff07d03d81dc0de05f7e83e81e80ec06e02f2000fd07d03d01d80bcb8050026412c0940447003741b40d40660273f01c00dd06d0350199f80e006e835019809cd0058024411c08c0447702f81600af055029a000f107703b01d00d0f107703b01d00d00584b00d803001680a8019d00d80680324188088d805c026412c0940446802c01400910470223401400910470230111a00b0050024411c08c,0x1360130912b2125b120411ad115610ff10a810510ffa0fa30f4c0ef50e9e0e470df00d990d420ceb0c940c4a0c000bb70b6e0b250adb0a920a490a0009b6096d092308da0891084807ff07b6076d072406db06920649060005b7056e052504dc0493044a040003b7036e032502dc0293024a020001b7016d012400db009200490000))) else (if page < 12 then (if page < 11 then (0x5fa05602a0058028d0e0ce0660138099c401800bc05202000f8064017f00e006d83641311e030815c07c037010007c0351802c015406e02000f8067811abc0b405602a70236183540b4056fd07d03e01e80f107003701800bbe046af06b81680a9fc0fd07d03e01e80e006e03001790007e83d01c20db05dc7007802000e806803200c96013407802f01680a80531c03e815407602000f80765c04f01f00c005e02a0135f010007d03c81b00d603b8e017007801f00e80500197804001e40ec07402480e2f207603701a00ce0460134dc0ec06e034019c08c0269781d80dc068033811804d2903b01b80d0067023009a9e07a03701b00d604a0154ec0f406e03601ac09402a9b81e80dc06c03581280557903a01b00d006502200925a07403601a00ca0440125c40e806c03401940880249d81e80bc05c02d81280353703d01780b805b025006afe07a03701b00d604a0155fc08802400a0030010005be81e80dc06c03581280551903b01b80d0067023009a3207402e01600aa04400a46408c02600b00380100078e81d80dc068033811804d1d02500a803400e006002e3e07603701a00ce04601347c0ec05e02c015c08c0168f812805401a00700300171c02e00ec04001f00e80523807d02d80ec04001d00a4001e20e50678314161d00b805802a4148087fe070030010207d03cf3832416e0a90520222ec14009d04a02441177803e81e40c2049014f883941780ad05502465803b01780b405200ce605702a014e086fe07d83a81b40bae2033c09f1e02f00f806e02000f80680336004001840bc04f02480800337e03f81d80dc05b02780f80777804001e40ec07103280e2e008003881b00d004f0184b00e206c01d80bc05a024ff06782f813e09a04b023a3005801c006402c0140045200d00580280124088008,0x14bb147c143d13d9139d133912e212a3126411f411b5114510fb10a4104d0ff60f9f0f480ef10e9a0e430dec0d950d3e0ce70c900c390be20b8b0b340add0a860a2f09d80981092a08d3087c082507ce0777072006c90672061b05d10588053f04f604ad0463041a03d003940358033502d1026d020901b2015b010400ae00570000) else (0x8e00ec05a02000e80640172c01d80c005a02400e802ff41e80eb06e0334177ac41e0070d6206a0330193f819c09e04901b80a4048019e201fc0f4076037017807c038013005b8806e03600bc05a029c705702a014fc403f819c09e04901f00a402df40f4074036017007803801900900295500520190050027ab9ac758808f58804e5807d03880ec05e02d01275638185f010007d03881980b803bbe02000fa07a0308154079f00c005e02a013008003e01a00b003b8807f03e80838807d02a80e004802000f8077e81e80d805502680f00700320120067d017007c03b016808003a00bba01c4057827412202200c805f1a02b8150037013e362e882b8150037013d5408e00ec05a02b0100074034006d805b8280132091043e3405702b007602bafc0900086da35783841b209902b0153a00f007003201800b405402400a00335883800c1abc1c007f02f815009fc08d5e07f02f815003fd00dda07d036819805b36033815c07c03801b80c804c01f8e01f40b603b0100074033cf8ddbda8d5e06a0330193c41ca0bb05782b6000c205e02c014007002000c80580296004001fc0c205b02c008003bd00dda07f037819009fabc1c006002d01580a9da8e07ac40b405602a7c83d81d00d506482e2f808003e81d009a04501e00363c05b02780f807602000f803bfc1bc0d0067832815e09102770235781e40b405900cc780bc03e01d808003e01d00b4780fe06101f008003e01a00771023c07f02d808003e019d620d702d01532f8320091a2419c04ed120cc0265f805600b2fc02a00518d016c036c680ae0176b106b03500ac054,0x127c122511ce11851160112e10cc104e10040fd50f710ef50eb60e9e0e860e6e0e170da40d4d0cd20ca20c3e0bc20b600afa0abb0a6f09fc09b30974094f08f6087a0855080907bd0771070006a90691065206160599053504e9049d04850453040a03a6034202df0293022f01cb01740142011d00f800d300ae00890064003f0000)) else (if page < 13 then (0x1c08d5e5540e204bc0c202f00f8076000fe07d03a01b80d805e01d80de000f206102f01400920290100066aa04b80dc03e01780b405200e0024a40d603e01e00c005e02d0130092000f207403081780b805701b8083700f807603001780b404800e0065e02c00f804001f00c805801c008b803e01e00dc03e01d00d006401dc404001fc0e206b01780b4049840ae03e01b807c03401900a71010007f03d019c06002f016d5408c016006e02000c8028011c404001e40e806701f00a402d3a03f81f407602f016807c03bf40e8071037018409a03c01871023c07f02b808003e01d9601b006002d01200740230007d03d019406002d0154700b803b010007c03a00cbc01e40e80710308124071ec0ee073833c1920b7054fc83c41600a90520223c419a0bb0568290123f20d705d82dc13e0369401a006e02f01680a7fc1e20ec074038419f2801b80bc05a0290045e00fe07d03c812406f3103200b00500250027e839419a0c9054dd204e0240038010ba409e04c0078031f20e505802a414dc0c0477e03f81f40f207203701980c805e02a00f8044012d6255408f03500bc05401f008003e01d0070013b01d00dc06803381180780380190098048014e206e03601a00a003c01800b40540248003881b80d004d01f00c005e0260077403400f007003201800a404c02400a7603400f806e03201800a404c02400b7a01f00f007603001780a804c01a0077402200f00700320120050018008002ff03e81e80f205c02780f8078037d003c01c00c005a02a01480980190007d03c819c06e0300148092000fa07402d80f807602a00edf810007f03b01b80d603e01df202d015804401900a802800d1e02f00f807602000f807401d0007903881b80ca03b01780b65c06e01b80c005e02900f803a5007902480c00520240045e010007d03c819c06e029f107703b01d00c905782479c1bc0d0067832811c04ed6206102f815009fc407c8246aa071006002f016807c03a019e202000fe07103380bc052024e806ed03f81bc0c802fe201fc0ce03801800bc054016e204d80fe06701f00e0052016,0x17fd178a171a16aa163715c6155614e71478140913a5134312df1279121511b1114f10f810a1104b0ff40f9d0f470efe0eb50e6c0e220dd90d8f0d450cfb0cbf0c800c410c050bed0b480aae0a18099c091f08a3082707ab072f06c0065105ee058b052704c5046103fe039a034302ec02960240020101de0178011400c800640000) else (0x4b00e204d01e00b40520118e01840b603b01000740191803c812406e02000f8064011f40f206102f013c09a02d01047009a03b0100074034019e283c41dc0e506002c0123fa0f107703a01a00b0d6207903501a4093ac41ac0d403c8164093ac429c0ce03701900bc054028013c09a00ef107282e01600a904470303901a80cc0648003f81f20f407403981700b6e200fc03f7004001e40e204f02480c005f7c04001f40f404d0168077880bf057eb032e87141cbd00e606c03581a00ce0648310123ea0f1072834019e0b0057f6a35781bc0c804f017f1017e09fe203fc17f8d8ba20ee06782f815409f01700a3ab1c0c0de06402780be000f9072835c18a0b88f01840bc03e01d807c03a016ba009800c5d004f007ae80270039740b4e022ba45a90115d22d3827804401ebb04f826c10c0849701fc0d603b01b80c005e029b802000e206e0328140061ac40e71803c818404001900b0023f41f20f607a03c41d00d8c680b605701fc07f7807c038010007c03201600a00380112c03e81ac05e02d014d8010006102e016009e0208003e41ec0f407403801ac0c8062e3405b02b815008003f81e40bc04f00b4001840bc05002680b403a019e506482c0152091eac7030b8039010007903881b809a030008c600b00490148080032014cbe1c5072ee01f00f006e02f01680a805200c8c01e40aa037010007c033f00e006c8320131ac40fe06f03200be5c03e01d80c005e02d013003b58817c0a804f00fd5402780bc01e004eac70307303900cc064e046af2aa07100c203001780a403e019bc05c01f00f004001f00e806801c00ceac7030bf02000fe076032017807602f8f81d007803201880a404001900b0053d01b80d806b02f01700b604a015006af011805b82000f206802c00dc040019,0x1473141c13c5136112ff12a81251120811c9117d10f010a7106810040fe10f7d0f260f030ed10e610e0b0dbf0d9c0d790d060cba0c700c0c0be70bc20b9d0b780b530b140ad80a740a1d0a0509ae09580919089d085307fc078b070b06a8066c05df0588056304f4049d0461042203be037f034002f4027401f8017800fa007e0000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0xbc02000f207603a0184033c403e81e40aa01f00e80663806102a80f004001d00d4001fa0ec06e028013a08c8f01fc0c203b00f807402d1802f815c06e02000c80538811e010007c03200e005e00290130080032016002f101f40bc057827c117c20cf05d827c12c091d5e0e003c81680b20198e017007601f00e8066f807d03c818409a02d94012406e02f01680a63006102480a403a019bc01fc0fa07902c00def007d03c81840ae037e204b80e206701780b78807f03e81c405e02de203f41b60aa04fc001c20de06c034013bf40f407403600e0064030016809004201df105f02bc1540a60477101fe0f10578244109dac3880fe07e00838803f017dd0016809402400a0034e80d605b01f00f007602a00fcb80dc04f01f00bc05402600ff8833c15e0910460223880f105682a78817808c02000f20680308080033a00b0050024411c085d6216007c02000c205e028008003be20ee06802f815e0a004882132412208a044d7e01b806402e00a0025d004e02600c2021d005682a41400910477101e20cf05782801238a0a904882281133e09104782134019a0b0050026412208ec90548228113e20cf06682a414009104267824411e084afc55500957824411e0848a04302135885f810007f03701900bc05401f00df6014009904b02235885f81a808003f81e40dc06402f015007d2e03700f805e02a014803bab1c0c1c80c905c02c015208803200dc05e027bc04901d80dc03e01d00cf1023c06102d807c0337e8ba20ac054009788136034819c07c03800b4001f40e806102d80f807602000f805b5783800d40660320183a01900b8058029013009004482136c1780a004e825011974813c09c04c0184043bc0b7050027c13408e,0x13c4136d131612bf1268121111ba1163110f10c5107c10300fe60f9c0f520f080ebe0e740e2a0de00da30d590cd00c870c3d0bfe0bdb0b8f0b2b0ac70a7e0a4e09dd0994092108be088f0843080407bb07710735070606b00681062b05fc05d705a80586050604ca043d03e6034c02f702ad026e0217019a014e00de009500490000) else (if page < 16 then (0x1ac438807b03801980c98d8ba21c407880b8059c407882bc153c401ee5f05c02c01520a404501e40e2069d621c407c81f00c1ac423c05402780ec06e02000f803b880b005782a63c03e01d808003e01d00b003ae804601780a004f026813008c01c00dc040008d621c407f03f01f00f0e20274132091da06c8324133c0c0fa07b0330190077c409701b806002f016809bfc1fa0f407603701780bbba05540e204600b00380178080032016007dd00e20184042019d621c409781f40f20710327f835019e0b7050027c109a00cf058028013a0910430213f41d80e505d02c015c0add0058028012e091043c001f20f60740363d81bc0d806a031817c0bb04f825811d74013c09801b805f8419209904b0246fc08003f81d80e206b01f00ef880fe060027807fac438817103e81e40e2064e506282f01700b204a65d0e283940ab6003081780b80500248080033ac438807e03e01c2e9027013009000a8042f016007c038010007c03401900b00532e87141ac0d40308164098019e805802a414c088ed4741357ea033c1760b7050027c10955023c05e01d80dc04001f0070012d4155412001200846417606e01d80c005e02000f805801d0007903b01c40ca03c01c00c005a02afd07d83dc1cc0de06d828013e08efe07d03c81d80dc06801f00ec071f40f407903081700a004901e0083c819c09e04901f00dc06002f007702357955038817f03080bc03e01de806ed0e205f80fe06402f00bc057d58e061c404001fc0fa02f01680a6000f207403081700ae037010007e000f207603a016004001900b0052000f2071032814007803001680abf81a009e03b01b80bc05a0299e04d01f00ec03e01d00c805be81e40c205e028013405a0199e03b01b80bc05a02900f8023f81ac09e04d01d80b404800cfe067027812406e0290120023e816c07c03b015008003a019d003c01b80bc05a02a01480338813603c815c07002600fc6006e029010007c032005,0x1655160915bd158d1577150414c51452142213be132412d812a81279122d11d6118010f310b4105b10050fa20f4c0f030ec60e490e0a0dce0d6a0d2d0cd40c8b0c590bf50bb60b6a0aee0a880a4c0a2709d1095e091f08a1082407b4074506d6066705f40581050e049e042e03be035c02fa0298023601d40172011000ae00570000) else (0x3c41ca0d006703141600aed621c403e01c007fac0d0e0de068032818c08e027554027807c01e004fd07083781ae0d004c8247f41e20e60708334177ac41fc0710378193880ff07e83e7880ff07e83c6000ff07883a01a00cd0586a033c17c0bb050027c109c4060027c1320918003f41ee0f406f8350179c4076039819a0b005682475019e0be050027c132084fd07c83c41a80d00678314160084e203c415e0adff07d03d81c80d406782fb880e104f8267880e104e8267b81c80de06a034019e0c9047013b5019e0be05b828013e084ba01c400f0070021c80cf05f02bc1540a604272033c17c0af055029813fc407e83e41c300070833417609d048c001f20f106782b4123f20f1070833c15a091e106b02ec14009d04671013e09d048f101d80e605802b4119d80e606e033c19a0c90467101fe0f9070f101c209f04eff83841be0d4e106f835019fd5c0e5fe0df06a033ffc1be0d404fff83bc1c80cffd07083741adbe0d4067827f681ac0d4ea0730392e904b01380900360134078030016809388033ed073fe106682f01600a904e82478419a0b00578264123fa0fa07a03b01c20bc9404701b00b804c81a00b803c01c00a404c01f00e8068019c20cf05802b4132091ce057027811e085e046af2aa07102c20610148074033abc2500fe07c01f80d406401800bc052024ea06d033819608d8003e81d00d806102f01700b003c0107100f206102a809003e0199d01f40b603e01d80a803fc404001fc0b602a010007f8813a02e816c07c02a9400dc06002f0148054011e20e505c02c01520a6,0x121a11c41185111f10e0108a104110020fd20fa20f4b0ef50eb80e610e0a0db40d440d140cbe0c8e0c5e0bee0b980b590b030aad0a7d0a3309e909a00957092708dd08870857082707f807c907b107820753072406f506c606a40682060205ec05d4057e053504ec042d03e403a8033502a8026c01ef0198014100ea00a000490000))) else (if page < 19 then (if page < 18 then (0x1fc0fd070833c14209f047f083681b20c98003f41d80e106f03701a00c905de5d0e2833019006a0335d008f027813005702780f80440200076362aa02b813c04f00780131a155025c0ae05602a00fe04f01f00380090007e83c41cc0bb05782ac0770007883b01a00c905802bf579740aaa0e00307102000fd078833c15e091dd06b0314137daceac7410e202040c3c40bf01fc0f206e030813e000fd07083781a0099048ff83d81e20e106b035017c0bbd621c40bc02000f207003401600711801c0080032014007801fb01780bb05802b414808bd6207f037819009fc40bf01fc0fa07902f00fb57871010007f03200e006002f015004f8817807e83901b80cd04001e40e20678003c81d80e807103701a00a00380184a00f206701b80c00520248003f81e20e506282c015dabc1fc0fc03e01bc0c802ff207403881b80c204901c00c3ab1c0c2f00ff07b839016e08003c81c40cc038d621c407f81f00c1d58e0617003c81c40c806102480c005fac42c008003f81840ac0540280134033fc0e006f835419d7804001e40d006102a80e35783f80be054027807ec006102f01600a004d0100076aa008e000f907b03a01ca0b8e204e80fe06b016806bf41ee0f5075036816fc407703781a00cf063023b4385801f00cc04001840bc0500100076000fd07a03c01c80dc06602f0159ac40fe05f02a013f811b0c1c005f027807ef017007602f010007c03a0140074001e20ee072834018ba009a03c01c00c005a02a014809b5885f82f00fe078038010007903200f806f2c03781ac07803001680938807101880bf5881840be05400feb1097019009e03e01780a804c01fff07d03d81e20de05f7101f20f0064830015c0a904c8243589740aab7e8ba21c407880b0051ac4388179038818405e02d00f0043588710230055010007c033abcba055507001e40b2019b802000e2068032818409a030d621c40be05e00fa0790308152000e206e03601a007803001680900196a012004f017804801e004,0x16e1168b165c15eb159f151f14c6143913d5137e133f12e812b9126d121611bf115c10e91092103c0ffd0fa60f260ea80e2b0dd40d7d0d240cc20c280be90b690ae90aad0a560a0a09a6098e094408fa08b1085a07da0769072a06de066f062505b6052904d204a2046303f003a70336031102c5025201f901a0013c00d600590000) else (0x11e030813c07c02f010007c03555038a11c030813407802000e805000dc507282f01700b204e02623c04f01f00ec06e02f010007c03a019e203f41e20e104e8247c41c20cf0568264123a00b0057828013a09104475638198d0aa812e05b02b80dc06401f00c001c0048003f81f40f205802780f8076037d0054828012208e0464b40f406e03601ac09e04d0157101c20d4050027c11dc406a033c14009f048c001f20e506b831416f8d8ba212c05702b015003b00678833c1520a004e8247c41d80e806782bc123c0c2f80fc04001e40e406c03301900777403880c0048808802e00a00265e0e2030015802c010f6b0e204d81fc0f801f009802d5f806e01f00b80280097403880e102a80563806102d80ec04001d002eb10e203e0102071ba01c407b02f814c09e00beb10e203c010207ee202000f20490148080033d80bb05802b4122086b70500264128091043f602ec1600ad050027412203be1056827812a09101480872f07101e20c001700b0042010e2030015c09e01ff603841ac0d00668310119fa0e10568278122029010f0836816e0a004c8258129320910450227401600ad050026412208ee10568278130091010cbc0fa06e035813c09a03b0154001fe0f107403401600ade282b4122021e283801980c80600270130021ba009e04e018404374013c09c04c00879418a0b00548264123fe0fc07d03c01dc0e006f030017c0b7ba21c406001c007e02c0087f83c41d80e80680334161c40be01f40f206101480767008803c012008003c0140060024001f40e806b01d80c005a029e204001fe0ee06f02b4133c4072835415a099aa8099048822400c004cf064830017c0bb05b82bc1580a604c824010920044018009004001400900300138807f03c80bc05201f00e8067fc1c80d4068033c19208e0277603001680a804001f00e801788061010807ee8071012201c00c65f07f03f41c20d804f823c09c048,0x15fd1599151914c2144413fa13b1135b12b4124411fb1197114d110310b91053100a0fc10f410edb0e8f0e290ddd0d9e0d470d080caf0c700c190bd00b870b240ace0a680a2b09d5097f092908fa08a4085b07f707a00770070c06cd068e064505c8056f051904c2045303f00399035c03100279020a01a6014300e200b200730000)) else (if page < 20 then (0xd620fd067827c13207003058010006102a814009202000ec780fe06101d80dc03e01d003ce80d605b01f00f007602d00d7030e204d81f007c03800f804c016fd06c035419a0c904a6af2e8155438813608e03840f205a01e00e004001f00e80331b07101e202e01600a2fc07101e202c0145fa0e203c415e02c0147101a00b0057828013e091e203c41c20af04f8247880f106782bc13a091e203c41c00cf05782781380990488083880f1070833c19a0af048c7c09e04d015007403400e005dd004f027009a04901d80a4040005e204001e20e106782bc123c08d865540e204782000ff07882a414009d048821009e04901f00bc04001f00c805aaa047c1760a004e824410804f0268124076037016808003e019e046af2fc155038811e050027412208402c013c09a04901f00b404001f00c805aaa02ec14009d04882100320150056b034384782000f107403801a00b005680f805e02000f806bf41d80d0066831013a091ba01c408e03841a00cc0580278132091044021004174038811c04f02440b802000c0033681a80c905b8264128088d621c40bc03800f207602d015bb587102020f10708083880ff07703501a00cf0668244109c407f83b81a80d0067832411c084e203fc1dc0d4068033c19a08e0427101dc0de06a034019e0cd0470212e8071023c09e048817807c02000c005bfc1f40ee07303501a00cf06402f811c0860276362e884b815c0ac054013c07c03b01b80c32e8330190061028813f2e87141f20f107283501a00cf03f7883b015a0a404e8247e41e20e106a033c13a091ff07c83c41ca0d00678317e41e20e106a033c132091cba1c507883841a80cf066032016008403c7141bc0cf05d82dc15a09f04d02135785f81c008003f81e40c806002f013c07c037cba1c50b003801980c804001e409e02000ef8833c15a09f04c82475783f80de06402780bfc41c20d406783141580a904f8270123fa0f1070833c18a0ad048f141e20e106782b413e09c048dd02aa81cf5885e02580f804001e40e206403081680a803b01c00dc06002dd6211c07001580a803b00e8067880e1067827c1233a035816c07c03c01d80bc0357481c20a1048807003174838809e0488078038018c6811e057027813809802780f80760370104001c20d40678334132091d860fe070017c09e01feac7032aa04b80dc06401f00c005e02d00f8013fc1a80cf05d828013e084d5e0e002f815009e01f,0x1bc01b671b031a9f1a3b19c8197f18be1872183317e71790174616fc167e162715c3155014f913ea131c121a11a710e610900fe90f760f200eba0e6e0dfd0d8c0d1b0caa0c2a0b930b060aba0a4709fe09a8095208fc086f07fe076406d7068e064205c5056f050b04e6041803b20375031102c5026c01df0188013c00a2004c0000) else (0x3fc1ee0e405d82dc15e08e01bc001fa0f107302ec15a09101dd7e07402a414809901880bc05bd58e065540e205e40e202d014f103580f807803701780b4053ac438807d03c81c40dc0500185f810007f03d01e40e2037017d540e2015c05a01f00e8064029fc0fa07903b01ac07602f016ff03e81e80f205802780f806f00071034013407802d014804758871023c06102a007c034016ae03400ec06e02f01680a401d60040018409e04d00f80765006802480dc052024003f083341760b00578274123e20e105b82a413209101bf882f816e0af055024410fe20cf05682801320910477702ec16e0b005782381098d038812c05702b009a029bc02000fa079037819c06f6003e818409e04900f8066fe07f035813c09a03b016fe83841ae0d006783241417e03f81e40dc06101b807fa81920b705482981480888003e41d00d705f02dc06df20e506282d81600ae054e002a013c098014008403bfa0f1072838417609de106482c015a09f048f883b81ca0cd06482c388100078833415a0918c012406e01f00e8067b587101c20cf03f01f23804d01d807c03a019f107502dc152091042eaf070017c0a804f00ff101e20e10568274123e20cd0578280132091e204001fe0fd0678336e8033813c06101100878806e03400bc05a029b705802a4148091043fe83e81f20e507083173c19a0b005482801231c030813405a01d00cde00fe079030815406fc407c83300c2051e202440f0067013eb10e202040f2061ed46af0bf02000fe06402a013c07c03bbc02000f20760308124053c0cd0e17e06702000fe066032017809e03e01df6b0e203c40f0020d6216007c02000fe06102f014009a020e203d01ca0bc05482535885e02500b704001e40d403701800a7581a1c2580fd07603541a00c401e00c005a02a0127142000fd072838017609ce006f835419c09ecba5540e284b81ca04f01f00ec06002fed61c407f83f41c20cf,0x160a15a7154314dd1477141513af134b12e51283122111be115810f5109e10470ff10f9b0f450eef0e990e400de90d920d3b0ce50c8e0c380be10b8b0b350aec0aa30a5a0a1009c6097a093008e7089b0851080807be0772072806df0696064d060305b9057c053f050004800429038f035002d002860206015f010800cc004c0000)))) else (if page < 24 then (if page < 22 then (0x15503880ee05802bc12205e027813407c029013807c03b9783880fe07e83e01e20ee07003401800b004f027012208e04000f806002f0168083880f406f03541a00cf05e028013e091e203d01780a904a0217880ff072033c1620af053027c135f20e506b832416f97c3880ff07c833c19a0c904ee5f0b8032010007d038818406002fd1217006602000f2071032013c0612c072033c17c0af054829814a04d01e00c005bd58d621c40bc03fc1fa0f807803b81c80e006f033418008003c81c40c2038ff072833c1920be05d82dc15e0a9e506a82f01700b205202775c1920b70530238110087e203d01dc0e505f02f01600af04a023b681a80c905b826410bfa0f4076036c17609d8003c81840bc05001c008003201600a6b10e205f82f00fe072038410007101f00e00419a0c9054827410b550258110038813407603001680800237004001e40e206c02480c0023fe0f807b03c01dc0e407003781800be05d82df880ff06782c415e0ab04f826afd1744aa81c40bc04b02300e4067832415e09804001e40c20300140078023c4072038419e0c9057829813e04ee203fc1c80e1067832415e084e203fc1f60f9072035015209faa811e02f013c076037010007c009d00d6068707e83c41c20bb03f80f007603801b80c806002f01680a404802100e803bab1c0c2fc12c07202ec10007f03880f807603701800b404800ce066362e884b815c0ac039019009e03e01b80c002400e00255403f81f40f207203701900bc05401780b405201f002702357955038808003c81840b805001e00bc03e01dd6265d0b0033019008003f81840a80500100067ab1c0caa812e032013c07c03b01800bc009a243880f1070833016e0b0057828013a091ba055408c02701300370148080014004e046af0bc02000f207403081680a8037d6217e06a02000fe079032015009e03ed6217e06a02000fe079032015005e01ffd07883841760ad054028013209101df023578580100061028013c04001d00cd5408f02100c204f01f00ec03e0190024001e40c205002680f004001d00c8033811abc38807d03c815805401f00e80675885f81a808003f81f40c805402780fb5887102fc12e05b82000fe07103200bfab1c0c25c07103200ec06e030017803b5885f810007f03e81900a804f01f4001f40c205e028008003a01a00a7083301920b80580280138099048c001fe0ee06b834019e0be047013b5881f40f206102a013c0920290106b10b802000f2071037014006002dfe07d030814009e03b017808003be40ae03e01b80c804c01900a0023d01b807c03b01800bc05a02600d75638185c00fe07903881b00a00308003e81e40c204d02480a403fc408003fc1c20d705682641230007903b01c40dc06102480c3880fd078838415e0a70488233e81e80f207603881a007002d,0x20111f5d1e4e1dd01d861d151cd91c731c001b8d1af51a001990193a18e41866181d17d4175716bd16811601159d150614a213ad133c12d81274120110f210240f630eaf0e080d6e0ce10c540bd40b540ad40a5409d7095708d7085a07da075a06da065a05e7057705070496042303b0034102d2026301f0018d012900c600620000) else (if page < 23 then (0x3ab1c0c38808003f81f406002f016808403bdac38817807f02000fa07903600c405202100feb10e204bc0fa07902a00f805402600feb10e201f40f205402780f806002f015009803fac438808003f81e405e02d014f5635887102f00e404001f40f203001680a75887102f007d03c81840a8031017808003fc40be85e010007903a01840aa0310148077ab1ac438817804001f40f207003080f805a02a01000675887102f007d03c81840a803e015007f58871010007f03c80c005e029d621c409601b00cc04d01800b4023ac438808003e81e40ec06101f009804001f00b6b10e205f023c08003e818407c02000f805801dac438812f03e81e40e0061be02000fa07a030813405bc407f03901c00c00405540bf82dc10007902c0134076037014808003a019d621c407f03f01f008003080bc0439783880c004e82000fe079030808003e010e203f41e20ce06002c013e09c04882000fe07903080bc058021e2030015c09c03080b8042010e203f81800ae04f02000f206101700b404001dd621c408f04700fe079030817806202f010007c03bc407e83c415a09d048eb10e2047c1fc0fd06002000f206101f00835887101c008003f81e40c205e0280080033c4077039019e0b0057827f5887102c20e004001fc0f20610100066aa833818004ee203f818009e04e01f80c203001780b4041c407f03f41f00e0066830014009d048f030b801fc0f2072038814006002de203f81f00e4070030010003000f7101fc0fd07c038019a0c00558274123da8d5e1c404001fc0f406401800bc05a01ae8070235787102f008003e81e40c203e010007c033c4060027403c01800855402680b401a006ba01c40bc02740fe07903080800218d03880f101700a38107102fc17807f03f41800bc04001fc0f2061010007ff81f00f107703a01c00d006002c3f41dc0eb06783341760afd621c408e83f81fa0c004001e40c2020ba01c4060027c030010aa803b01800bc05a02000f807401fc407803b81c80cf06002bc1580a704f824388079038819405e02d00a6b10e205e010007f03c81c00c204f02680c005a029d625540e203e010007f038018406002f01680775887102fc11e08e02000fe061010007c03bac4ba01c407f030013c08003c818405a02000eeb10e203f81f00f1070030013c09c04000c005801dd621c407f03e01e20e00600278100030016008003bac4388178094038010007f03c81c0060029010007c03bac43880fe06002000f206101800bc052020e201fc0f206102d80a803bac438817807001fc0f205600e806758871018008003e01e40ec07003080f804001d00c805b5887102520fe07e830010007903080838807f03c81840b602000e8033811abcaa81c403080f806002f016808003e01dba01c407f03f01f00e0060020009a049017808003e01d,0x20261f991eff1e7f1de51d7f1cf21c651bda1b261aa61a4019cd19331899184017e9179f16f8168515f8152c14c814301389133f12b2122511ce114e111c109110130fa00f2f0eb10e240d7d0d330cf40c810c420b8e0b1e0ac80a4809fc098908fe08a70800076606d9063f059804f1043d03b0035902e6023201b2014e00b40000) else (0x3f81f00c003f01e3301800a802600a3381800a802700a30015009c0140073e01800a803c00a33818009002700430013c09000f0043f018009003e0043301900c002601230015809801600630015809e016007b001580a801600a3801800ae03000bb0015c09e017007b0015c0ac01700b30015c09c01700730015c0a801700a30015c09801700638a0fc07883841800ae054827812208003e01e407c020ba012d05d01b809e03e01e00ec06002f01500a40097401760b704f0244108061010f5638197e8aa80ac05402000fe07a032017809e03e01800bc009f40dc06b027813407c03b01780a401dac43880fe07c02000fa07902780f8032016ed61c407f030013c08003e81e409e02400cf6b0e203f810007d03c813c05e02600cf402780f807803b01c00c805e02d0148098029ac410007f03e81e409e03e01e00ec06e01d00ceb10e203f810007d03c80e005e02d00f805b880f1070830012204e01600a0039c20c004f026012202c010807b880f1070830012204e01600a003de20b104880b8051c408003c41c20cf060024405c01ebf40f105882440580288003f81d80dc06b027813407c03b016f40376871010007f03e80bc05a029f107083001760b7057029013c09904880b8058029010eb10e203f810007d03c809003e01dd621c404001fc0fa07901780b403e01ded61c409d83f80fa079013007ee887101fc0f1070830013209104001f40f202f00f71010007f02f013c05e02d014807f5807101e20e106002440e805501c00b803e0188003f41c20d00678264123ac03880fe070830013209103e01e406002f01680a8052026010807c03a00fd1065d07082e013209103c817807c03b01b80c005e02d014809803e01a0075e01f00ec06002f016809804001f00d003b5897e8ba21c407882c412208003f81e405fabcaa81c407002000fa07903601800bc02000f806401c004e041c407883801800be04882000f207403081680b005401c00b803e016e205f01e20c003e81e40c205602a00b803bc4060024403c01c00c6af0e202000fa079030815404001f00ef1010007d03c818404001d00cdd00e2030003c0180087023579740aa81c409b047023009e04881e40ea06101680a404001f00270235787100f206100f80740337e0aa81c404881d00bc05c02680e005e02000f8074029c08cbc5540e203000c202f01680a404001f00847007602d010007c03a005ed61c40bf04d81fc07d03c809804201fe204d80f205701f0098033c403d01b807c02f01500a403400e,0x1cc21c861c4a1c0e1bd21b961b5a1b1e1ae21aa61a6a1a2e19f219b6197a193e190218c6188a17d8173116cb15fd158114f4146713e7135112b7122a11b9115610e510a910380fec0f6f0efc0e4b0dd80d580cf20c4b0bda0b400ae909f408ff087607e90728064005b5056b04eb0487043b035302ed0239019f014800c800710000))) else (if page < 26 then (if page < 25 then (0x3f818007e011fc03000f0023e006001800473003800c405c02c0084c00e003101600a0021900c00540120051c00c003981830013809800e00630013c09c00f00730013c09800f00630015009e014007b201800ae02400bb2018009e024007bf01c00c003e0183f81f80c003f01f3f81c00c003f0183e01c00c003c0183001500980140063f81800ac03f00b3e01800ac03c00b3801800ac03000b3381800ac02700b3301800ac02600b3201800ac02400b3f81800a803f00a3f01800a803e00a30013c07300f7f030013007e00c7e030013007c00c7c030013007800c70030013006000c67030013004e00c7f032018007e0247e032018007c0247c03201800780247003201800600247e033018007c0266002b013802c00e67030015c04e01767030013c04e00f7f033818007e0277e033818007c0277c033818007802770033818006002767032018004e0247f030013807e00e7c030013807800e70030013806000e67030013804e00e66030013804c00e64030013804800e7f033018007e0267c033018007802670033018006002667033009c04ccc06002b809802ecc060027809801efe06002b80fc02efe06002780fc01ef806002b80f002ef806002780f001efc06002b80f802efc06002780f801ee006002780c001e,0xece0e9f0e700e410df70dad0d710d420d060cca0c8e0c520c160bda0b9e0b620b260aea0aae0a720a3609fa09be09820946090a08ce089f0863082707eb07af0773073706fb06bf06830647060b05cf05930557051b04df04a30467042b03ef03b30377033b02ff02c30287024b021c01e001a40168012c00f000b40078003c0000) else (0x8e018409a03b016808003e01daaa0fc07c0380180081c681c405702a010207f03c813c05a014fd07882ec15a0910436af07001f40c005d02b0136aa02dc1600a9048821005a02500375638198d015c0a803e81e409e03e01b80b405400e9700f806e02f01680a805200ed621c407f0380102070c681c405702b015004f026dd00e2047812205e017808003e00ecbc1c406002440c2021d620fe07e0380103fc0fc07c0380180081d620fc07c03801038d016c0ae05401fc0c204f018007c033dac1fc0f80408186e815502c209c04c01f40c204501b80a404197838a0e106002440fe03f017dd0050824403c01c8003e81e40920300148090033e40ce04f01f00e006002f014809001dd58e0607d03c81b009e03e01b80c005e02d01500a404dac4c681c506002e816c0ae05602a010007d03c80f806e030017f0030013c09c04c00875895501a808003f81f40c805402780f804001f00e80135884bc10007f03c81b809e03e01b8067b515541819783880c000e00600215543880c000e0060024010cbc1c406000b8058010e203f81f80f806001e00419783880c005600ac050010e2030015c02e00e00600215541800900087101800ae03c00b8021800ae04e026005c015e0067030013c07f02ff141ca0c0002eb0066030015807d036e5e0e2030013801caaa0fc06001f2aa8300150028aaa0c005700bad3830015c02eaaa0cc0600132aa830013801caaa0c004f007b301900c005d00eb8a0cc064030015c02ee283301900c005400a38a0e00660320180060e283f01980c806001f38019a0be05c02b813806000ff1419d8dc181978c6a0c0cb80c0e2813b2f030017403ae106e830013c07c026007b0013c02300f6002a00e6028e006002a00c0028,0x13f81394134812c8127f122611b3110c10a8105c10030f900f440f050ebc0e7d0dfd0dbe0d310ccb0c8c0c290bad0af90a2b09e2092e08ae0889083d07e40798074106e80691065f061505cc05830553050704c8049604640432040003ce039c036a032e02e4029a0250020601a3018d017501500138012200f0009a006b003c0000)) else (if page < 27 then (0x1ac4ba01c408f027813008003f81e40c3fe0f1072838419c0c905b8280133c407f83c41ca0e10678277941c20d806a8334129fe0f107083341920a0d626af2aa071010007d03c818405e01f00eeb12aa071010007d03c81c00c2030017807c033ac410007d03c81840b403c01b80c804001f00c801758871023c08003f81e40c201f00cdfc0f2076037019c09e049014809bf41e20e5070833c1760a004ceb10e203f81f80f803e819006002d014ff83c41c20c90500277880ff078838419e0a0fa04d01d80c005a029010007c03bac425e07d02780ec06e02000f807401dc509703941800bf04f81b806002f0076b10e203e010007d03200c005a029d621c404001f40f2061027813405a020f107603a019e0c905802bf5895503880e006002000f8070016808003a019d621c407001f00e003001780a7880fc07c03801800ae03200c005c02d014eb10e203f01f00e003e81e40c803001680a758871010007d03c819006002d014eb10e201f40f206102a00bc05a02000efd02680c005a02a0100074029ac4ba01c407f03f41f00e0060027c13807001800b40418d8ba20f107282dc05c028e204001fc0fd07883941c20c904ff100fe07d03c81b8092029f10720302e8155038809e04e02600e804f01c00bc05355038802f01680a404c02000f806402dd58e066362e882a00fa07902780f806e02f01680a801dc407e033818005402700f805a02a010007c03a019eac70303e817809e03e01b80c005e02d015008003e019d621c406002a013c09c04c01fc0f204d01680a38807402c012407002d01480800320148003f41e20e106002dc13209102700dc051c403f81d80dc05b02780f805401dd605540e204001c20c0048813c05e02d0148067b583f81f80f8040dd00e203f81f80ce060024410202f01680a403a01a0076701d80dc06803381780a004f024809801dc403f81b80d602f014806801d74038811e060028012208502f00f803000e9601b007802d01500a4019c0c3880f803e01c00d004901f00a404801f003f101fc0f1070830016009d0488214050020e203f81e20e1060027412202c0107f033818006f03200bf5797403880fe078826005e029010007c03a00a0025d02aa071013002f014808003e01d00500135887100fe079026808003e01d00c8032aa07100ec03801800bc05202000f8066aa071025812803400e006002d014809003a004c685540e202b815005e016808003e01dc681c409702b81580290077083781760b704f8244109c403f81d809e03001780a804001fba00f907883841a80cf04f0244043974ba01c504e01b80c805e01f00bc05a029010007c032004e283f41e20e106f034013e091,0x1e8d1e0d1d9d1d461cfd1cb41c271b8d1ae61a731a02199f191f18d6188c181d179d171f16ac162c15d6153c14d6144b13be134b12cb126911b5115c10eb109410720fe50f650eb10e0c0d580cbe0c400bb50b440aaa0a6b09b7092d08c9083c07e5074b06c0064f0606055f04d2045203d2033802b8025f02090198012500640000) else (0xe203fc1e20e106002c412202f01680a004001de203f81e20e106002c40f202f0168083880cc06002700f406e01800bc05a02900ff101e20c0017808003dfe0f107082f81760b704f8244076037f205c02480f005202000e8064019c407883941600a9050027c123c407e83c41ca0b005702a4123c407e83c41ca0a904e0260123c407f03f41e20ec07503981c20b0057027c123c407e83c41c20c005881b805e01ee106b835017c0b704f8268123e20c00487e83e81e20e507082b7b583f81f40f80760394176081ed61c407f03e01e20e507082c015c0a9040f6b35887101fc0c003c81900c202f010007c01dac438811e07e01f40f2072032018405a02900f8067880f106782c015e084eac6b10e201f40f207003080b405402000f8064011ac4388070032013c06202f013808003e01a8003fc1e20e5070833c161c408003fc1e20d406782b4133ac438811f03e81e40e0061,0xaa00a08098a08ff08b5083807c907650701069d060505940531050f04c6046003d303390292024801a1011400bd00590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1752 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9623 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000008002000200000001000200000002000000000000000000000000a10120000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9624 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9624 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9624 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9624 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9624 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9624 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9624 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9624 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9624 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9624 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9624 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9624 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9624 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9624 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9624 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9624 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9624 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9624 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9624 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9624 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9624 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9624 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9624 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9624 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9624 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9624 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9624 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 24, refAt (1728+i.val)<9624 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1752) : refAt i<9624 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9624, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1752) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9624, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1752
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8f0374c32bc0dd30cc70374c0ed40dd301e90374c25dc0dd30d1d0374c0d440dd3001b0374c161c0dd309610374c1d3c0dd306a30374c207c0dd303df0374c16940dd30cc90374c0f4c0dd303d90374c27640dd300ed04eb4072e1b2e01cb82228072e039606e982d281ba612ee074e8304c00840c130da90304c0a9c0c13074d0304c0ad40c1303cb0304c0f240c1303c70304c365c0c130d410304c32340c1302a50304c072c0c1303bf0304c0eec0c130c8f0304c0ed40c1303b10304c161c0c130a5f0304c1a8c0c130da10304c1b240c1307cd0304c0f4c0c13074f0304c28ec0c130cc90304c010c0c1300490304c2e1c0c13045503f74072e1b2e01cb811d8072e004201cb86d48072e054e01cb815a8072e079a01cb86a08072e06d601cb81b48072e088a01cb82d28072e078a01cb83a78072e138e01cb81318072e070601cb843a8072e1b4201cb826a8072e08f201cb85fe8072e049601cb84168072e098601cb869a8072e106e08768010c0f1c0043030f0010c36a40043074d0010c365c0043060b0010c0f2c0043029b0010c3504004302cd0010c0b5400430c8d0010c0ee4004303bd0010c0adc004301fb0010c072c004300210304c21bc0c1306090374c01440dd302fd0374c1c8c0dd303bf0374c0eec0dd30c8f0374c0ed40dd303b10374c23540dd30cc70374c006c0dd3044b0374c23b40dd309990374c32b40dd30cfd0374c202c0dd303210374c245c0dd306230374c1c2c0dd306e9049dc2acc12770573049dc05740f0508d581da82356076208d5817e82356079608d5803282356078e08d58187823560e9a08d5864682356077208d581de823560bb608d5847682356133208d586568235619fa08d5819082356123608d582eb82356122e08d58311823560c4208d580be823560dd20ab28391c16fc0e470d550391c28641ab9060986cb8182605aa06098646818260772060981de818261922060981db8182607c6060982c38182619020609865581826189a060981da81826033a06098647818260776060981df818261aea060986b98240a004301cb0010c0adc00430da90010c365c0043060b0010c0a6c00430d410010c0b34004302d50010c3234004303b90010c0ef4004306090010c1eac004303bf0010c0eec00430c8f0010c0ed4004303b10010c00840e470caf0391c331c0e47044b0391c23b40e470cc90391c0f140e470cdf05ac4008605aa002186a080086059a002186cb800860c160021815b80086039600218304800860f56002181df8008607760021864780086076a002181d880086078e002180288008607960021803280086061e002186d480086054e002183a680086191a002181dc80086077a0021815280086120e00218451800860bb600218476800861992002185a18008619be0021846a80086161a00218082800860e46002181d7800860d860021831d80086116e00218010824ee0ae6093b8219824ee02aa0a1e845bc182c116f09bd045bc024c12ad05fd8159817f6079605fd852b817f600e60cfe82edc0f2c0bb7006502edc241c0bb7003102edc0ed40bb703b102edc0bf40bb703c702edc01440bb702b302edc1d340bb702b502edc22dc0bb70b2302edc1b0c0bb70d0b02edc176c0bfb03af02fec020c0bfb05fd04aa4228e054208a382bd8345a0f570cef03d5c35741aa9060980e5818261b2e060980fd81826056e060986d4818260e9a060983058182605aa0609864881826076e060986278182607c6060982c381826190206098655818260bb2060980cd81826076a0609862681826191e060981dd81826077e0609858d81826169a060986b78240a03970d9700e5c07ec039702b300e5c0ad4039703cd00e5c350403970c8d00e5c0ee403970dad00e5c0a24039707ab00e5c072c0c1301cf0304c0efc0c1303bb0304c323c0c130caf0304c35ec0c13084b0304c0f7c0c130ced01ec4073e05be01cf81e58073e00ca01cf86d48073e0e9a01cf81e38073e1b2e01cf814d8073e05aa01cf86488073e076e01cf81d98073e088a01cf82f38073e0f7a01cf80e7818260896060984c781826198e06098481818261aca060981dd818260b1a0609800c834ea089703c70225c01440897001b069e4073e05aa01cf816f8073e0f7a01cf82f38073e088a01cf81e58073e00ca01cf83a68073e078e01cf86a08073e192201cf84488073e194601cf86bd8073e168a01cf800c834ea039707ab00e5c36b4039702b700e5c36a4039702b500e5c0f2c039703c900e5c0f1c03970d9700e5c350403970c8d00e5c0ee4039701cb00e7c0efc039f03bb00e7c323c039f03b500e7c0ec4039f01cf0225c1b24089701eb0225c3594089703df0225c35f40897078d0225c0064089703d30225c001414cd01cf86d48073e079601cf80188073e05fa01cf81e38073e00a201cf84378073e00ca01cf81878073e0e9a01cf84118073e0ff201cf86a08073e191a01cf81dc8073e0c1201cf800d8073e05e201cf86568073e0bb601cf86a58073e064201cf800c8073e07b201cf83178073e07be01cf81328073e059e064a80e5c1eac039702fd00e5c0f1c0397005100e5c36b40397028900e5c1b4c039702df00e5c365c039701cf00e5c0adc039703cb00e5c01940397030f00e5c36a40397074d00e5c3504039702d500e5c1ef403970d6300e5c175c03970b7b00e5c2de4039707e300e5c112c039702d300e5c0a6403970b2300e5c228c03970ca500e5c2d140397026500e5c359403970a9700e5c072c127507ab86d681eae10de07ab86cb81eae03f607ab815b81eae079607ab803281eae1b5207ab83a681eae079a07ab81e381eae1a8207ab816681eae192207ab81db81eae07c607ab82c381eae190607ab862681eae076a07ab841a81eae191e07ab81dd81eae077e07ab822281eae1b5e07ab836281eae120607ab80f481eae1af607ab86b381eae003607ab85fd81eae18ea07ab800c81eae0d9e07ab869b81eae01da07ab83d5836c60aea069086d7c36bc1b2d) (ReplayFast.packedGroup 4 0xe5c008403970da900e5c1d34039702b500e5c365c0397060b00e5c0f24039703c700e5c0a6c03970d4100e5c3234039703b900e5c0ef40397040d00e5c072c0c130609049dc1ba4127703bf049dc0eec12770c8f049dc32bc12770cc7049dc0ed41277001b049dc161c12770345049dc1a8c12770da1049dc1bac127703d3049dc1d3c12770ce5049dc0a4c127700ed049dc1694127707b3049dc1334127703e1049dc054c12770b59049dc2cdc18c506e986d481ba60e9a06e9815a81ba6078e06e986cb81ba6053606e986a081ba6059a06e9816a81ba6192206e981db81ba6088a06e982df81ba619de06e982d281ba6078a06e983a781ba6028606e9808281ba60d2a06e9827581ba61b4206e980ca81ba607c606e9859882fe20c1301cb0304c00840c130da90304c0ad40c1303c90304c365c0c130d410304c32340c1303b90304c0ef40c13040d0304c18240dd303bf0374c0eec0dd30c8f0374c0ed40dd303b10374c161c0dd303450374c36840dd306eb0374c1d3c0dd301a70374c16940dd306c90374c2e3407c1060980e5818260042060986d481826054e0609815a818261b2e060986a08182605aa0609864881826076e06098222818260b7e06098677818260b4a0609858b818260e9e060986d080f8a0397002100e5c36a40397074d00e5c0f34039703cb00e5c0f1c03970d9700e5c0a6c03970d4100e5c3234039703b900e5c0ef40397060900e5c072c0dd303bf0374c0eec0dd3))
def a0 : List (Nat × Nat) := [(16,0xe203c41800b103c80bc05a020), (229,0x1c407f03c418007901780b4050020), (231,0x6b10e203fc1e20e106002a00f202f01680a404001c), (549,0x2aa071005e02d014808003e019), (749,0xc685540e200c005e02d014808003e01d), (766,0xc681c4057018409a02d014808003e01d), (884,0x35887101fc0f1070030016007901780a004001c), (913,0x1ac43880f807001e40e006401800bc05a029), (981,0x1ac43880fe07c03800e006401800bc05a029), (1105,0x6af2e807101fc0f101800bc05202000f8074032004), (1115,0x3b597403880fe04f02440bc03e0130080030016), (1130,0x18d03880fc07c038018007903200c005e02d014808003e01d), (1751,0x7101fe0f1070830016202f01680a004001d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15382808054e03960153816f8054e0042015381e58054e00ca015386d48054e0792015386cb8054e0536015386a08054e05aa015386468054e0772015381de8054e0bce015382df8054e0f7a0153829c8054e02a6057581a2815d60aea05fd8375817f6198e05fd81498362202a70c8d00a9c0ee402a703bd00a9c36a402a7050100a9c16fc02a702d500a9c072c02a702df00a9c1ef402a7053900a9c360402a70a1900a9c179c02a703cb00a9c019402a703c700a9c0c3c02a7074d00a9c365c02a70c9100a9c0edc02a703e300a9c32ac02a7090300a9c006c02a70b6f00a9c03ac02a7015302fec05f40bfb07df05b2415d6077605758646815d60772057581de815d61b520575816a815d603960575816f815d60f7a0575829c815d616c6057582f3815d60da605758010815d6079605758032815d60e9a057583fc815d608a6057581e6815d60792057586cb815d61a8205758166815d606d6057581b4815d606720575851a815d6068a05758351815d6144e05758400815d60dd6057582c7815d6055a05758149815d6034e0575844b815d61b12057582c6815d618e20575811a815d604d605758392815d606a205758573815d61376057584e0815d605b6057582c5815d601ae0575807a81e8a0a730a19029cc2e541a99050180e5814060042050181e58140600ca050186d4814060e9a050181e481406078e050186cb814061a82050186468140607720501811d814060512050186c2814060a02053981df814e607be053981dd814e6191e053981da814e60762053982c3814e604b60539852f814e6068a05398351814e608ee05398364814e6100205398375814e607a605398169814e6055a05398149814e60df60539803d81d1a0a030d410280c00840a0301cb0280c0a240a030d850280c365c0a03023b0280c0b2c0a0306d30280c0f2c0a0300650280c0f1c0a03030f0280c36a40a0302a70280c182c0a0307f90280c114c0a0303cd0280c0f240a0302cd0280c0dac0a0302d50280c23140a0303210280c17f40a0300bd0280c1b140a0309030280c07a40a0308590280c0d440a03084b0280c359c0a030501029cc323c0a7303b5029cc161c0a73025b029cc0ce40a730a35029cc0d140a73047b029cc289c0a730ae7029cc20040a7306eb029cc0b440a73071f029cc20e40a73043d029cc08040a730293029cc06b40a7301dd029cc22540a7302c7029cc1fb40a7302db029cc05ac09fd050181e58140600ca050183a681406078e050181dd814060b1e050182c6814060b160501807681406003205018095814060a020539829c815d6112e0575803d815d60aea0b7a829cc179c0a730445029cc1b3c0a730891029cc178c0a7303cb029cc01940a7307f9029cc0f1c0a730057029cc01640a730d87029cc2ccc0a7307ff029cc17dc0a730035029cc25ac0a73074b027a414060bce05018222814060d9e050183a6814060796050181e38140609be050183d081406125e05f68059c0f34016703510059c2164016701e90059c08ec0167060b0059c114c016703cb0059c0f24016703c70059c0dac016703390059c28d4016703450059c2b9c016709d90059c10f4016707730059c1fcc016702c70059c27540167088b0059c02cc0a7100bd8165802f6118a00bd86a0802f6051200bd86c2802f61b2e00bd811d802f60e9a00bd81e5802f6079200bd8166802f6192200bd81db802f6076200bd81f1802f6076a00bd812d802f6068a00bd8351802f6191e00bd8436802f608ee00bd8400802f60dd600bd82c7802f6077600bd82c5802f605a600bd8156802f6052600bd82c6802f6019e00bd844b802f6017a050185bd81406125e0501807181406016605018378814020bfb02cb02fec072c0bfb08c502fec35040bfb002102fec0a240bfb0d8502fec21bc0bfb03cb02fec01940bfb0da902fec1d340bfb03c902fec0f1c0bfb0d9702fec0b340bfb02d502fec17f40d370609034dc2fec0d370a5f034dc1b240d37077d069c41826079606098018818260bce06098222818260e9a060981e381826003206098367818261ac20609844b818261b0e04de82fec36a40bfb074d02fec0f2c0bfb03c902fec0f1c0bfb0d4102fec0b340bfb0c9102fec0edc0bfb03b102fec0f8c0bfb03b502fec0d140bfb0c8f02fec20040bfb03bb02fec0ab40bfb058d02fec00640bfb0d61044b4072e1b5201cb86cb8072e0c1601cb814d8072e1a8201cb81668072e05aa01cb86468072e077201cb81de8072e039605fd8042817f60c1205fd83d5817f6077e05fd81dd817f6191e05fd81da817f6076205fd82fe81a6e195e069b866381a6e0896069b847681a6e1992069b81e281a6e19be0b5882fec0b540bfb0d4102fec0b340bfb0d9702fec182c0bfb01cb02fec02140bfb060902fec1eac0bfb03bf02fec0eec0bfb0c8f02fec0ed40bfb03b102fec0f1c0bfb005102fec00840bfb03cb02fec01940bfb0da902fec0a9c0bfb074d02fec0ad40bfb07f902fec32340bfb03b902fec0ef40bfb02a502fec00c40bfb05db02fec23540bfb08ed02fec33240bfb05fd034dc2d0c0d370cdf034dc0f640d370105034dc08dc0d370ba1034dc0a640d370407034dc2bf40d370297034dc0b4c0d35060980e5818261b52060986cb81826053606098451818260c12093b81df824ee0776093b8657824ee198e093b84bb824ee0896093b83a7833220c130d970304c11140c130609049dc16941277097703a74228e1b2e08a3811d8228e039608a380428228e079608a380328228e1b5208a381e38228e191a08a381dc8228e077a08a381528228e120e08a383048228e077e08a381dd8228e191e08a381da8228e0bb608a381d88228e199208a38451824ee0d92093b81e2824ee0e9e093b84e3824ee174e093b80a1824ee1a0e03de8304c02140c130da90304c0f340c130d410304c0b340c1303690304c11140c1305a50304c0f140c13074f0304c1a540c1302630304c0e0c0c1303530304c21d40c13081b0304c0b6c1b55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x153015dc0efc057703bb015dc323c057703b5015dc161c05770021015dc3504057703c9015dc0d14057706eb015dc0a4c05770c8d015dc365c057706a3015dc0f4c05770da9015dc0ec4057701a7015dc1b24057706fb015dc0124057701cb015dc14040577025b015dc05ac05770801015dc0ab40577074d015dc023c05770b83015dc0c3c05770823015dc0a9c057707cd015dc02340577031f015dc051405770043015dc15d405770caf015dc0dac05770a35015dc0ce405770a27015dc1c7c057701ad015dc0f34057701dd015dc073405770711015dc01ec0577086f015dc0f2c05770065015dc182c057702d5015dc0ee4057703bd015dc32b4057709f7015dc15cc0577080b015dc0c0405770cf5015dc115405770aa9015dc1ebc05770537015dc1394057703df015dc0b24057702bb02fec0b4c0bfb023502fec1c94115d01cd81e68073606a201cd841a8073610de01cd83fc80736079601cd86cb807361a8201cd816680736191a01cd81dc80736077a01cd82068073607c201cd8632807360fca01cd82308073612ba01cd81908073609fe01cd817080736058e01cd867b80736086201cd81ec80736039a086c82bac0efc0aeb03bb02bac323c0aeb03b502bac0ec40aeb06c902bac365c0aeb0d4102bac0dac0aeb03c902bac28d40aeb0da902bac0a9c0aeb074d02bac0f2c0aeb03c702bac32340aeb03b902bac0a940aeb003102bac25e40aeb06f702bac12fc0aeb03df02bac1c9c07b1) (ReplayFast.packedGroup 0 0x15dc0f1c0577))))
def a1 : List (Nat × Nat) := [(89,0x6b12aa07102000f107283841900a904e82440e8058027813409202d010007c03200e), (94,0x6b12e887101fe0f1070830016007901780a805001f), (169,0x6b10e203c418007901780b4050020), (229,0xe203f81e20c003c80bc05a020), (230,0x1ac038817c07f83c41d00e006002c013a09a04602240f207203301800ac02d), (349,0x1c407883000f807901780b4050020), (640,0x1c4078838418007901780b4050020), (668,0x1ac4d5e1c403e81e40c202f016808003e01d), (698,0x358071023c11c07883801800a904c00bc04001d), (772,0x1ac438807d038019009e02f015008003e01d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cf81e48073e1a8201cf81668073e05aa01cf80e780aee1b0a02bb815d80c7e1122031f818f810760d92041d80f5810761afa041d820e811ae0032046b8367811ae0c12046b8158811ae00da046b82fb811ae028a046b808a811ae0a02046b805b811ae18a2046b819d811ae04ce046b81a7811aa0a0303cb0280c0f1c0a0305310280c14d40a03056303f9410760d92041d86d481076054e041d83a681076079a041d86cb810761a82041d81b481076191a041d81dc8107618aa041d819d8107604ce041d8328810761082041d81a78107608d6041d84998107608f2041d82be81076052e041d8158810760532041d81698107601fe041d84e68107600fa0716818fc0a94063f0021018fc0f1c063f030f018fc36a4063f02a7018fc1d34063f0823018fc1fe4063f03cd018fc0f2c063f0d97018fc3504063f0c8d018fc0ee4063f02a1018fc006c063f02f1018fc0734063f0d3f018fc1a14063f0c55018fc1634063f07ef018fc0cec063f0651018fc24b4063f0455018fc15f4063f0259018fc277c07a502bb86d480aee079a02bb86a080aee059a02bb816a80aee192202bb81db80aee076202bb81f280aee076a02bb819d80aee04ce02bb81a780aee08d602bb864780aee056202bb81dd80aee0c12058c80e7c0b2c039f08c500e7c179c039f044500e7c36a4039f03cb00e7c0f1c039f0d9700e7c3504039f02cd00e7c3244039f03b700e7c0adc039f01f900e7c0f94039f058900e7c2244039f03b500e7c323c039f03bb00e7c0734039f0bed00e7c07ac039f0d6500e7c1634039f001900e7c1b3c039f0d61030b40736078e01cd802880736054201cd82bd80736003601cd83b8834520397044500e5c1694039709c700e5c365c0397023b00e5c054c0397002100e5c36a4039703cd00e5c0f2c039703c900e5c35040397036900e5c346c039703c500e5c1d3c0397026300e5c0e0c03970a7d00e5c13540397058900e5c30d4039702c700e5c20b4039703b500e5c242c03970c8f00e5c2fb4039703bb00e5c07ac0397034700e5c2e9c039708e300e5c074c0397024100e5c1634039702c900e5c115c0397001900e5c0a741149015380108054e1b52015384118054e0ff2015381e38054e1b2e0153814d8054e1a82015381668054e05aa015386468054e0772015381de8054e1922015381db8054e111e015384488054e02a601cb82df8072e143201cb80e58073605be01cd83de807361b0201cd86ba80736120601cd86b9807360e2201cd863b807361ae201cd822a807360c8a01cd8675807361016089880e5c054c039705bf00e5c286403970c9100e5c0edc03970d9700e5c008403970bbb00e5c1114039705a500e5c36a4039702a700e5c1d340397060b00e5c1ba4039703c500e5c1d3c03970b1300e5c041403970b2700e5c2d3416a1015386488054e076e015380108054e111e015384488054e1b2e015385dd8054e088a015382d28054e056a015383058054e0ff2015382298054e079a015381e48054e078e015386a08054e06d60153811d8054e138e015380a98072e0e9e01cb81e18072e0da601cb81908072e039601cd836280736120601cd80f48073610b201cd85188073606a201cd86b38073617d201cd86288073604b601cd819c80736146a01cd81a28073601da01cd823d80736144e01cd857380736100201cd83758073605a201cd838f80736107201cd821e80736040201cd814980736052a01cd844a80736058e01cd83338073605b601cd80b5813fa039709ef00e5c0ed403970c8f00e5c0eec03970d4100e5c3244039703b700e5c365c03970bbb00e5c1114039705a500e5c271c039702b500e5c054c0397074f00e5c36140397058d00e5c0f0c03970da900e5c1d34039703cd00e5c0b34039702d500e5c1824039702b100e5c072c039b057f00e6c0cec039b026700e6c0d3c08d501cb84f78072e076a01cb86478072e077601cb86a08072e192201cb81db8072e1b2e01cb85dd8072e1b0a01cb82c68072e047601cb84478072e054e01cb81e58072e079201cb81e38072e04b601cb83a18072e14be01cb84368072e17da01cb83e68072e0f220c5280a9c2eec02a703cd00a9c0f2c02a7036900a9c368402a70a7d02bf40086078e00218187800861b52002183a6800861b2e002183058008607960021814d800861a820021816680086191a002181dc80086077a002180108054e0396015384378054e02a601cd802880736010a01cd817e80736039a01cf81df8073e077601cf86478073e076a01cf81d88073e039e02bb846a80aee198e02bb800d80aee089602bb847680aee133202bb865680aee19fa02bb840580aee106a02bb819080aee122e02bb831180aee0e1602bb820e80aee0ae602bb855980aee02ba078280e7c0abc039f02b300e7c0ad4039f03cb00e7c0f1c039f023b00e7c0a24039f0d8500e7c0f7c039f001900e7c33b4039f0a6700e7c0f64039f02cf04364073602a601cd817e80736010a01cd81e38073600a201cd815780736039601cd816f80736004201cd81e58073600ca01cd8187807361b5201cd83a6807361b2e01cd8305807361a8201cd81668073605aa01cd8391807360f7a01cd814480736039e01cd8304807361b0a01cd8483807360bae01cd85a28073608aa01cd85bd833c202a701cb00a9c008402a703c700a9c0c3c02a70da900a9c0a9c02a7074d00a9c208c02a703cd00a9c0f2402a70d9700a9c350402a7036b00a9c323402a703b900a9c140402a7015300e6c0efc039b03bb00e6c323c039b03b500e6c0ec4039b058700e6c096c039b033900e6c28d4039b034500e6c1a8c039b0a2700e6c2004039b06eb00e6c0f4c039b071f00e6c0ab4039b029300e6c069c039b06c900e6c1f34039b06fb00e6c010c039b004900e6c023c039b010900e6c05ac039b0b8300e6c0234039b031f00e6c0514039b057500e6c32bc039b01ad00e6c0774039b01cd015dc0aec0a6f0a53029bc1d9c0a6f03df029bc0f640a6f0235029bc09941239) (ReplayFast.packedGroup 4 0x18fc3504063f01cb018fc1114063f05a5018fc271c063f02bb018fc3614063f01cf018fc0b2c063f08c5018fc0f1c063f0153018fc0144063f05e7018fc0084063f0da9018fc1d34063f03cd018fc0f2c063f0d97018fc0b34063f031f020ec1b14083b01e9020ec28c4083b084b020ec359c083b0c55020ec314c083b0c51020ec0064083b06cf020ec2f4c083b011f020ec000c083b05f7020ec1bec083b0145020ec02dc0a75031f86a080c7e1b0a031f86cb80c7e0476031f801080c7e1b52031f83a680c7e079a031f81e380c7e1922031f81db80c7e0762031f81f280c7e076a031f813380c7e1462031f81a780c7e125a031f864780c7e08f2031f860f80c7e0a36031f812c80c7e0b1e031f816980c7e0032031f815880c7e0006031f838b80c7e00f606fa815dc073c057702cb015dc072c057708c5015dc1114057705a5015dc271c05770153015dc179c05770021015dc0f1c0577030f015dc36a40577074d015dc0f34057703cb015dc365c05770d41015dc0b3405770c91015dc0edc057702b7015dc07e4057703e5015dc30d405770891015dc240c05770d7b015dc212c05770d11015dc315405770c53015dc051405770019015dc1b3c05770bd302fb4073e059601cf80e58073e118a01cf81908073e088a01cf82d28073e138e01cf86cb8073e047601cf81e38073e02a601cf80288073e0bce01cf80108073e1b5201cf81e68073e0796))
def a2 : List (Nat × Nat) := [(16,0x7101e20c003c80bc05a020), (169,0x35887101e20c003c80bc050020), (229,0x6b10e203f81e20e106001e405e020), (230,0xba05540e200c005e029010007c03a019), (231,0x6b10e203c41c20c003c80bc04001d), (349,0x6b10e203c41c20c005881e405e020), (399,0x6b10e203c41c20c003c80bc040019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb85c68072e009601cb83648072e12fe01cb84898072e07be01cb811a8072e04d601cb86c18072e037a01cb84e18072e05c201cb81e98072e01ae0abc80b8c054c02e3007900b8c0efc02e303bb00b8c350402e3002100b8c323c02e303b500b8c162402e3026700b8c365c02e3033b00b8c26cc02e30caf00b8c0f3402e3034f00b8c146c02e302b100b8c323402e303b900b8c194402e303d900b8c0f1c02e309ef00b8c014402e30da900b8c1d3402e303cb00b8c0b3402e303bd00b8c072c02e3017100e7c0b74039f05d900e7c148c039f032100e7c03fc039f074f00e7c3184039f062100e7c2e54039f079900e7c16940ae501cb81738072e003201cb84c38072e134201cb83a38072e00fe061a80b8c365c02e303cd00b8c008402e3007900b8c0efc02e303bb00b8c323c02e303b500b8c162402e301f900b8c350402e3026700b8c251c02e303c900b8c0ec402e30da900b8c27bc02e3033b00b8c26cc02e30caf00b8c054c02e3017100e5c1b24039701d100e5c244c0397034700e5c0f2c0397034f00e5c146c0397021300e5c08340397065100e5c1d0c039702b500e5c182c0397045300e5c0da403970c8d00e5c0ee4039703df00e5c08d4039701bd00e5c072c039f04c500e7c0e0c039f056f00e7c1264039f035900e7c0d94039f036700e7c1004039f087b00e7c17bc040901cb81e58072e00f201cb81df8072e077601cb86a08072e004201cb86478072e076a01cb82c48072e04ce01cb86cb8072e067601cb84d98072e195e01cb86d48072e03f201cb81b48072e108201cb814b8072e191a01cb81dc8072e079a01cb83288072e07b201cb80e58073e01ee01cf832c8073e009601cf81ef8073e046a01cf80a98073e006201cf81d88073e0e9a01cf83058073e13a601cf853e8073e04b201cf86728073e16020c3c80e5c365c039703cd00e5c00840397007900e5c0efc039703bb00e5c323c039703b500e5c1624039701f900e5c35040397026700e5c251c03970c8d00e5c0ee4039703df00e5c06f40397023500e5c0ec403970da900e5c27bc0397033b00e5c26cc03970caf00e5c054c0397017100e5c1b240397091300e5c0f2c0397034f00e5c146c0397021300e5c08340397036900e5c21040397029700e5c0f1c0397005100e5c19440397074300e5c0a9c0397074d00e5c0ad40397060b00e5c0ef40397040d00e5c0f8403970c6500e5c16940397038300e5c15bc039702c700e5c12640397065900e5c0d640397036500e5c0d9c0397009100e5c10040397087b00e5c255c039705ef04a6405c6191a017181dc805c6077a01718485805c6078a01718630805c60b4a0b8c80a9c01e402a703bf00a9c0eec02a70d4100a9c008402a70c8f00a9c0ed402a7058900a9c099c02a70d9700a9c0cec02a709b300a9c32bc02a703cd00a9c0d3c02a7051b00a9c0ac402a701f900a9c251c02a7029100a9c0da402a7084100a9c06cc02a7029700a9c323402a703b900a9c194402a703d900a9c0f1c02a709ef00a9c014402a703b100a9c0c3c02a70da900a9c0a9c02a7074d00a9c0ad402a707f900a9c0f2c02a703bd00a9c08ec02a7015300b8c0a2402e30d8500b8c24b402e3047900b8c0f7c02e3025900b8c0b4c02e3001900b8c1d1c02e303d300b8c01f402e3007f00b8c026402e309df00b8c262c02e3059d00b8c27cc02e3091104e74054e1a82015380108054e00f2015381df8054e0776015386478054e076a015382c48054e0796015381e68054e069e015386cb8054e0a36015381098054e1b2a0153811d8054e04ce0153819d8054e1366015386578054e0562015380fc8054e06d2015384208054e03660153814b8054e191a015381dc8054e0ca2015381ec8054e078e015384f78054e00a20153846d8054e0762015386d48054e054e015383a68054e059a015380a9805c60d92017184ba805c6126a0171868c805c607be017184e7805c600fa074680a9c1d3c02a705a500a9c0f2c02a703c700a9c323402a703b900a9c0ef402a7090b00a9c0bc402a70a3700a9c10b402a70c6300a9c010c02a707750552401e60042007986d4801e60e9a007981e6801e6078e007986cb801e60536007986a0801e6059a0079816a801e6191a007981dc801e6077a00798648801e6076e007980a9801e600a2007980e5801e60b7e0079850c801e600f20171816f805c60f7a017185b1805c61b02017180b88073e039e031f815d80c7e198e031f848180c7e0776031f81f280c7e0676031f813380c7e0ca2031f81a780c7e0a36031f84d980c7e183a031f815880c7e1512031f844b80c7e0b1e031f82c680c7e0472031f812c80c7e04d6048c815dc360405770321015dc2864057707f9015dc0f1c0577001b015dc1c4405770665015dc2d9c057707ff015dc051c057705a3015dc222c0577016b02ee4073e143201cf816a8073e056e01cf80fc8073e07ca01cf84488073e1ae6090280b8c286402e3074d00b8c1fe402e303cb00b8c0f2402e303c700b8c00c402e3091b00b8c2e5402e3057700b8c05c4039f017700e7c05f4039f05a300e7c2dcc039f09910505401e60b7e0079850c801e6078e00798028801e6088a007982d2801e60bce00798187801e60796007981e2801e61b1e00798587801e6028600798082801e600f201cf83438073e100e01cf80c58073e032a01cf83c182722039703c700e5c054c0397005100e5c1114039705a500e5c179c0397002100e5c36a40397074d00e5c0f34039703cb00e5c365c0397029b00e5c3504039702cd00e5c3244039703b700e5c0b2c0397023b00e5c271c039701cb00e7c1b4c039f08c500e7c073c057702bb018fc3614063f031f020ec331c083b0903020ec0eec083b03e5020ec1634083b033b020ec28c4083b0651020ec0d3c083b092d020ec0064083b06cf020ec31c4083b0c1d020ec146c083b02cf020ec0964083b0913020ec2a1c083b0bd3020ec0ac4083b0c1b020ec2384083b05f7020ec1d1c083b02d7020ec02dc0aa9) (ReplayFast.packedGroup 3 0x9100e7c027c039f015500e7c05b4039f078300e7c0e8c039f080900e7c246c039f016500e7c169c039f08ed00e7c1c24039f05d700e7c1a64039f02f900e7c184c039f02ff00e7c1b24039f0b8b00e7c0b84039f045500e7c0b24039f071700e7c0b4c122901cb80b88072e10de01cb80a98072e1b5201cb81e58072e00f201cb81df8072e077601cb86a08072e004201cb86478072e076a01cb82c48072e04ce01cb86cb8072e067601cb84d98072e195e01cb80188072e03f201cb81b48072e108201cb80d98072e052e01cb86468072e077201cb81e68072e0ca201cb81ec8072e128e01cb81d88072e0e9a01cb83fc8072e077a01cb86568072e18ca01cb81e18072e01ee01cb82d28072e0cb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30f0010c008400f3007900a9c0efc02a703bb00a9c323c02a703b500a9c0ec402a7058900a9c27bc02a7033b00a9c099c02a7065100a9c07e402a7084100a9c0d3c02a7051b00a9c014402a709b300a9c0f6402a7029700a9c0ac402a70caf00a9c00c402a7015300b8c05c4039701cb00e7c0c84039f00ff00e7c1964039f004300e7c01f4039f) (ReplayFast.packedGroup 1 0x10c36a40043074d0010c1fe4004303cd0010c0f2c004303c70010c365c00430d410010c0b34004303690010c3234004303b90010c0ef40043))))
def a3 : List (Nat × Nat) := [(16,0x3880f106001e405e020), (349,0x6b10e201f40f2070032018407c029013008003e019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b500a9c2ef402a708ef00a9c135402a70c0f00a9c323c02a70c3100a9c319c02a702c700a9c20b402a7001300a9c0eec02a70da500a9c1e2c02a703bf00a9c31b402a705f700a9c07ac02a701d300a9c090402a7078900a9c0a4c0e3500d7803c8035e004200d783fc8035e079a00d786cb8035e1a8200d781b48035e17ca00d782c18035e180a00d784348035e191e00d781318035e070600d781468035e10ea00d785ee8035e077600d786a28035e09aa00d782c58035e0b1e00d781638035e00260da4803cc0a9400f30021003cc0f2400f30d97003cc0a6c00f30d41003cc0b5400f30c91003cc27c400f30b2f003cc351c00f30c8f003cc2e4400f306c7003cc0eec00f302a1003cc0efc00f30445003cc224400f305a5003cc1d3c00f302dd003cc367c00f30bdf003cc27a400f30cef06ab400861b2e00218305800860536002186a08008606d200218646800860772002181de800861b5200218010801e61422007982d2801e6199200798222801e6077e007981dd801e602a60079862f801e601ae00798611801e6198e0079803c806de171201b78345806de18b201b7815b806de04ce01b780db8210200f303c7003cc36a400f30d97003cc0a6c00f30021003cc284400f305a5003cc111400f303bf003cc0eec00f300d7003cc331c00f3001b003cc0f3400f3060b003cc308c00f30351003cc054c00f30c5f003cc323400f303b9003cc0ef400f3040d003cc16cc00f30821003cc01e40397086f00e5c0f44039706d300e5c323c039703b500e5c114c039703c900e5c35040397036b00e5c0da403970bf700e5c27bc0397025b00e5c0ce4039701fb00e5c28d40397034500e5c1a8c03970a2700e5c2b9c039706eb00e5c30ec0397029300e5c03a4039704cd00e5c04240397016b00e5c294c03970c2b00e5c08d40397026b00e5c1c94039709bb00e5c27140397047700e5c0b6c03970c1700e5c0b8416c100d786cb8035e0c1600d780108035e02a600d7862f8035e191a00d781dc8035e077a00d782068035e0b6600d784108035e00f200d784378035e07a200d785088035e0b4a00d782228035e077e00d781dd8035e199200d786d48035e0e9a00d781e68035e079600d781e38035e053600d786a08035e06d200d781738035e006200d7807c8035e039600d785c48035e18b200d7819d8035e04ce00d783288035e03f200d784208035e069e00d784a38035e0a3600d7860b8035e052e00d780d98035e056200d7832c8035e009600d7804f8035e021600d782bb8035e12fe00d784048035e0ae200d786158035e0ae600d7811a8035e04d600d780de8035e08f200d784e18035e05c200d7861d8035e01ae09fc80e5c36a4039703cb00e5c00c403970d9700e5c182c0397002100e5c054c03970c5f00e5c3234039703b900e5c0ef40397040d00e5c16cc0397082100e5c01e40397086f00e5c0f4403970c7d00e5c2844039705a500e5c1114039703bf00e5c0eec03970c8f00e5c0ed4039703b100e5c1b0c039703af00e5c33240397074d00e5c0f1c03970d4100e5c2fdc039709ef00e5c096c0397033900e5c019403970b0300e5c29ec03970c4500e5c0bc40397046300e5c1e1c0397066b02b94054e00f2015380108054e1422015382d28054e088a015381df8054e0776015386478054e1992015386d48054e0e9a0153815a8054e1b2e015383058054e079a015381e58054e0792015381e38054e0536015386a08054e06d6015386468054e0772015381de8054e05ce015381448054e02a601cb86118072e198e01cb80f48072e146201cb86bd8072e109601cb800d8072e1ace01cb862c8072e185601cb860b8072e187601cb86768072e146a01cb84ec8276a02a7007900a9c0a2402a70d9700a9c08ec02a7060b00a9c008402a70c8d00a9c0ee402a703bd00a9c103402a705b300a9c208402a7086f00a9c0f4402a70a1100a9c169402a7044500a9c0efc02a703bb00a9c323c02a70cc900a9c36a402a7074d00a9c0f3402a703cb00a9c0f1c02a70d4100a9c0da402a7015300e5c01440397017100e5c31640397033b00e5c099c0397065100e5c07e40397084100e5c0d3c0397051b00e5c11e403970c1700e5c36140397029700e5c0ac4039702d300e5c03fc03970c2b00e5c19640397007d03a3405c6010a05da80a9c01e402a7028900a9c365c02a7023b00a9c008402a70a1100a9c169402a7044500a9c0efc02a703bb00a9c323c02a703b500a9c0ec402a70da900a9c0a9c02a7074d00a9c182c02a703cb00a9c0f2402a703c700a9c350402a70bf700a9c27bc02a70daf00a9c096c02a70a5f00a9c361402a7086d00a9c311402a707cd00a9c30ac02a70791060b401e6004200798508801e60b4a00798222801e6077e007981dd801e61992007986d4801e6056a007986cb801e60c160079814d801e61a8200798660801e600f20153862f8054e02a6017185fb805c602e201cb85c48072e184601cb85a78316202e30d9700b8c182c02e3002100b8c350402e302b500b8c330402e3015300b8c2fdc02e30bff00b8c36a402e3007900b8c317c02e3010500b8c0b3402e30c8d00b8c0ee402e303bd00b8c103402e30a1100b8c1ecc02e3060500b8c098c02e305a500b8c111402e303bf00b8c0eec02e30c8f00b8c332402e3074d00b8c0f3402e303cb00b8c0f2402e303c700b8c0da402e3067f00b8c1e7c02e3079d00b8c343402e3071700b8c110402e30c5900b8c115402e302b700b8c210402e30a7d00b8c0bdc02e3029700b8c0b8402e3039700b8c022c09d5015380fd8368200f303cd003cc0d4c00f30d41003cc0e0c00f30263003cc008400f30a11003cc169400f30445003cc0efc00f303bb003cc323c00f30da9003cc1d3400f302b5003cc365c00f3060b003cc1fe400f303cb003cc0da400f3081b003cc0a3400f30875003cc290c00f302db003cc29f400f304d5003cc305c00f30c23003cc316400f305c7003cc0b1c00f30013003cc00c400f30659003cc027c0745) (ReplayFast.packedGroup 3 0x1b781e5806de088a01b7843e806de0f7a01b782df806de19de01b782d2806de028601b783a7806de161201b78593806de003a01b784ca806de161601b7819280fea02a7002100a9c365c02a7060b00a9c350402a702cd00a9c0b5402a70c9100a9c0adc02a701f700a9c2f9402a703e700a9c160c02a70d5300a9c0ec402a70c8f00a9c352402a703bf01dd4035e004200d786cb8035e01ae015382ec8054e1816015384f48303201af0d97006bc08ec01af0079006bc0bf401af0021006bc1fe401af03cd006bc0f2c01af03c9006bc0f1c01af0d41006bc0b3401af0369006bc035c02a701f700a9c27a402a706c700a9c302c02a70c0300a9c0ec402a7026300a9c0e0c02a7028d00a9c21d402a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd4100e5c0da403970c7b00e5c318403970c6500e5c050c0397026300e5c0e0c039708f100e5c1354039704d700e5c10ec0397075300e5c0b1c039702db00e5c0854039702d300e5c0ab4039701ff00e5c174c0397043700e5c0b24039705f300e5c0e3c0397095b00e5c06040397000f026c406de05e201b781e3806de061e01b78411806de0ff2) (ReplayFast.packedGroup 1 0x3970d9700e5c06fc039706df00e5c0a94039703c700e5c0c3c039707f900e5c0f34039703cb00e5c0f240397))))
def a4 : List (Nat × Nat) := [(16,0x1c4078830005e020), (60,0xe203f81e20c0014008003c01d), (107,0x3880fe0788384180079016808003c01d), (169,0x7101fc0f1070030016209c01680a404001e), (184,0x6342aa071005e02d014808003e01d), (219,0x35887101fc0e006001f00f2070012008003a019), (229,0x174038810007f03c41c00c005802bc13e09803e01e40c003e016808003a014)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd81e5803f61b2e00fd814d803f61a8200fd817e803f601fa015383a88054e051e0153819e8054e02a6019d848d80676033a01b780b6806de02fa01b781fc806de172601b783af806de0a3a01b7814e806de05f201b785c8806de076201b781da806de191e01b781dd806de0b1e01b781df806de034601b7810d806de0b4601b7825e806de052e06fc80a9c0bf402a702a500a9c208c02a707f900a9c0f2c02a703c700a9c323402a703b900a9c0ef402a705bf00a9c300402a703bf00a9c21a402a703bb00a9c310c02a70c8f00a9c0bc402a703b500a9c0fa402a703eb00a9c0ec402a705ff00a9c23b4156900fd8190803f6054a00fd81e3803f6061e00fd8411803f60ff200fd85f2803f617ce00fd8434803f6123600fd865b80fe201af0d97006bc182c01af0d41006bc0b3401af02b7006bc07dc1aa500798437801e60da6007981e6801e60796007981e4801e6078e007986cb801e61a8200798602801e61806007980fb801e60ea2007980df801e604da0079821d801e6075200798104801e6042600798100801e6094200798418801e6070e0079819a82b8a006700210019c0074006700290019c21bc006702df0019c365c0067060b0019c0f240067029b0019c3504006702d50019c324400670b2f0019c351c00670c8f0019c2e44006703bb0019c0efc006707bd0019c338c00670b9302df400a60da6002981e6800a60796002981e4800a6078e002986cb800a61a820029811d800a60512002986d3800a617ca002980fb800a604da00298224800a606da0478800ec0084003b07f9000ec0f2c003b03c7000ec365c003b029b000ec0b54003b0c91000ec01e4003b0029000ec1ff4003b0cc3000ec2e44003b06c7000ec0eec003b03bf000ec1114003b05e5000ec1694003b06c3000ec1d3c003b03c5000ec0ebc003b02dd000ec050c003b00a7000ec035c003b05bf000ec33bc003b01b7000ec03ac003b0b27000ec2c24003b0b47000ec0bfc003b05ab000ec0074006707370019c168c0067003303bd4035e004200d786cb8035e053600d786618035e077600d781df8035e088a00d782d28035e079a00d781e58035e1a8200d781b48035e13d200d784e38035e14fa0be28014c365c005300d70014c00a401fb05d9007ec148c01fb0c0b007ec318401fb0b93007ec21a4189100298152800a600f20029806b800a602a600298010800a61b2e00298305800a6079a002981e4800a6078e0029814d800a61a8200298166800a606d60029816a800a6192200298014803f6172200fd81d8803f6076a00fd81f3803f6191e00fd81dd803f6077e00fd8222803f610fa00fd83de803f60b7e00fd8677803f60b4a00fd80a1803f60e9e00fd8131803f6070600fd81a9803f6010e00fd804d803f60b1a00fd846c803f611ca00fd8080803f6032200fd80ca803f60e7a00fd850a803f6057e00fd8068803f60b1e00fd82c5803f604b200fd810b803f601e600fd8048803f6096e00fd8636803f6048e00fd8127803f6068200fd8517803f6035609ca804dc1b7c0137026f004dc362c013701c3004dc2b8c0137032d004dc0cac0e89008781e38021e0286008781dd8021e079a0087826a8021e09ae008784758021e058e0087816d8021e0b1a008781d58021e0202008780c88021e032a008781ca8021e142a0087815f8021e11de058e8014c0a94005300790014c035c005301530014c0bf4005303c70014c0c3c005300210014c1fe4005303cd0014c0f2c005303c90014c3504005303690014c0b5400530c8d0014c0ee4005302f10014c06dc005303bf0014c0eec00530c8f0014c0ed4005305830014c0ec4005306c70014c00a4010f00a70043c021c0137009b007ec318401fb0c63007ec03ac01fb0263007ec073c01fb04dd007ec0b8401fb0043007ec252401fb0a21007ec159c01fb04db007ec0f4c01fb03d9007ec0a5c01fb02c7007ec20fc01e50029816a800a605fa002980db800a6077e002981dd800a6191e002981da800a6076200298010800a60b06002986cb800a60c16002983fc800a61a8200298166800a6191a002981dc800a6039600298170800a6098a002984a4800a604c6002981e9800a604720029812c800a61ab200298379800a607be00298169800a601e6002981ec800a6002600298014803f601a20aa68014c3234005303b90014c0ef4005308ed0014c00a418c100f386a0803ce04b200f386cb803ce047200f381e6803ce0c1600f38262803ce06a600f381c1803ce04c600f380df803ce079200f381b5803ce042e00f3825b803ce067a00f38048803ce050600f38123803ce049e00f383b7803ce105200f3838f803ce0e7200f380f782b92012303530048c15ac012304b30048c12c40123027f0407400a6078e002980a1800a605e20029817e800a6061e00298411800a60ff2002981e5800a6079200298009800a6177200298384800a600aa0029808a800a601e60029826c800a6008600298030800a60122002980aa800a609ee00298046800a6005206808079c0f1c01e701430079c0f2c01e703c90079c03cc01fb00fd00e8c1dac03a305bd00e8c2d7409d501cb816a8072e05fa01cb80db8072e077e01cb81dd8072e191e01cb81da8072e076201cb80108072e0b0601cb81788072e054201cb81e38072e061e01cb86cb8072e0c1601cb83fc8072e1a8201cb86468072e077201cb80e580746039e01d1867280746129201d1861e80746047201d1812c8074611de01d185958074604ca01d1813780746186e01d181ef80746002601d1806882a9a039f0d9700e7c0084039f03bb00e7c323c039f058300e7c06fc039f06df00e7c0a84039f02a500e7c0f34039f03cb00e7c0f24039f03c700e7c3504039f036900e7c3234039f026300e7c0e0c039f08f100e7c1354039f04d700e7c23ac039f075900e7c1d4c039f021500e7c0ab4039f01ff00e7c10dc039f08bf00e7c1264039f023700e7c23bc039f039d00e7c0f4c039f02cf00e7c1d8c039f000300e7c017c09ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1d86a08007606d6001d81b4800761922001d800e801e6172e00798429801e60542007981d8801e60ffa007986a3801e6076a007981f3801e6191e007980fb801e60776007981df801e601fa00798437801e600520079803c8054e0ea2015381368054e19c6015382df8054e0642015381938054e0652015384a48054e01d6015382c78054e04720153812c8054e03460153810d8054e147e015383088054e0952015382448054e0b16015381688054e0af2015381ad8054e1ab60153807a8054e101a015382018054e0712015381648166a01fb0d97007ec0a6c01fb001d007ec214c01fb03b1007ec0ed401fb0c8f007ec0eec01fb03bf007ec111401fb05a5007ec324401fb0021007ec0f9c01fb01f7007ec350401fb03c9007ec351c01fb0b97007ec182c01fb03cd007ec0dac01fb02d5007ec1d3c01fb03c5007ec098c01fb0383007ec0d4c01fb009b007ec163401fb0033007ec16fc01fb0cef007ec03ac01fb0101007ec252401fb0b47007ec1aac01fb0b4b007ec163c01fb02c7007ec0afc01fb00d1007ec162c01fb02170048400ce079a003386cb800ce1a8200338521800ce13d20c6e800ec0084003b0d97000ec182c003b029b000ec3244003b001d0019c21bc006700290019c01e400670033007ec1ff401fb0cc3007ec2e4401fb03bb007ec0efc01fb0ce3007ec2e4c0b7d00338010800ce003a0033803c800ce064200338019803f6005200fd81e3803f6061e00fd8411803f60ff2) (ReplayFast.packedGroup 0 0x1d8010800761b2e001d8305800760ff2001d81e4800760536))))
def a5 : List (Nat × Nat) := [(14,0x3880f106001e404001e), (20,0x7101fe0f1070830005c01e), (25,0xe203f41e20e106002bc03c01c), (67,0x65f0e204001fa0f407883b01600af04882000fe07903080f8052020), (72,0x1fc0fd07c03d01d80ea07003701a00ce06683101800bb), (77,0x1c407a03c41ca0cf05e02c015e091), (107,0x1c407e03c41c00c005880b805a029), (121,0x7102020fe078838019c0cd064830015e09f), (231,0x6880e204001fc0fd07883801800b004f8184070029012008003a019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8d00e5c0ee4039702d500e5c00740397007900e5c027c039700fd00e5c350403970d9700e5c0084039703bf00e5c0eec03970c8f00e5c160c039701f700e5c0f340397035300e5c0e0c0397009b00e5c0f7c039702fd00e5c1e2c039703c700e5c050c039703bd00e5c0ed4039703b100e5c0b9c0397098700e5c06dc0397026300e5c1b94039702a700e5c182c039702cd00e5c1034039703e100e5c31ec039708ed00e5c1c24039705a500e5c1b0c0397005500e5c04e4039703af00e5c22dc039701c300e5c06040397038f00e5c269c039702db06c94070e078e01c3800f8070e079601c380188070e170e01c382e58070e158e01c3843c8070e13c2095480dbc0f2c036f003100dbc0a94036f06e500dbc0f1c036f030f00dbc0a84036f001b00dbc0bc4036f042d00dbc1ee4036f051100dbc001c036f000f00dbc2224036f0049055a403f605ba00fd8372803f6079600fd82df803f619de00fd83de803f6164e00fd85a6803f6160e00fd8219803f6163200fd832f803f60b4600fd80ca803f6160a00fd8586803f600e20b10804fc01e4013f001d004fc0a9c013f0021004fc0f24013f0d41004fc0b54013f0c91004fc2cbc013f0d47004fc323c013f03bb004fc0efc013f05bf004fc33bc162d00798152801e6003a00798372801e6054e00798010801e6079a007981e5801e6078e007986cb801e60536007986a0801e6059a007981b4801e619220079811d801e600f2009f83fe8027e13e2009f86618027e0776009f81df8027e088a009f84488027e0b4a009f83a78027e078a009f84e38027e04c6009f81c18027e06a6009f840d8027e10ea009f80a18027e14fa009f816d8027e0426009f81078027e18a6009f85f18027e074e009f80fb8027e11de009f862a8027e18a2009f846c8027e020e009f84ef8027e071e009f80c182b1a00f3001d003cc0f2c00f30031003cc0a9400f306e5003cc0a9c00f303c7003cc0c3c00f30021003cc1fe400f303c9003cc365c00f30c8d003cc0ee400f303bd003cc01e4013f02fd004fc027c01fb074f007ec169401fb0cc9007ec111401fb03bf007ec0eec01fb0c8f007ec0ed401fb0583007ec0ec401fb01f7007ec03f4036f032100dbc175c036f019d00dbc1b24036f01eb00dbc0d1c036f081d00dbc1cc4036f0a9900dbc0f64036f03df00dbc0f4c036f001300dbc03fc036f08bb00dbc277c036f08790344406760bae019d8411806760ff2019d81e58067605e2019d85388067607d2019d82da815ca01fb0d97007ec008401fb009f007ec1d3c01fb05a5007ec111401fb03bf007ec0eec01fb0c8f007ec160c01fb01f7007ec0ed401fb03b1007ec332401fb0c8d007ec0ee401fb03bd007ec1ecc01fb0079007ec0bf401fb02a5007ec007401fb02a7007ec0f2c01fb03c9007ec0f1c01fb0d41007ec0b3401fb040d007ec318c01fb0143007ec03f4033b0c4700cec07ac033b034700cec2074033b073100cec2a64033b0c3700cec30b4033b0c3d00cec004c033b010700cec1e2c033b05a900cec047c033b00cf00cec277c033b05b100cec21e4033b00550693403f6088a00fd81df803f6077600fd8647803f6076a00fd81d8803f6004200fd82c1803f6003a00fd81e5803f6006200fd8152803f60dca00fd81e3803f61b2e00fd8646803f6077200fd81de803f6054200fd800d803f6008600fd81ec803f613c600fd8616803f6020e00fd81cd803f6085a00fd8024803f6000e00fd800782ad2008703cb0021c0f1c008700130021c28dc0087042d0021c010c01fb069902dd4027e00f2009f86cb8027e0476009f800e8027e0796009f80188027e054a009f83728027e054e009f83fc8027e079a009f86a08027e06d2009f86468027e0772009f81318027e0706009f81a98027e1036009f81468027e10ea009f816d8027e09aa009f81638027e0ba6009f807e8027e03ee009f84ee8027e073a009f84778027e08f2009f81678027e05a6009f80ce8027e077e009f81ec8027e07be009f81dd8027e07a6009f80098027e191e009f832c8027e076a009f80258027e013e01b781d8806de073601b781d1806de13be01b7817d8256a033b03cd00cec3504033b038300cec098c033b028d00cec1354033b082d00cec0b04033b035300cec206c033b02db00cec0f2c033b001d00cec1b94033b02c700cec174c033b036900cec21d4033b02dd00cec0bf4033b0d9700cec08ec033b060b00cec0f1c033b02d500cec3234033b044500cec178c033b05e500cec1adc033b07bd00cec050c033b015300cec0674036f03bb00dbc0f4c036f0c8f00dbc347c036f03b500dbc0ec4036f089100dbc1b24036f043500dbc238c036f0b8700dbc0b24036f018101c7406760b16019d82c6806760026019d8083806760cb2019d80c080e3a02a703cb00a9c00c402a706e500a9c0f1c02a7030f00a9c208c02a707f900a9c0bc402a7076900a9c19bc02a703e900a9c010c02a7004b00a9c237402a7032500a9c1e0402a7059301ff403f6079a00fd86a0803f6070600fd8131803f6051a00fd826a803f6058e00fd81b4803f610ea00fd803c803f605fa00fd86cb803f6047600fd800e803f6079600fd8018803f6004200fd81e3803f6059a00fd81b5803f6192200fd81f3803f60b0600fd8606803f6182200fd81d8803f6191e00fd8009803f6077600fd832c803f6077e00fd8030803f6013e00fd8689803f6116600fd8364803f60bee00fd85d3803f6119e00fd8261803f6056e0478803cc365c00f3023b003cc0a9400f3001d003cc1b9400f302a7003cc008400f303cd003cc0f2c00f303c7003cc350400f30369003cc2efc00f30b2f003cc323c00f303bb003cc0efc00f30445003cc169400f3074f003cc0f1400f309c7003cc098c00f30383003cc0d4c00f3081b003cc21d400f30143003cc135400f3047b003cc11e400f302db003cc162c00f302c7003cc20b400f3025b003cc0b4c00f30013003cc34d400f30877003cc196400f302c9003cc0604071d) (ReplayFast.packedGroup 3 0x1cb816d80e3a01df0c8d0077c0ee401df03bd0077c0b9c01df001d0077c01e401df02d50077c027c01df00fd0077c350401df0d970077c008401df03bf0077c0eec01df0c8f0077c160c01df01f70077c0f3401df03530077c0e0c01df009b0077c0f7c01df09870077c182c01df03cb0077c0f6401df01cb0077c318401df0cff0077c03dc01df00d10077c042c01df08ad0077c03bc072101cb86468072e077201cb816a8072e003a01cb803c8072e013e01cb807e8072e1a8201cb86cb8072e004201cb81df8072e077601cb86478072e0b0601cb80fb8072e079a01cb81a98072e070601cb804d8072e07be01cb81e58072e039601d180cd8074619fe01d1808582992039703cb00e5c004c0397))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f900e8c0f3403a303c900e8c23b403a301cb00e8c197c03a3061b00e8c2b1c03a3029900e8c0a3c03a302f700e8c2e1c03a30a5900e8c0fa403a3018100e8c0b4c03a3032500e8c14340b4d01cb82068072e07c201cb82d28072e078e01cb80a18072e079a01cb81668072e014201cb80c18072e116601cb84d38072e0e1201cb86c98072e0272) (ReplayFast.packedGroup 1 0xe8c0f1c03a3014300e8c0b9c03a3098700e8c0f2c03a3003100e8c1b9403a3030f00e8c208c03a3))))
def a6 : List (Nat × Nat) := [(33,0x1c08d5e1c403f81e409a02d010007c03a019), (60,0xe203f81e20e106001e404001d), (79,0x1c407f03c418007901680a004001d), (119,0x3880fe07e83c41980c003c80b404001d), (126,0x6b10e203f81fa0e006001e40e002d014808003e01d), (169,0x7100fe07903901700ac029012008804001f00e806402400a), (206,0x702357955038807d03a00e005a024010007c03a019), (219,0x35797403880e003c817805a029010007c03a019), (225,0x2bf155038811c02f013c09a02d010007c03a017), (229,0x357871023e0fe07c03b01ca0e003f81e40c005e02780f805a01a), (232,0x1abcba01c407f03e01d80e507002c015e07f03c818009e02d012008003e01d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31007ec1b9401fb0021007ec365c01fb060b007ec0f2401fb03c7007ec350401fb02d5007ec323401fb03b9007ec0ef401fb0c91007ec2cbc01fb0d47007ec323c01fb03bb007ec0efc01fb05bf007ec338c01fb07bd007ec224401fb0b95007ec0c8401fb00f9007ec360401fb0899007ec19d401fb06cb007ec2e6401fb05a3007ec007c01fb016d007ec172c0c4100ef800a803be10de00ef800e803be079600ef8018803be054a00ef8153803be004200ef81e6803be1b2e00ef86a0803be06d200ef8648803be047600ef8144803be00f200ef804f803be195200ef81f3803be0b0600ef8602803be076200ef8647803be077600ef8077803f617c600fd819d803f604ce00fd8328803f603f200fd8420803f6069e00fd846d803f60a3600fd8496803f60b1600fd86c2803f6052e00fd80d9803f6056200fd812c803f601fe00fd8619803f618d200fd832c803f613be00fd843c803f607aa00fd8061814ca01df00210077c005401df086f0077c350401df0d970077c027c01df0c050077c0c8401df001d0077c01e401df03c70077c0c3c01df08230077c1fe401df03cb0077c0bf401df00ef007ec0bdc01fb03e905c3403be004200ef86a0803be1b2e00ef800a803be013e00ef82c1803be191e00ef81dd803be077e00ef800e803be00f200ef817e803be078e00ef8187803be10de00ef8602803be0bae00ef8077803f60d2200fd8289803f6064200fd8654803f6047600fd8152803f6054e00fd8411803f60ff200fd81e5803f6079200fd8563803f600c600fd803a803f607da00fd814e803f6196e00fd80f5803f61afa00fd84a2803f618d200fd808f803f614c600fd8687803f6075a00fd815b803f6102a073e804fc07dc013d00ef800e803be004200ef800a803be00f200ef817e803be078e00ef8187803be05aa00ef816f803be0f7a00ef82eb803be064200ef8152803be104600ef83fc803be079600ef86cb803be195200ef8619803be1aca00ef80f5803be17ba00ef865b803be14e200ef81f4803be0a5205a2803cc0a2400f302df003cc0f2400f303c7003cc365c00f30d41003cc0b5400f30bbf003cc2cbc00f30d85003cc323c00f303bb003cc0efc00f3058d003cc1ef400f3009f003cc2f7c00f300790077c297c01df06910077c1df417b9009f81448027e0476009f81368027e0892009f81b6811e200f30d97003cc2efc00f303cb003cc0f2400f303c7003cc350400f30bdf003cc297c00f306a3003cc2f7400f30713063440056003a001581e580056006200158152800560dca00158153800560042001586cb800560c16001581e38005605360015816a8005600f20015800a8027e1986009f81dd8027e077e009f82228027e0bc6009f82f28027e0b7e009f86778027e0b4a009f858a8027e0e9e009f81e28027e18f2009f85938027e169a009f84fd8027e0cbe009f82ca8027e0866009f82d18027e160a009f84a88027e05de03fc800ac01e4002b02a5000ac0074002b06e5000ac0a9c002b0021000ac365c002b060b000ac0f2c002b03c9000ac0f1c002b0d41000ac0b34002b0c8d000ac0ee4002b03bd000ac1034002b02e7000ac027c002b00150077c1d3c01df0ce50077c169401df07b30077c111401df03e10077c0efc01df0b530077c2e3401df03bb0077c323c01df03b50077c0ec401df06c90077c279401df03df0077c261c01df00ef007ec012c01fb016d007ec060401fb06cb007ec246c01fb008b007ec318c01fb05a90275403be0e9e00ef8664803be0dca00ef81e5803be078e00ef8646803be077200ef81de803be170e00ef8219803be158e00ef80b7803be030600ef848d803be142e0c62800ac027c002b0079000ac0a94002b001d000ac1b94002b02a7000ac0084002b0d97000ac182c002b03cd000ac0f2c002b03c9000ac0f1c002b0d41000ac0da4002b02d5000ac3234002b03b9000ac0ef4002b02e7000ac0e0c002b0353000ac03f4002b03bf000ac0eec002b0c8f000ac0ed4002b0583000ac0ec4002b06df000ac07dc002b009b000ac0f7c002b0987000ac06dc002b06c9000ac03bc002b0237000ac28bc002b01ab000ac005402af03c500abc318402af0cc900abc055c035f004b00d7c1b2c035f061b00d7c2b1c035f029f00d7c0a64035f028f00d7c101c035f01af00e8c1c7c03a301ef00e8c253403a3046d00e8c0d8408010157800a8055e078a015786648055e0b4a0157803c8055e18c2015786cb8055e01de0157811b8055e07920157816a8055e003a0157804f8055e01fa015781df8055e0776015786478055e076a015781d88055e191a015781dc8055e077a015781738055e1a82015780108055e0b06015780fb8055e079a015781a98055e07060157804d8055e07be015784c38055e036e015783648055e068e015781318055e05fa015781528055e054e015781e38055e061e015783058055e1046015783fc8055e08a6015781e58055e06d6015785c38055e158e015780248055e0126015785c78055e07da0157814e8055e0686015783e18055e067a015780488055e0e42015781638055e080e0157814b81962002b0d97000ac03bc002b0237000ac3234002b03b9000ac0ef4002b02e7000ac0074002b0079000ac0b54002b009f000ac03f4002b0d41000ac0084002b03bf000ac0eec002b0c8f000ac160c002b01f7000ac0f34002b0353000ac0e0c002b009b000ac0f7c002b0987000ac0ed4002b03b1000ac098c002b02fd000ac0f2c002b0031000ac0a94002b06e5000ac0a9c002b060b000ac0f24002b02cd000ac0744002b0157000ac197c002b0777000ac1654002b0299000ac005404df04070137c0a5c04df01b50137c2c1404df0a590137c086c04df02d30137c060411c9021b81e58086e191a021b81dc8086e077a021b85c38086e0866021b84ad8086e0c76057280abc066c02af03cd00abc0d4c02af06e500abc0f2c02af03c700abc323402af03b900abc055c04370183010dc2cb404370a4d010dc04e41425) (ReplayFast.packedGroup 3 0x1b581a3806d6034201b58197806d6090e01b58161806d6036a01b78081806de01a208b880dac0f2c036b03c700dac3234036b03b900dac0ef4036b0c6500dac23b4036b05d700dac28cc158d01af8194806be06d601af8132806be046e01af80da806be043a01af825a806be096601af81b3810120357001300d5c33fc0357065900d5c03fc18c9016f8197805be0342016f819e805be036a016f810e812f2013703cd004dc0f2c013703a7004dc08d4013706d9004dc08240135015783728055e0796015782df8055e19c6015783de8055e172a015786a78055e12360157807c8055e02da015780be8055e0cb20157803882db201fb00ef007ec005401fb086f007ec0b7c01fb001d007ec0f2c01fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfd8010803f61b2e00fd8305803f6079200fd86a0803f6059a00fd816a803f6191a00fd81dc803f6077a00fd807e8055e05fa0157806b8055e02ae01b581df806d6077601b58647806d6076a01b582c1806d6076201b583a8806d6051e01b5804d806d607be01b580d7806d607b201b580d5806d6009601b58085806d6073601b5814f806d60f9a) (ReplayFast.packedGroup 1 0xfd8077803f6002a00fd8437803f60da600fd816f803f6003a00fd81e5803f6006200fd8372803f6054e00fd81e3803f6061e))))
def a7 : List (Nat × Nat) := [(10,0x7101fc0f106001e404001d), (60,0x3880ff078838418007901700a003e01d), (77,0xe203c41ca0cf05f02c015e091), (79,0x1fe0f1072838415e091), (119,0x7101e20e106001e404001d), (126,0x7101e20c003c80b404001d), (183,0xe50668264122085), (213,0x2380fc070030009a03b016808003e01d), (215,0x1e20e50670334122085), (269,0xba01c408e030012206102d015805a02000f807402e00a)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f00b6c1d3c02db0ce500b6c169402db03e100b6c03ac02db080b00b6c2d6402db0c6300b6c0c8402db070b05cd4023e191a008f81dc8023e077a008f81738023e003a008f80598023e010e008f86a08023e1b2e008f80108023e077e008f81dd8023e191e008f82c18023e0dbe008f80fb8023e0136008f81ef8023e130e008f81e38023e0536008f800a8023e198e008f800d8023e195e008f80778023e055e008f83728023e061e008f81e58023e04c6008f81c18023e020a008f81ec8023e011e016d81e2805b618c2016d8664805b601d6016d8068805b602da01b7843c806de158e01b78338806de000201b782f4806de166601b7801a806de00ce01b78061814b202db03c700b6c006c02db03cd00b6c1e0402db02f300b6c042402db05ad00b6c0e4402db02e100b6c0b1c09a9008f80438023e191a008f81dc8023e0166008f80778023e055e008f800a8023e077e008f81dd8023e195e008f80108023e191e008f82c18023e020a008f81ec8023e1a82008f81318023e1b2e008f836f8023e03ee008f804d8023e07be008f81da8023e0762008f814d8023e198e008f800e8023e0c16008f81de8023e0122008e8082c3504020b02630082c365c020b06df0082c07dc020b009b0082c1fa4020b060b0082c0f24020b02370082c2cec020b01af0082c2744020b01b90082c2974020b07210082c085c020b044f02494024603360b588047c0f1c011f01430047c0b9c011f09870047c006c011f06e50047c0c3c011f08230047c0f2c011f02cd0047c23b4011f008f0048c2b1c012300930048c072c0123008d0048c00d401230053021a4023e05fa008f81e38023e0036008f83728023e0796008f83c08023e0022008f8047802460f160091830081c22010f00ef0043c02cc010f00150043c0074010f06e50043c0084010f0d970043c182c010f03cd0043c0f2c010f03c90043c0f1c010f029b0043c3504010f02cd0043c0b54010f04450043c178c010f05bf0043c33bc010f05a50043c1d3c010f03c50043c098c010f03830043c2d34010f01430043c0414010f0d6f0043c331c010f0cc50043c32f4010f03bb0043c1b7c010f01f70043c026c010f00870048c1634012308d90048c2b1c012308e50048c0a3c012301910048c0654012307210048c296401230a150048c09cc012302710048c163c012300fd0048c024402db058b00b6c085c13a1009186a080246070600918131802461b2e0091830580246079a009181b58024618e2009180d480246183a0091810b802460122016d8244805b6048e07e6807ec0344141d00ef8059803be002a00ef800e803be0dca00ef8153803be004200ef81e4803be1b2e00ef86a0803be05aa00ef8648803be165e00ef86a3803be191e00ef8362803be077600ef83f4803be077e00ef8222803be0b7e00ef8677803be0b4a00ef83a7803be078a00ef85a6835fa016700150059c0074016702a70059c0f1c0167030f0059c0084016703cb0059c365c0167029b0059c350401670c910059c03bc0167086f0059c0a240167009f0059c32a4016705830059c32f401670c050059c2f8401670c8f0059c0c84016701e90059c28c401670d7b0059c0eec01670d670059c2f8c01670c330059c0efc01670c690059c03b4016700b3007ec0bf401fb0003007ec34cc01fb01b5007ec1bec01fb02f5007ec23d401fb004903f9402ce004200b38634802ce0b0600b38647802ce077600b381df802ce1b2e00b381e6802ce109600b382c5802ce146200b385f1802ce03d200b38654802ce047600b381e4802ce1a8200b381b5802ce177e00b385ef802ce04b600b3819c802ce146a00b381a2802ce0a4a00b38059803f60e3e00fd814c803f6035a096c8077c005401df00210077c365c01df0c910077c03bc01fb07fd007ec346c0d8900ef800a803be01de00fd86cb803f6047600fd800e803f60dca00fd81e3803f6061e00fd8010803f6104600fd83fc803f6079a00fd814d803f61a8200fd8166803f6191a00fd81dc803f6077a00fd817e803f601fa016d81df805b60776016d8647805b6195e016d8663805b6076a016d82c1805b603d2016d84bb805b60036016d81d8805b60dbe016d80fb805b60136016d8530805b612e6016d83a7805b607be016d81ec805b60526016d8664805b602da01b78631806de064201b780da806de10f201b780db80746117601d184a98074607d6069880dbc0a4c036f067100dbc1abc036f00ed00dbc0a74036f03d300dbc147c0e7101b58411806d60ff201b581e3806d60f0201b5817980faa02db07b300b6c169402db03c700b6c006c02db06e500b6c0c3c02db03cb00b6c103402db014300b6c16a402db010700b6c055c02db0ac700b6c21e402db018300b6c19c402db050d02cc4055e078e0157800d8055e05fa015783728055e0796015780088055e0f02015783c58055e011e01578300816c201fb0015007ec03bc01fb0d97007ec08ec01fb001d007ec1b9401fb0021007ec0f3401fb03cb007ec0f1c01fb0d41007ec0b3401fb0369007ec111401fb05a5007ec1d3c01fb03c5007ec271c01fb0263007ec0e0c01fb0353007ec206c01fb0875007ec290c01fb0143007ec0b6c01fb0213007ec083c01fb0c1d007ec2f8401fb03a7007ec07dc01fb08ef007ec307c01fb0c1b007ec236401fb0107007ec0e3c01fb0a51007ec17dc01fb005506b6403be004200ef81e4803be1b2e00ef86a0803be192200ef8597803be1a8e00ef8647803be0d8a00ef81dd803be12ee00ef81df803be0e9e00ef82d281112002b001d000ac1b94002b0021000ac365c002b060b000ac0f2c002b029b000ac0b54002b0c8d000ac0ee4002b03bd000ac3244002b00150077c0b7c01df086f0077c03bc01fb00fd00abc1ff402af09f100abc330c02af03bb00abc0efc02af05e500abc16fc02af0ce300abc1ef402af0b9500abc246c02af00f900abc360402af089900abc05b402af065900abc14ac02af059700abc186c02af02ef00abc0bdc12b5) (ReplayFast.packedGroup 3 0x8f81df8023e0f7a008f80598023e0b7e008f81e38023e003a008f800a8023e1b2e008f86488023e1a82008f81e48023e1a8e008f84818023e0036008f83628023e13e2008f85df8023e046a008f81358023e13ce008f85ef8023e04b6008f81a28023e0dd6008f82468023e0526008f81328023e0d6a008f82c58023e02d607668043c0084010f0d970043c0a6c010f00870047c0efc011f03bb0047c330c011f00210047c021c011f03bf0047c0eec011f0c8f0047c160c011f06df0047c0f1c011f001d0047c365c011f029b0047c0054011f0cc70047c006c011f0caf0047c03bc011f00b30047c1b94011f030f0047c182c011f03cb0047c3234011f03b90047c0ef4011f040d0047c0bf4011f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f90047c0f2c011f03c90047c0f1c011f0d410047c0b54011f0c910047c2cbc011f0d470047c323c011f09030047c0eec011f001b0047c0efc011f05bf0047c338c011f07bd0047c2244011f03210047c3604011f070b0047c35c4011f008f0077c163401df010305634023e05aa008f80438023e05be008f80108023e165e008f86478023e0776) (ReplayFast.packedGroup 1 0x47c021c011f086f0047c0b7c011f00b30047c0054011f001d0047c1b94011f00210047c365c011f060b0047c208c011f))))
def a8 : List (Nat × Nat) := [(10,0x3880f106001e404001d), (67,0x3880fe07883000f2020), (71,0x3880f106001e4050020), (72,0xcbc1c406002740fe079030808003e010), (89,0x3880f107083000f2020), (126,0xd6216007c02000fe06102f013c09a020), (130,0x3880fe07e83c41c00cd06002bc15009d), (171,0xed46af0e201fc0c804f02680e005a029010007c032005), (218,0x1c403a00e0052024010007c032005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c7000dc0c3c00370001000dc0aa4003703cb000dc365c00370d41000dc264c00370c0b000dc31ac00370c03000dc050c003701fb000dc1a8c00370a23000dc0c8400370199000dc058c00370c67000dc303c003706e1000dc05f40ab5001581e6800560796001581e4800561b2e001586a08005604c6001581c18005606a60015840d80056051a0015810780056042a0015826a80056049600158416800561b32001586358005603f6001583fd8368200030d970000c182c000303cb0000c0f1c0003029b0000c350400030c8d0000c0ee4000303bd0000c1034000305b30000c2084000302e70000c008400030001000ac2844002b0cb9000ac1694002b0cc9000ac1b7c002b085f000ac1fec002b01f7000ac026c002b0445000ac3164002b0bf7000ac30ac002b03bf000ac0bf4002b03bb000ac323c002b03b5000ac0ec4002b0015000dc317c0037001b000ec21bc003b0751000ec09b4003b03d1000ec0a3c003b033d000ec06bc003b0c17000ec32c4003b00d1000ec03d4003b001d0018c229c00630ac70018c012c0063010d0018c06ac006303950018c0e4400630c230018c331c006302e10018c03a4006301b10018c0ccc0063044d0018c30ec006301a3025e400760dbe001d8305800760ff2001d814d80076180e001d85c88007610a6001d80df800760026001d8510800760876001d803980076056204f4800dc365c0037060b000dc000400370015000dc317c00370a11000dc169400370445000dc0efc003703bb000dc323c003703b5000dc0ec4003703c7000dc00840037029b000dc32e4003707fb000dc2fdc0037030b000dc3504003706df000dc07dc0037009b000dc30ac0037085f000dc316400370cc9000dc3234003703b9000dc0ef4003707b3000dc31f4003703cb000dc0b340037040d000dc330400370bff000dc098c00370383000dc029c003705a9000dc04040037001b000ec007400630c230018c331c006305d10018c041400630c170018c0344006301570018c2b1c006308790018c024c006300cd0018c1804006300cb0018c03040b61001d8080800760f66001d8206800760b52001d81e580076078e001d8053800760b4a001d8411800760062001d800e800d6158e00358025800d6012600358050800d6030600358219800d61166003582d8800d61436003580a5800d60b6e00358286815ca003b03cb000ec0f1c003b00a7000ec0f34003b03c9000ec003c003b02f7000ec2e1c003b0397000ec0604003b008b000ec0e3c003b04eb000ec0b6c003b02e1026b4001e0796000780188001e054a000781e38001e0542000782168001e0a220007800380076001e001d802482ad200370d97000dc182c00370001000dc005400370c5f000dc350400370021000dc0a6c00370cb9000dc1b7c003701f7000dc026c00370c2b000dc2ffc00370101000dc330400370a11000dc169400370445000dc0efc003703bb000dc323c003703b5000dc0ec4003703c7000dc1fec00370bf7000dc0c2c0037085f000dc3164003702fd000dc332400370c8d000dc0ee4003703bd000dc301c00370b91000dc214c003701cf000dc204c003702e1000dc2aac0037050f000dc034400370c3b000dc03cc07b100158000800561422001582d280056088a001581df8005607760015864780056076a001581d8800561b2e00158305800561a82001580108005605360015865c800560dbe001580fb80056013600158615800560ff6001585fb8005610be0015862c800561992001583fc80056079a001581e58005606d20015811d8005613d20015804f800560d8e001583e3800561982001585ff8005604c6001581c180056051a0015843a800561486001580838005611de0015826a80056182e0015861180056187600158163800560026001580188005613be0015843c81a22000300210000c365c0003060b0000c208c000307f90000c0f2c000303c90000c0f1c0003029b0000c3504000302cd0000c0b5400030c910000c0074000306e50000c0054000300b30000c021c000302df0000c21bc0003008f0000c0004003707fd000dc330c00370903000dc0eec0037001b001ac0efc006b05bf001ac338c006b07bd001ac2244006b02bb001ac03ac006b0321001ac3604006b0053001ac0224006b070b001ac1e5c006b0d71001ac0bd4006b0435001ac00d414d10001804780006010e00018437800060da60001805980006002a0001800e800060dca00018010800060796000181e3800061b2e0001814d800061a82000186468000607720001806b8000601de000181df8000607760001864780006198e000182c1800060036000183a88000601360001814780006035e000181ef8000607b2000180b58000601d600018081800060df2000186568000610f200018563800060ce2000180008030e0bd200c385998030e006a00c380338030e0186052c80b5c323402d703b900b5c03bc02d70d4100b5c365c02d7008700b5c1b4c02d7002100b5c21bc02d700b300b5c023c02d700d700b5c0efc02d703bb00b5c323c02d7058300b5c026c02d703df00b5c005402d70caf00b5c1d4402d7033300b5c06c402d701af00b5c0a3c02d7026d00b5c0ed402d703b100b5c0a6c02d70cc700b5c0bf402d702b300b5c007402d703c700b5c0c3c02d7082300b5c1fe402d703bd00b5c319402d708ed00b5c0c8402d70cb100b5c21e402d7016b00b6c260402db069900b6c0bd407d5016b819e805ae051e016b8194805ae078e016b800d805ae0dca016b81dc805ae077a016b8273805ae173a016b8024805ae05c2016b8226805ae097a016b8149805ae0e72016b837d80f4a01df00210077c021c01df086f0077c02cc01df008f0077c035c01df06d30077c0b7c01df00150077c007401df0d970077c182c01df029b0077c350401df02cd0077c0b5401df06b70077c16fc01df0ce30077c1ef401df0d810077c363401df0cc70077c32f401df03bb0077c1d4401df009b0077c06bc01df058d0077c356c0b15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b8695800ee0062003b85c8800ee1a8e003b81e5800ee02c6003b81e3800ee0286003b83fc800ee0e9a003b8032800ee1a32003b8313800ee00760408801ac0ec4006b0587001ac368c0d8d00318053800c6088a003182d2800c607860031869582f220043001d0010c0004004303cb0010c0f1c00430d970010c0a6c00430d410010c0b3400430c8d0010c0ee4004303bd0010c3244004303b70010c0adc004301fb0010c2efc00430c6b0010c0f8c00430c830010c313c00430c4d0010c1d34004300650010c346400430b250010c20d4004301430010c06640043096f0010c34bc00430b7f02cc400760002001d8154800761b2e001d86a0800761862001d85fd8007603f60da2800dc00540037) (ReplayFast.packedGroup 2 0x6e002a001b80008006e0552001b86cb8006e0c16001b83fc8006e0796001b81e48006e078e001b814d8006e1a82001b81668006e1922001b800d80086003a00218010800ee006a003b81da800ee191e003b81dd800ee077e003b8222800ee0b4a003b81e2800ee0786))))
def a9 : List (Nat × Nat) := [(0,0xe203c4180020), (3,0x1740aa81c402f00f805a029010007c03a019), (10,0x7101fa0f1070830005001e), (13,0x3880fe078838418007901680a003c01d), (14,0x7101e20ce060013805001e), (24,0x35883f81f80f803f81e409e03c01d80dc03a019), (26,0x5f80e203c41ca0b0050024405001e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33852e800ce11de0033823c800ce168a00338609800ce188200338167800ce06e200338613800ce05a600338009800ce068e0033843b800ce0482003380e9800ce06860033868f800ce05920033838d800ce053a00338197800ce075a003381c7800ce05260033805a814fa004f0c330013c2e9c17b900218042800860d2a0daa800dc0f3400370d41000dc0e0c00370263000dc0a34003704d5000dc20b40037024b000dc0b1c003703cb000dc0d4c0037081b000dc083c003702db000dc290c00370369000dc21d4003706e5000dc0a9c00370d97000dc08ec00370001000dc0aa4003707f9000dc114c003703c9000dc0f1c00370c91000dc0edc0037001b0010c297c004303470010c34c4004308770010c0904004301d30010c2ff400430bf90010c041c004308670010c1724004304570010c004c004300390010c08140043029d0010c0cbc004305170010c13f40043073b0010c0604004302d301c74006e1b3e001b81f182492002b0001000ac365c002b060b000ac0f2c002b03c7000ac00540037001b0010c0084004f004b0013c0eec004f03bf0013c1114004f05a50013c0f14004f03c30013c34ac004f00a70013c00cc004f00490013c25bc004f0b970013c009c17a1004b86cb8012e0476004b80008012e0552004b81e68012e0796004b86a08012e06d2004b86478012e12b2004b81da8012e04ce004b80fc8012e1082004b81a78012e128e004b828d8012e0762004b80d98012e0fa6004b81068012e0422004b83638012e0e5a04d28024c0f2c009303c70024c029c009301430024c0c3c009300010024c365c0093060b0024c208c009307f90024c0a6c00930d410024c0b3400930c910024c1114009300310024c2364009305a50024c2e44009303c30024c34ac0093003b0024c1ff4009307a50024c017416d50033800d800ce009200338000800ce1b2e00338646800ce0772003380198012e077e004b81ef8012e0776004b84c98012e12b2004b84ba82f0a00930d970024c217c009309e905f5400ce003600338010800ce1b2e00338305800ce088a003382d2800ce1a56003381e1800ce002a00338000800ce006600498363801261786004985d682f9200670d970019c3504006702cd0019c3234006709930019c31540067058d0019c30cc006701f90019c2904006706950019c350c07a5002181e6800860796002181e4800861b2e002186a08008606d200218131800860706002181a98008610360021814680086041e0021810a8008614fa0021826a8008617d600218125800861b32082c800dc005400370d97000dc182c0037029b000dc3244003702fd000dc006c00430b970010c214c004303b10010c0ed400430c8f0010c0eec004303bf0010c1114004305a50010c0f14004300330010c0084009303c30024c34ac00930b770024c2f3c009309e901f3400ce1b2e0033814d800ce10a6003381d8800ce076a00338647800ce0776003381df800ce088a003382d2800ce078a003381e6800ce1a8200338166800ce06d6003381b4800ce192200338131800ce0066004985218012607ce00498637801260d2a004986cd8367200370015000dc0f1c0037030f000dc208c003707f9000dc0f2c00370d97000dc006c009300210024c012400970c0b0025c318c009708690025c27a4009703210025c312400970c0d0025c0bc40097074d0025c014417950049800d8012600420049800a8012605fa0049815980126055e00498000801261b2e00498305801261046004983fc801260796004981e3801260536004986a080126059a00498646801260772004981de80126081a004980a180126014e0049801d801260b4a004983d980126088a004982d480126077e004981dd80126191e004981da801260762004985c8801260d8e004981788012613d2004982c1801260b8e0049867d801260b9e00498042801260f26004981c980126022a004980c4801260c3e05b0801dc029c00770143001dc0c3c007703c3001dc34ac00770321001dc058c00770627001dc0eac0077003f01f7400860042003b800a800ee1b2e003b8646800ee0772003b8618800ee07be003b8616800ee185e003b84f4800ee088a003b82f3800ee0332003b83cd830ca004300150010c0004004302a90010c365c004309930010c1cc4004306c70010c302c00430c030010c2f94004303b10010c0664004303b50010c2ddc00430c8f0010c0efc0775001b800a8006e05fa001b86cb8006e0476001b81e68006e0796001b81e48006e078e001b86a08006e059a001b81b48006e04c6001b81c18006e06a6001b840d8006e051a001b843a8006e05b6001b81078006e042a001b826a8006e0496001b84168006e1b32001b83638006e0f8e001b86058006e181e001b81d88006e0286001b80098006e076a001b86478006e0776001b81df8006e003600218618800860f160021846c800860bee0021802a80086022a002185148008617ca002180fb8008611de00218633800860bea002186b68008618da002181c78008605920876800dc0ec4003703b5000dc323c003703bb000dc0efc003702b3000dc0abc003703cb000dc0f1c00370d97000dc3504003702cd000dc3244003709dd000dc2ef4003705cd000dc258c00370065000dc021400370695000dc020c0725001586cb8005604760015800080056055200158305800560ff2001581e580056078e0015814d800561a820015864880056076e0015800a8006e0042001b800d800ee13de003b85dd800ee111e003b85e0800ee076a003b85c8800ee0d8e003b8647800ee1b46003b81dd800ee189e003b801880efa004300010010c0aa4004303cb0010c0f24004303c70010c365c0043029b0010c35040043036b0010c3244004303b70010c2e5c004308530010c351c004303e30010c1d340043025b0010c0ce4004301fb0010c28d4004303450010c1a8c00430da30010c149400430c670010c302c00430c030010c31bc004307d70010c03b4004301990010c25bc1861) (ReplayFast.packedGroup 3 0x2781a98009e10360027816d8009e1486002781b48009e10ea002781468009e054e002786cb8009e0476002780008009e0552002781668009e0066002780108009e004e004985f0801260e620c1e8019c3234006703b90019c0efc006703df0019c0eec00670ba70019c323c006709250019c0ed40761002780008009e009a0027800d8009e05fa002781e68009e1a82002781c18009e04c6002781468009e09aa002784168009e0796002781a98009e1036002781078009e04260027816d8009e1486002781b48009e10ea0027816e8009e0dca002786cb8009e0476002781548009e0c16002782298009e0792002781668009e05aa002782228009e004200278013800ce03ee00338398800ce073a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38f000fc0634003f018b000fc0614003f0181000fc1794003f05e3000fc0bf4003f030f000fc1fe4003f03cb000fc00e4003f004d000fc0e8c003f08b3000fc019c003f05f7000fc0154003f0115000fc233c003f0d6d000fc1804003f04f7000fc01c4003f001f0024c1574009302f704864009e0036002786a08009e0706002781318009e079a) (ReplayFast.packedGroup 0 0xfc0f1c003f0143000fc1b94003f0107000fc2364003f))))
def a10 : List (Nat × Nat) := [(10,0x7101fc0f107083000f201e), (13,0x3880fd078838418007f03b00b405001f), (15,0xd621c403f81e80f206402e013c05a029010807c03a010), (16,0x35887101980c004e01fc0f406401780b405201f), (19,0x3880fd078838418007f03b013805a01f), (25,0x1ac02000fd070834018009e04e024409c021), (29,0xed60fe07e03e00fe07902780f0076037019009004201d), (37,0x19783880f1070830005801e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24506bc40126078a004982d280126088a004981df80126077600498647801260b06004980428012605fa00498159801261046004981e580126191a004981dc80126077a0049860c8012619620049852b801260eaa0049803b8012602ca08108010c365c0043023b0010c0004004303cd0010c35040043028d0010c290c0065001f81548007e14be001f84b082492003702b3000dc0054003706e5000dc365c0037023b000dc0f1c0037030f000dc0004003702a9000dc208c003703cd000dc0f2c0037029b000dc3504003702cd000dc3234003703b9000dc0ef40037040d000dc050c0037001b000fc007c004301070010c0084009303bf0024c0eec00930c8f0024c009c009302fd0024c012400e30caf0038c331c00e300230038c01c4010f05830043c07dc010f09730043c2984010f02930043c0f64010f042f0043c32b4010f03c30043c1ecc010f05a90043c01cc010f05f30043c0234010f01670043c0254010f05b10043c045409ed0073817e801ce0796007381e3801ce00a60073802a801ce1666007383c5816c200e302af0038c041c00e303cb0038c0f1c00e302b50038c1e3400e30bab0038c00ac19f50049817e80126076a004981d880126077e00498083801260a26004981e38012602860049837280126054e00498154801260c1600498411801260ff2004981e5801260792004981dc80126077a0049820680126054a0049801c80126007600498492801260f66004981a3801260b5200498024801c60b06007180fb801c6103a0071854c801c607b2007181e9801c6002600718067801c6023e007183c5801c60b620071802a801c61a4e00718023817b2009303c90024c0d1c009306e50024c0f2c009303c70024c0214009300190024c01441745002786478009e076a002781d88009e0a26002783728009e054e002784118009e0792002781e38009e1b2e0027814d8009e1a82002781668009e197e002785978009e0b0e0027868c8009e03f60027852f8009e068a002784008009e0f9a002781568009e0e8e0027804c80232004300150010c007c004301070010c006c004303c70010c050c004306e50010c0a9c0043030f0010c000400430d970010c182c004303cb0010c0f2400430d410010c0b3400430c910010c1114004305e70010c2364004300270010c1694004303c30010c34ac004303210010c058c004308d70010c29b4004307a50010c00840093067d0024c062c009300bb0024c2cbc00930d470024c118400930c8f0024c1c340093058f0024c0a7c009307cb03e64007e002a001f800d8007e078e001f80a18007e0566001f83728007e1b2e001f811d8007e061e001f80008007e0552001f83058007e1046001f81e58007e0536001f86a08007e059a001f86468007e0772001f800f80126055e0049801380126077e004981ef8012607760049839880126191e004982c1801260b8e004982e780126009200718663801c6004600718046801c6012a0071804b801c6013200718324801c60a3200718678801c605260071814b801c6053204828024c007c00930d970024c0004009302a90024c3234009303b90024c3504009302cd0024c182c009300150024c006c009300270024c0f7c009307310024c0efc009303bb0024c323c009305830024c0214009302af0024c0f1c009305cf0024c0f2c009303bd0024c00e4009300490038c066400e301630038c198c00e30baf059c40126002a00498153801261a8200498166801261b2e004983058012600020049800d80126003e0049801380126077e004981dd80126191e004981da8012607620049815280126124a0049801c80126055200498646801260772004981ef801260e62004982c180126010a0049815780126078e004982e7801260566004981e5801260b8e004981de80126081a004981e1801261196004985d2801260f6600498514801261a4a0049808a8111a004f03c70013c1114004f05e70013c1adc004f05a50013c0f0c004f0d2b0013c35a4004f00270024c0154009306130024c06540093015d05c24009e0b4a002781e18009e0796002782308009e16fa002780be82572003f0015000fc0a9c003f0001000fc0aa4003f03c9000fc0f1c003f0d97000fc3234003f03b9000fc007c004f03bf0013c0f7c004f03bb0013c323c004f03b50013c0ec4004f05870013c297c004f096104924007e002a001f800d8007e0002001f81548007e1b2e001f83058007e079a001f81e48007e1a82001f81668007e1922001f82228007e0b4a001f81e18007e1a56001f800f8009e0042002785df8009e165e002786a38009e191e00278013801260d8a004981dd8012614c20ab68013c365c004f0be10013c2f7c004f09610619400860796002180b180086078e002180a1800860dca00218187800860ff200218032800860d2a002185e380086008a0408800fc006c003f0445000fc1694003f03c3000fc0a9c003f0001000fc0aa4003f03c9000fc0f1c003f0d97000fc3504003f0c91000fc0a94003f0bb1000fc2cbc003f0d47000fc323c003f0925000fc0eec003f0a5f000fc1634003f073105ef4006e078e001b80a18006e0566001b83728006e054e001b86cb8006e0476001b80008006e0552001b83fc8006e079a001b81e48006e1a82001b81b48006e191a001b81dc8006e04c6001b81c18006e06a6001b840d8006e051a001b843a8006e0ad2001b85218006e05b6001b826a8006e058e001b84168006e0036001f81578007e004e001f80838007e003e002181df8008607b2002181dd80086191e0021865780086076a0021867680086007200218009800860762002180fb80086124a0021823c8008603a60021849b8008605a60021814e80086071e002180c0813f2003f0107000fc0f1c003f0143000fc1b94003f0001000fc0f2c003f0d97000fc0a6c003f0d41000fc0b34003f08d9000fc0084003f038f000fc007c00930c1d0024c2f8400930a510024c07dc009308ef0024c17dc00930c1b0024c01541ad9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc8f0010c0ed400430c8d0010c0ee4004303bd0010c1ecc004302b30010c0054004306e50010c365c0043023b0010c0f1c0043030f0010c0f2c004303c90010c0a6c00430d410010c0b340043036b0010c0da40043040d0010c32fc00430b2f0010c161c004300270010c0ad4004300190010c34640043025b0010c07ec00430da10010c0224004301450010c130c004304e50010c11dc00430c630010c16c4004305b90010c05d4004302e102af4007e0036001f81e28007e0b4a001f82228007e077e001f81dd8007e191e001f81da8007e0762001f800a8007e0dca001f81538007e078e001f81878007e0002001f81548007e1b2e001f83058007e1046001f83fc8007e0796001f81e48007e0536001f86a08007e059a001f86468007e0772001f81de8007e185e001f83988007e0b06001f800f800860b0e002182e78008605fa002180428008600420049863180126064200498024801de198e00778011801de00ee008780468021e028a008782d88021e122e0087833b8021e02a2064c803bc021400ef02fd003bc025400ef0097003bc1ab41021004981e2801260b4a0049822280126077e004981dd80126191e004981da801261b2e004981e3801260792004980008012607620049800f801260b0e00498154801260e620049811d801260c16004986a080126059a0049815280126124a00498024801de02de00778392801de0e5600778038801de13120077841b801de04ea09be8038c0cc400e3) (ReplayFast.packedGroup 1 0x43001f0010c144c0043001b0010c0f14004305a50010c1114004303bf0010c0eec0043))))
def a11 : List (Nat × Nat) := [(13,0xe203f81e20e106001fc0f202d), (15,0xe203f81e20e106001e409c02d), (16,0xe203f81e20e106001e405a028), (19,0x32f07101fc0f1070830015807602780e005001f), (56,0xe5070835419a099), (57,0x1da8d5e5540e201fc0c804f02680b4052027)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58b002ec085c00bb0591036d40126055e0049837280126054e004986cb80126047600498000801260552004983fc8012608a6004981e6801260796004981e4801261a82004981b4801261922004981db8012604c6004981c18012606a60049840d80126051a00498521801261272004980248017605b6005d81078017609aa005d81f2801760072005d81c780176058e005d841680176124a005d80c08017610ee005d81208017603a6005d81a38017606be005d82e48017608ae005d810280176053a005d828b801761506005d814b813f2009b00210026c006c009b00150026c0a9c009b00010026c365c009b060b0026c0f24009b0d410026c3244009b03b70026c27c4009b09ed0026c27bc009b0bbb0026c223c009b03b50026c323c009b03bb0026c0efc009b04450026c1694009b004d002ec24c400bb0925002ec1b2400bb0be9002ec25dc00bb0345002ec200400bb0d91002ec0f0c00bb02ad05e6401360036004d84f780136076a004d8647801360776004d8010801360002004d815480136079a004d81e5801360792004d81e3801361b2e004d86a0801361922004d81db8013614be004d82bf801360676004d832880136155a004d82c580136085e0c4c8010c006c004300150010c0a9c0043004d0010c111400430021002ec0f140b49004d8000801361b2e004d8646801360772004d81df8013607be004d81dd8013612b2004d84ba824c2004300150010c0a9c0043001b0010c007c004300010010c365c0043060b0010c0a6c00430d410010c0b3400430c910010c1114004305a50010c0084009b00490026c0f0c009b0d2b0026c0114009b093f0026c1ff4009b03bb0026c013400bb06c5002ec279c0b19004d86cb8013617c6004d851882f82008b03cb0022c058c008b03c70022c050c008b06e50022c0c3c008b08230022c0144008b06950022c102c008b07a50022c011c008b00450026c0454009b0d2502fb401260002004981e6801261b2e004986a08012614860049849c830d2004304450010c1694004300150010c0a9c0043001b0010c007c004306e50010c0004004302a90010c365c0043060b0010c0a6c00430d410010c0b340043004d0010c0084009303c30024c34ac00930bb30024c0aac00930049002ec24fc00bb005d0030c0eec00c3073102c6401760002005d81e6801760792005d86cb80176176a0bdc8024c0f1c009301430024c0c3c009303cb0024c1a5400930b6b0024c01740f490021800f8008600020021815480086079a002186cb800861a820021849c8008618aa002186b582fb2003f0001000fc0f24003f03c7000fc365c003f0c91000fc0edc003f09ef000fc2eec003f088f000fc2f14003f03b5000fc0a94003f0c8f000fc2494003f03bb000fc297c003f058d000fc205c0afd001b800a8006e0dca001b86cb8006e0476001b81e38006e061e001b80008006e0552001b84118006e0ff2001b81e68006e0796001b814d8006e1a82001b81668006e191a001b81dc8006e077a001b81598006e0036001f81e28007e18fe001f82d28007e0f66001f86648007e088a001f81df8007e0776001f86478007e076a001f81d88007e003e002180108012605fa004980248018618c600618030801de181a007780fb801de00ee008f86578023e198e008f84b98023e0ba2008f85308023e0526008f860c8023e1962008f80478024e028e009380a28024e0b62009380b28024e0182009382ea8024e1176009382b98024e006e009384fc8024e01e205448047c0c84011f02fd0047c1694011f030f0047c023c012705b10049c0154012701150049c023401270095027b4023e06a2008f817e8023e02ca008f80348023e0182008f82ea8023e1176008f80458023e1a42008f814b8023e1666008f84228023e00a6008f82b68023e011a008f801b8023e01e205428045c028c011701730045c0fd4011703a30045c13fc0117029d0045c0a8c011702c70268401de1b2e0077800d801de1a8200778166801de002a00778646801de0772007781de801de078a007783d9801de003e00778010801de078e00778187801de009200778631801de00c200778606801de03ee00778190801de05fa007782d2801de088a007781df801de077600778647801de076a007781d8801de078200778664801de056600778153801de000200778154801de079200778152801de009a00778492801de1752007781a3801de103a0077845d801de183200778658801de15320077807f801de00260077861f801de023e00778067801de00ee008b80438022e0b62008b805b8022e028a008b86cb8022e03ee008b836f8022e0476008b80008022e0552008b80458023e0e42008f839d8023e090a008f81698023e0526008f82a9813da011703c90045c0d1c011706e50045c3234011703b90045c0ef40117028f0045c0cbc011701a10045c21e40117049b0045c11cc01170d230045c0a7c011702c30045c14bc0b85008783fc8021e0796008780b28021e01820087827f8021e02f204ec803bc004c00ef02fd003bc1b9400ef07f9003bc0f2c00ef03c7003bc015400ef0aff003bc16c400ef02d3003bc059400ef0069003bc25ac09e90061817e801860a260061837280186078e0061818780186191a006181dc80186077a006182068018600320061868c80186010a0061866a801860b7205f08024c0bf4009302af0024c0f14009305a50024c1114009303bf0024c0eec00930c8f0024c0ed4009303b10024c0acc009302a70024c365c0093023b0024c0004009302a90024c1fe4009304530024c0f34009303cb0024c0f2400930d410024c0da4009302630024c0e0c009303530024c206c0093028d0024c21d400930a430024c083c009304d50024c306400930c250024c2494009302c70024c092c0093082d0024c004c00930ced0024c0d1c009308e30024c219c009302410024c074c0093039d0024c08140093071b0024c115c009302cf0024c0ab4009302930024c0a74009304f70024c01840ab9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b81548006e1aca001b81448006e0476001b81878006e06d6001b86468006e0772001b800e8006e1866001b81ef8006e168a001b85fd8006e00ca001b812d8006e0672001b80fd8006e14be001b851a8006e068a001b83518006e1002001b83758006e0a4a001b823b8006e017a001b84928006e0d92001b83e68006e184e001b81568006e0526001b838f8006e05a6001b80768006e052a001b80d68006e13aa001b82408006e0a06001b814c8006e00f604e4800ac0004002b02a9000ac0f34002b03c9000ac365c002b0d41000ac0054003702a7000dc006c004300210022c316c008b02670022c1d0c008b01f90022c251c008b09310022c313c008b094104a24008600360021800a80086054e00218000800860552002181e6800860792002186cb800861a8200218026800860042004581df801160776004584ac8011604ce004580fc80116128e0045849880116128209448010c0134004300210022c0054008b01070022c0f1c008b01430022c144c008b001b0022c1b94008b0d970022c08ec008b030f0022c0004008b060b0022c1fe4008b03cb0022c0a6c008b0d410022c0b34008b03690022c1114008b08d90022c1694008b00490022c0f0c008b0d2b0022c0c84008b01630022c10bc008b06270022c235c008b0d430022c1e94008b067d0022c25bc008b0045002ec063400bb02cf002ec045400bb02c3002ec0c5400bb093f002ec17dc00bb03bb002ec163c00bb031d002ec1d2400bb) (ReplayFast.packedGroup 1 0x1b86a08006e1b2e001b800a8006e013e001b83698006e0792001b81e68006e0796001b81e38006e1b4e001b849e8006e0002))))
def a12 : List (Nat × Nat) := [(10,0x3880fe0788384180079), (13,0xe203c41c20c003c813805a028), (15,0xe203c41c20c004f0138058028), (67,0x38807d03a01b00d605c028013c09a00c), (69,0x4b41780a004e81f40f407403600f807803b01c00c8054024)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9250024c359c0093084b0024c31a400930c110024c047c009300ed0024c000c0093012b0024c0124009b04f70026c017c009b00630026c0254009b03f30026c0e94009b07830026c0bcc009b06910026c168c009b08790026c00dc09d10049817e80126078e00498187801260ff2004981e5801260792004980298012601120049802a80126166600498278801260bee004980ac8012600d204f48020c0bf4008303c70020c0c3c008303cb0020c0194008300190020c0214008300510020c334c00830cd50230400ae055e002b8159800ae1a82002b86cb800ae013e002b8369800ae0792002b81e6800ae0796002b81e3800ae1b4e002b849e800ae0002002b8411800ae0ff2002b8648800ae076e002b81d9800ae0052002b8363800ae0c7e002b8042800ae00a2002b84dc800ae1796002b8040800ae005608028010c006c004302fd0010c0004004302a90010c005400430d650010c1b4c004303c90010c0f34004303cb0010c0f1c00430d970010c369c00430d410010c027c0043030f0010c208c004307f90010c30cc0043058d0010c0194004300850010c0144004303bb0010c323c004303b50010c0ec4004300210020c1b14008309250020c35f400830c270020c047c008307850020c00f40c5d0021800d80086078e002180008008605520021800a800861aca002186a0800861b2e0021804f8008618660021802880086010a002181e58008600ca0021814480086061e002183fc80086079a002186b3800861096002186138008618260021808f82282003702b3000dc350400370d97000dc00540037009f000dc1b4c003703c9000dc0f34003703cb000dc0f1c00370da7000dc24f400370289000dc08ec0037030f000dc0004003702a9000dc0a6c0037036b000dc32340037001b0010c0084008300410024c0efc009303bb0024c323c00930cbf0024c0ed400930b2f0024c0ec4009305870024c096c009303390024c07ec00930a5f0024c28d4009303450024c1a8c009308010024c1bac009305250024c11dc009309250024c1b24009307cd0024c0f4c009302ad0024c0a4c0093071f0024c0b4c009300ed0024c1d1c0093051f0024c01ec0093029d0281401060792004181e3801061b2e00418020801260092004d83f48013614be0bf88024c0104009300150024c0b2c009308c50024c0c840093001b0024c350400930d970024c027c009302890024c08ec009300010024c0aa40093060b0024c1fe4009304530024c0f34009303cb0024c0f24009303c70024c0a6c009302cd0024c0124009b0bbf0026c2cbc009b0bdf0026c2f84009b0cbd0026c323c009b025b0026c0ce4009b03450026c1a8c009b08010026c0d44009b084b0026c163c009b04770026c11ec009b0ae70026c0ab4009b0c110026c03b4009b02d30026c0b44009b043d0026c0074009b02c70026c0594009b00690026c0304009b053d027f4012600820049800a80126059600498462801260642004982f380126088a00498010801260036004986a0801261b2e0049804f801260da6004981e480126079a004981e580126078e004986d380126127a00498000801260552004986b2801260512004981668012605aa004980328012600320049836780126008a004986558012618ba004986798012617f200498647801261ace00498425801260b1e004985fe8012601da00498067801260092004d844b80136125e001c8024c04ac009305e70024c1114009306cf0024c0064009303cb0024c0194009303c70024c015c009300590024c2ccc009307ff0024c17dc009300870024c0304009300fb0024c154400930691006540116002a0045816580116118a004586a0801161b2e0045804f801160da6004581e480116079a004581e580116078e004586d380116127a004581878011600020045815480116059a004581b58011604b60045819c8011603f60045851a80116068a00458400801160dd60045829280116017a004581568011605260045838f80116112200458492801160d92004583e680116112e004585bd80116052a004584ea8011600f6004580728140a008300150020c0b2c008308c50020c0c84008305e70020c1114008300210020c006c00830d410020c365c0083009f0020c1b4c008303c90020c0f34008303cb0020c0f1c00830da70020c24f4008300010020c0aa400830d650020c0b34008302d50020c3244008303b70020c01e4008300650020c1b3c008300450020c297c00830d7d0020c0f8c00830c750020c0104009301450024c0164009301130024c02dc00930555044b401060bce00418222801060d9e004181e58010600ca0041801c801060bc6004183fc80106078e004183ff801060bee004182308010607460041805180106014a004180bb801060a9e0041844b8010609fe004180628010600ae00418020801260e9604f48022c0054008b00790022c0a94008b06d30022c0f24008b03cd0022c0f2c008b03c70022c365c008b0da70022c0004008b09250022c2914008b01fb005e400860036002186a0800861b2e0021800a80086013e00218369800860792002181e6800860796002181e3800861b4e0021849e8008605120021843780086047600218187800861046002183fc80086059a002181b5800861922002181db80086076600218014800861806002183638008619420021862580086190a002186358008600ca002181908008607620021812d800860672002180fd8008614be0021851a80086068a0021835180086100200218375800860a4a002181da8008610da0021823b8008608f60021831f8008618ce002181568008605260021838f80086191e002186078008605a6002181688008601da0021814a800860776002181df80086003a002180b280086018200218497800860a9a0021829e8008609ca002185c18008609fe0021800b8008611ea002180788008619ea0021830e8008616660021805a818a2003b030f000ec17dc003b06f1000ec0514003b00b7000ec156409e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1770015c0fdc0057003f027f400a61a8200298000800a605520029800a800a61aca002981e4800a60046002986be800a6059600298462800a6064200298010800a60bce00298222800a6003600298369800a6079a002981e5800a6078e002986cb800a61b4e00298166800a60052002b8633800ae0d9e002b808f828a2004700150011c0b2c004708c50011c0c84004700210011c179c004704450011c006c004702fd0011c350400470d970011c027c004706d30011c0f24004703cd0011c0f2c004703c70011c369c0047093d0011c0a240047030f0011c0004004702a90011c208c004707f90011c0b3400470c910011c00ac004700410011c0f9c00470ca90011c2f74004703b10011c008c0093) (ReplayFast.packedGroup 2 0xf6016e003d80a2800f600aa003d818d800f6023e003d801c800f6061e003d800e800f60aa6003d829a800f60c6a003d8161800f6007e003d801e82062009b02fd0026c1894009b003d03174012608f2004981b6811da005705e70015c1114005708230015c1fe4005703cb0015c1ffc005705f70015c1184005700690015c0e8c0057))))
def a13 : List (Nat × Nat) := [(13,0x7101e20e106001e405a028), (14,0x1ac40f207403701a80c8058027812406e026), (16,0xe203c41c20c003c81d009c02d), (17,0x35887101e20e106002600f202d), (20,0x35887101e20e106001e405a01e), (21,0xd621c403e81d00e006603200f807002d012008403a01a), (30,0xd620b804c81e40e806e033819009e04901e00dc064029012008403e01d), (32,0x1d58e061c403e81e409e03e01780b405201f), (34,0x6b10e203c41c20c005482600f204f01780a805001f), (36,0x2000f107703941a00b0), (38,0x3a01a007803801900c005a02a014809804201d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cd000bc0f24002f0d97000bc0a6c002f0d41000bc0b34002f036b000bc3234002f03b9000bc0ef4002f040d000bc005c003b03bf000ec0eec003b0c8f000ec33a4003b0cbf000ec0ed4003b0b2f000ec0f84003b0c73000ec31ec003b0c81000ec0ec4003b074d000ec20d4003b025b000ec0ce4003b01fb000ec28d4003b0345000ec1a8c003b0da3000ec2004003b06eb000ec1494003b08ed000ec1b0c003b0035000ec30e4003b02ad000ec0a4c003b01a7000ec1c7c003b043f000ec03b4003b0925000ec1f34003b0295000ec2584003b09d5000ec30a4003b0503000ec1b3c003b007b03a34005e00460017816f8005e002a001781e38005e061e001780008005e0552001784118005e0ff2001781e68005e0796001781e48005e1b2e001786a08005e059a001781b58005e05aa001786488005e076e001781d98005e088a001782f28005e0bce001782df8005e0f7a001786748005e120a0017800f8005e0642001785b18005e04b60017819c8005e03f6001783fd8005e146a001781a28005e0d46001786d18005e1002001783758005e0a4a001782c78005e127a001786508005e0d7e001785f28005e055a001780d38005e0e3e001780738005e087e001780328005e199e0017814a8005e035a001780ee8005e06a2001784b08005e13aa001782188005e1862001781638005e0d9e0017800e8005e09ca001780b28005e02460017800b800a619ea05ea8011c0054004700010011c0aa400470d970011c182c004703c90011c0f1c00470d410011c3234004703b90011c0ef40047040d0011c008c005303bf0014c0eec00530c8f0014c33a4005303b50014c2cbc005303e10014c318400530c810014c0ec4005302b50014c1d34005305a50014c07ec005303450014c1a8c00530da10014c368c005308010014c1bac00530c390014c3194005302ad0014c069c005306470014c1f340053015d04ab4008e0002002381548008e1b2e002383058008e1a820023816a8008e0b7e002386778008e120a0023800f8008e03f6002383fd8008e1b42002386d18008e16b60be4800fc2414003f0c6b000fc21a400370c91000dc0edc003703e3000dc1f7418b90015800080056079a001581e5800560792001581e3800561b2e001586a080056002a001b83698006e1b4e001b800d8007e003e002380108008e12b2002381dd8008e077e0023800f8008e078e0023800d8008e1a82002386cb8008e002a0023804f8008e0792002381e68008e0002002383698008e0796002386d38008e0042002385f18008e00a2002381548008e1aca0023862a8008e1922002381db8008e07ca002385f58008e127a002381658008e061e002384118008e0ff2002381668008e088a002382f28008e0bce002384628008e0642002383618008e0d9e002381d78008e004600298150800a6068e002986be800a6120600298628800a600720029808f800a60052002b8035800ae00da002b82fb800ae028a002b805b800ae007a002b82ab800ae05fe002b84aa80232005305e70014c1114005306cf0014c0c84005303c70014c0144005300190014c0f2c00530b810014c225c005301650014c2dec005300e3000e4008e1a82002381668008e0036002380008008e05520023800a8008e1aca002386cb8008e0792002381e68008e0da6002381e58008e078e002386d38008e003e002380108008e18aa002382f38008e088a0023804f8008e17c6002383678008e0596002384628008e0642002380288008e17d60023800c8008e1922002381db8008e07ca0023849e8008e0512002385f68008e124a002386b38008e1096002386288008e18a6002380768008e17a6001c8010c0aa4004302670010c07e4004309470010c24c40043094104a24007e0036001f80008007e0552001f800a8007e1aca001f83698007e0792001f81e68007e0796001f81e38007e1b2e001f86d38007e0512001f811d8007e0596001f81878007e0ff2001f86a08007e06d2001f86488007e076e001f84f78007e1776001f84478007e076a001f83638007e191e001f81dd8007e077e001f84628007e0642001f800f8008605420021852f800861afa00218481800860afe0021863a80086007200218133800861082002184a38008612260021854380086125a0021851e80086052e002184a2800860dde0021847080086059e002185fe80086053a0021816b8008601fe0021827e8008602aa04f0800fc0054003f02cb000fc006c003f09ef000fc0ed4003f0c8f000fc0eec003f03bf000fc2314003f0321000fc3504003f0d97000fc08ec003f0289000fc3244003f03b7000fc2eec003f0049000fc0b4c003f06d3000fc0f24003f03cd000fc0f2c003f03c7000fc369c003f088f000fc1b1c003f001f0010c27c4004300010010c0aa4004302cd0010c24c400430bed0010c249400430be90010c359c004303450010c2004004300450010c3144004302ad0010c01b4004300ed000e4006e1a82001b86cb8006e002a001b804f8006e0da6001b81e48006e079a001b81e58006e078e001b86d38006e127a001b80008006e0552001b86b28006e191a001b81dc8006e0566001b800d80086055e002180108008e077e002381ef8008e0776002386478008e0b8e002382c18008e19da002382e78008e010a002381ec8008e0ac2002386bb8008e0102002383b280f4a0043001b0010c0bf400430d410010c365c004300150010c027c004306d30010c0f24004303cd0010c0f2c004303c70010c369c0043093d0010c0004004302a90010c3594004302890010c08ec004302cb0010c0c3c004308230010c1fe40043029b0010c0b34004302d50010c1114004305e70010c2314004303210010c0084004700230014c0a84005303470014c35f4005300290015c010400570ca70015c32f400570c690015c0ebc005700390015c047c0057002b001fc0154007f0145001fc00f4007f02d3001fc0124007f02b7001fc18bc007f062d001fc0134007f02f7001fc019c12a9) (ReplayFast.packedGroup 3 0x170011c2864004704450011c1694004703c50011c2ddc0047001d0011c07dc00470ce90011c0f1c004701430011c3504004702cd0011c0eec004707310011c1634004708d90011c0f2c004700a70011c0404004704eb0011c065400470a150011c163c004702390011c27ac004701970011c287c004708850011c0f0c004701910011c2414004702af0011c0c3c004708230011c0b5400470c910011c0edc004703b30011c333c0047063f0011c0414004709730011c00bc0047077f0011c303c004702930011c237c004703090011c034400470b1d0011c016c00470a8f046040076120a001d814d8007617ca001d842182d52002f02b3000bc0054002f03c7000bc0c3c002f0001000bc0aa4002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2381668008e078a002380a18008e014e002385bb8008e003a002380fb8008e0e62002382c68008e02020023846c8008e09d6002380c78008e032a0023850f8008e142a002382c78008e0472002384f58008e004600298517800a6035200298607800a6090a00298068800a6053206ec8011c0004004702a90011c365c004700150011c16fc0047) (ReplayFast.packedGroup 1 0x8e1b2e002380008008e002a002382df8008e19d2002381dd8008e1432002384828008e088a002382d28008e002e002381548008e0796002381e38008e1a82))))
def a14 : List (Nat × Nat) := [(10,0x1c40788384180079), (11,0x3880f106001e405a028), (13,0x7101800a804c0184050021), (14,0x7101800ae048818405c021), (15,0x7101800a80488184050021), (16,0x1e20e507082ec16e0ad04f0244052021), (17,0x1ac43880fe07883000f202d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5830023c035c008f07510023c09b4008f033d0023c06bc008f01b10023c0ccc008f04c90023c1c14008f04c70023c125c008f02150023c0844008f0a050023c2b9c008f08950023c07f40921004586cb8011600020045801180116077e004581dd8011619d20045800a80116007a0045861480116188600458646801160772004581de80116081a004581f0801160b4a004580128011610de004581e18011606420045836980116191e004581da8011607620045800b8011605fa0045815980116078e00458187801161046004583fc801160536004586a080116054e004584298011605e2004581fa80116007e004582c18011601ae004583a88011604da004580df80116035e0045821d80116182a004586588011605620045800983482007f0823001fc1fe4007f03cb001fc0f1c007f074d001fc01441795003d8646800f60772003d81de800f6081a003d800a800f61b2e003d8000800f60046003d81df800f60776003d8674800f607c2003d82d2800f6004a003d8437800f60786003d8190800f6191e003d81da800f60762003d8476800f618e6003d841a800f6002e003d817e800f6055e003d8159800f6078e003d8187800f60552003d8411800f60ff2003d81e6800f60796003d86a0800f6059a003d811a800f60e62003d85f3800f60b8e003d82e7800f60e9a003d8014800f60d8e003d8667800f606a2003d8015800f6022a003d8384800f60fca003d8230800f6011606ac8015c0214005702fd0015c208c005707f90015c0f2c005703c70015c299c005707850015c18bc005702eb022a400a6079a002981e5800a60792002984b3800a604ae002980e0800a6070e0029857d800a6041607008012c3234004b03b90012c0ef4004b040d0012c0054004b0d970012c0004004b00230012c0efc004b03bb0012c33a4004b03e10012c1694004b0c8f0012c0ed4004b03b10012c005c004b02fd0012c0aa4004b060b0012c208c004b07f90012c0f2c004b03c70012c0a6c004b0d410012c0b34004b03c50012c050c004b00a70012c00a4004b0c290012c0094005702a10015c21a400570cc70015c2e4400570cb50015c00e40057003b0015c098c005701cb0015c00ac007b0583001ec07dc007b0a2f001ec3054007b0013001ec1e2c007b0709001ec0454007b002f001ec30e4007b0239001ec06a4007b0485001ec0a64007b0d230390400be0272002f81e3800be00aa002f81e5800be014e002f82f6800be019e002f80238349a005703cb0015c0f1c005703c50015c029c005703cd0015c0b34005700850015c014400570d190015c2eac00570a8d0015c0b6c1b25002586cb8009600020025801180096077e002581dd8009619d20025800a80096005200258614800960796002581e380096191a002581dc80096077a002582068009607c2002582d280096078a002580538009602860025864780096076a002581d880096002e002581878009605520025830580096079a002586a080096059a0025862180096004a002b82c1800ae0056002f8363800be199e002f865a800be0f9a002f8017800f60e12003d802a800f6022a003d809c800f60c02003d83d2800f60be6003d80c5800f618ca003d816d800f6134e003d81318364a005f03cb0017c0f1c005f03c50017c029c005f01430017c182c005f07f90017c3234005f03b90017c0ef4005f01670017c01a4005f01370017c0e3c005f018d0017c0654005f0a510017c1d24005f03d90017c1dac005f0b410017c1d840785002b86cb800ae03ee002b817e800ae0002002b8154800ae0796002b81e3800ae0536002b86a0800ae059a002b8646800ae0772002b81de800ae054e002b84f5800ae10a6002b811b800ae0472002b860a800ae1872002b8009800ae0bea002b83c581c22004b03cb0012c0f1c004b040d0012c0f84004b05a50012c0f14004b00a70012c0194004b00850012c0144004b05610012c00ac004b00810012c00940c91002981e5800a6078e00298646800a60772002981de800a6081a0029800a800a61b2e00298000800a60046002981df800a6077600298674800a607c2002982d2800a6078a00298053800a6191e002981da800a607620029800b800a6055e00298159800a6061e00298154800a60c16002983fc800a60536002986a0800a6059a00298398800a617ce002982e3800a60b9e00298042800a6005600298014800be0542002f8663800be1722002f801c800be008e002f8533800be0c56002f808a800be02ce07088014c008c005303bf0014c0eec00530c8f0014c0ed4005303b10014c365c005300010014c33a4005300150014c0f1c00530c430014c00a40f99002b81e5800ae078e002b8206800ae07c2002b82d2800ae078a002b8053800ae12ae002b8301800ae0132002b835d81c22005300170014c365c005300010014c008c005303bf0014c0eec00530ce90014c0054005302a90014c1cc400530be70014c021400530c8f0014c0abc005303c70014c173c005302b30014c0f2c005305c70014c08d4005300a70014c050c00530c7b0014c0ed4005303b10014c1b0c005303af0014c0bf4005307f90014c0a6c00530d410014c0b3400530c8d0014c0ee4005303bd0014c0a9c005309670014c214c005300290015c04540057011f0015c1c2400570c390015c29bc005706bb0015c086400570c650015c020c005702630504400a6010a0029817e800a61046002983fc800a60796002981e3800a614ce002983c2800a60c5a00298177800a6001e07368011c005c004700150011c0004004702a90011c365c0047060b0011c0f1c00470d410011c0b34004702d50011c16fc00470ce90011c2864004703bb0011c008c005302df0014c21bc005307bd0014c3544005303210014c0adc005300850014c0074005307310014c1d440053058d0014c06bc0053058b0014c0344005300f50014c1d9c0053012b0014c05f40053051d0014c184c0053058f0014c17dc005302390014c068c005300870014c0a5c08fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3cd000bc0f2c002f03c9000bc0f1c002f0d97000bc0a6c002f0d41000bc0b34002f0c8d000bc0ee4002f03bd000bc1034002f02b3000bc005c004702fd0011c008c004b03bf0012c0eec004b0c8f0012c33a4004b03b50012c0f84004b03b10012c1694004b08ed0012c0094007b06d3001ec21bc007b03c3001ec00f4008302a10020c1fa4008303470020c331c00830b910020c00e4008306e50020c0104008b01f70022c1cc4008b07510022c09b4008b0a2f0022c30a4008b028f0022c0cbc008b01a10022c3054008b0cb10022c21e4008b049b0022c004c008b029f0022c080c008b01ff0022c1244008b02b10022c084c008b04f50022c2254008b00750022c0b2409d10041819080106191a004181dc80106077a004181df8010607760041864780106076a004181d88010611da004182068010607c20041817e80106055e0041815980106078e00418187801061046004181e58010617ce004182e3801060b9e0041864a80106010a00418015801061962004183aa80106022a07e4801ec3234007b03b9001ec0ef4007b040d001ec0054007b0d97001ec0004007b0023001ec0efc007b03bb001ec33a4007b03e1001ec1694007b0025001ec21bc007b03c3001ec1b4c007b0c73001ec20d4007b0c8f001ec0ed4007b03b1001ec005c007b02a9001ec114c007b03cd001ec0f2c007b03c9001ec3504007b003d0020c30a4008300450020c1b1c00830ccf0020c1b94008300410023c0d44008f) (ReplayFast.packedGroup 0 0x2f0015000bc0004002f02a9000bc1fe4002f))))
def a15 : List (Nat × Nat) := [(11,0x1c407883000f202d), (20,0xe203fc1ca0d0067828013e091), (21,0x2aa071015c07403400e005e02d01500a404c01f), (23,0x1c406701fc0ec068033817809e04d02480a404201f), (31,0xe201d009e03801780b4052014)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x270011c07ec004700190011c02240047014b0011c207c004704e50011c16c40047092f060b400761b2e001d830580076002a001d8646800760772001d81de80076081a001d82d9800761042001d81e7800760b4a001d800080076088a001d81df800760776001d86748007607c2001d864780076076a001d81d880076188a001d800b80076124a001d84bb8007607a2001d81e3800760f9a001d8186800760566001d83d9800760552001d81e5800761a82001d8166800760e62001d84b0800761812001d82e38007617ee001d830280076010a001d82f8800760c0605b8800bc3234002f03b9000bc0ef4002f040d000bc365c002f060b000bc0054002f03cf000bc1694002f0001000bc1114002f03bf000bc0eec002f0ce9000bc0f84002f0cc9000bc1ecc002f03cd000bc0f2c002f03c9000bc0f1c002f05b3000bc2084002f02a7000bc1b54002f0da7000bc27a4002f0993000bc2ffc002f0c09000bc30ac002f0017000ec34b4003b02e1000ec0a34003b0bb701e84005e1b2e001783058005e002a001781e78005e0b4a001782228005e077e001781dd8005e191e001781da8005e0002001781548005e1a82001785fb8005e03f60034800ac0004002b03cd000ac0f2c002b03c7000ac365c002b029b000ac3504002b02d5000ac3244002b03b7000ac0ecc002b0017000ac008c002b0025000ac33a4002b0905000ac0eec002b03bf000ac2864002b001d000ac1634002b0029000ac1ef4002b0321000ac2d8c002b0015001ec0a84007b0869001ec2e44007b098d001ec2fac007b07fd001ec247c007b091b001ec0d3c007b051b001ec0144007b017d001ec0ac4007b075f001ec1584007b0621001ec2dc40b45001586cb800560002001580128005619d2001581dd80056077e00158222800560b4a0015801480056078a0015836980056120a0015800b80056002a003d8154800f6079a003d81e5800f61a82003d8648800f6076e003d801e8010617d6004186678010604ce004180fc8250a007b02a9001ec0f34007b03cb001ec0f24007b0843001ec1cd4007b03e5001ec099c007b01f9001ec0d3c007b0947001ec146c007b0211001e400a61b2e00298000800a6004a00298674800a607760029800e800a60b1a002981df800a6088a002982d2800a6143200298482800a600460029800b800a6079a002981e5800a6078e0029814d800a61a8200298166800a61922002981db800a6028600298053800a602020029846c800a609d6002980ca800a6032e0029850f800a6142a00298442800a60b1e002981e1800a604720029812c800a604c6002981c1800a60052004181508010610d2004185c88010617d6004183fe80106173e0041819d801060b5e0041843f812da00530d410014c365c005300010014c009400530ce90014c0eec005303bf0014c1114005305a50014c0f1c005301430014c0b340053001d0014c1634005308d90014c0f2c005300a70014c2864005301010014c13ac005301970014c065400530a1f0014c2214005303c30014c098c005305e50014c2414005300170014c0054005302a90014c0f3400530c910014c0edc005300290020c28ac00830beb0020c333c008307fd0020c2e7c1285002986cb800a6000200298012800a619d2002981dd800a6077e00298222800a60b4a002981e3800a60286002986a0800a6059a0029800e800a60b1a0029846c800a6079600298053800a6143200298080800a609d6002980cb800a6032a0029850f800a6110a002981e1800a6002e00298648800a6076e00298421800a60e6a002983fe800a6173e0b56800ec0004003b0025000ec2414003b0017000ec0aa4003b03cd000ec0f2c003b0d97000ec3504003b0c91000ec0edc003b03b3000ec08d4003b001d0014c00a400830beb0020c099c008301f90020c0d3c008309470020c0104008b01bd052d400761b2e001d800080076004a001d8154800760e62001d800e8011619d2004581dd80116077e00458222801160b4a0045850c80116120a0045801180116002e0045830580116079a004586a080116078a004585ad8011616d60045813180116056e004580228011e10d2004785f58011e128e004780de8296a008b00250022c365c008b00010022c33a4008b03bb0022c0efc008b0a190022c008c008b02a90022c1cc4008b001d0022c1114008b05a50022c0f14008b0b6b0022c0adc008b03cd0022c182c008b0b5b0022c0d4c008b0d410022c098c008b00170022c0f2c008b0c910022c0edc008b03b30022c0104008b03e50022c1f7417d90041811a801060552004184a3801060a36004184a180106037a004183e980106041a004181088010608e207028012c008c004b00170012c0054004b00010012c0aa4004b0d970012c182c004b07f90012c0f34004b03cb0012c0f24004b03c70012c3504004b02cd0012c0da4004b0c8d0012c0ee4004b03bd0012c1034004b05bf0012c0f84004b0c730012c315c004b03bf0012c20d4004b02670012c16bc004b01f90012c2104004b034f0012c251c004b051b0012c250c004b08650012c0eec004b0be70012c0a5c004b02b10012c0834004b02130012c0844004b0c210012c3054004b0c8f0012c1d34004b00510012c0ed4004b03b10012c009400830c290020c00f4008306c70020c333c008300390020c2514008300410022c1b3c008b07470022c0a74008b086f0022c01f4008b0c650022c03fc09f9004182df80106077e004181dd80106191e004181da8010607620041836380106185200418646801060772004181de80106081a004181f0801060b4a0041816680106078a004186c9801061a320041865a801060e8e004180c48269a007b01bb001ec075408e1002580fc8009605520025811a80096037a002583e98009612660025823882492004700170011c0054004700010011c365c0047029b0011c3244004703b70011c27bc0047088f0011c0ed400470c8f0011c0eec004703bf0011c16fc004709050011c1f741721) (ReplayFast.packedGroup 3 0xc2b0011c041c004705a90011c008c004b02fd0012c0094004f05830013c07dc004f0a610013c305c004f0cb10013c01cc004f05d50013c17cc004f014d0013c052c004f05730013c16c4004f00370013c03c4004f00bf0013c01a40d0500258646800960772002581de80096081a002585db8009605c20d2c8011c3504004702cd0011c365c0047060b0011c005400470bff0011c3234004703b90011c0ef4004703cf0011c1ecc0047040d0011c16a4004705b30011c2084004705a50011c0004004704450011c0efc004703bb0011c33a4004703e10011c25dc004703d10011c0f34004703510011c1b9400470c8f0011c0f2c004703c90011c0f1c0047029b0011c2fdc00470cbf0011c2cbc0047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a5000ec0004003b0445000ec0efc003b03bb000ec33a4003b03e1000ec323c003b03b5000ec0ec4003b0c45000ec005c003b0925000ec25dc003b03d1000ec301c003b06e5000ec0f1c003b07cd000ec0c34003b02b3000ec3324003b07b3000ec208c003b07f9000ec0f34003b03cb000ec3504003b02cd000ec2ffc003b0163000ec00740047) (ReplayFast.packedGroup 1 0x3b0d97000ec182c003b0015000ec3234003b03b9000ec0ef4003b040d000ec16cc003b0821000ec0f3c003b))))
def a16 : List (Nat × Nat) := [(10,0xe203c4180079), (11,0x3880f1060027c05a019), (14,0x3880fe078830013002d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c5000ec02c4003b03b5000ec0ec4003b0891000ec0b34003b05e7000ec1b3c003b036f000ec07ec003b0005000ec2334003b02e1000ec2abc003b0189000ec2614003b006f03a34005e1b2e001780008005e19260017811a8005e1a82001781728005e06de001781b98005e191a001783e08005e0dba001781d08005e073e001786458005e04d6001783258005e0dea001782478005e19320017815b8005e03f6001781708005e050e001784db8005e0c1a0017864d8005e192e0017817e8005e0f1e0017866b82fba002b0001000ac324c002b02e3000ac3504002b02e5000ac087c002b069d000ac323c002b03b5000ac0ec4002b06c7000ac20ac002b06c9000ac0b64002b0c8b000ac0e7c002b03a1000ac365c002b036f000ac0dcc002b095f000ac3274002b0cb3000ac3234002b06dd000ac2244002b068f000ac0b34002b05e7000ac1114002b06cf000ac1694002b0221000ac1f04002b03c5000ac22a4002b0015000bc326c002f0085000bc000c002f0c89000bc005c003b0c99000ec337c003b001d0010c1ec4004305850010c1ac400430ccb04b8400760002001d864580076191a001d86a0800760742001d81cf80076136e001d834e80076191e001d81da800760762001d86cb800760552001d866c800760cf6001d835282fba002f03c5000bc0b64002f0c93000bc08d4002f0c8b000bc3404002f076d000bc3424002f0d2b000bc0a7c0d4d000380008000e1a82000381cf8000e0742000386cb8000e05ca000381b78000e1926000381b98000e12be0003864e8000e010a0003817e8000e0566000386468000e0dba0003834e8000e191e000381da8000e0762000384488000e059a000382f38000e1916000382228000e0d9e000386598000e08a2000381898000e0b8e000380558000e1406000385ec8000e0102000382b28000e17de0003800181852002b0001000ac322c002b0c8d000ac3504002b07c1000ac1b74002b0445000ac1694002b03c5000ac22a4002b02b3000ac0b64002b039f000ac0e84002b0d97000ac0b94002b036f000ac324c002b0373000ac257c002b0c9d000ac32cc002b069d000ac323c002b03b5000ac0ec4002b0891000ac1a3c002b02cd000ac179c002b06cf000ac0b8c002b0221000ac087c002b01fb000ac2334002b02e1000ac0014002b0015000bc3224002f0017000ec1314003b0353000ec0064003b0719000ec0624003b04e5000ec01bc09f5001981718006605ca0019811080066043e00198649800660572001983588006610d6001981a280066067e001980f1825ea002f01e7000bc2584133d001582e38005601560015827280056031207188002c07ec000b02ad0002c2004000b07b50002c0d14000b019f0002c1614000b005701d6400061b2e000186a080006191a000181dc80006077a00018206800060792000181e6800060c160001800080016002a000581e7800160b4a0005822280016077e000581dd80016191e0005867480016076a000581f080016000a0017862c8005e13de001780258005e054e00208002c365c000b060b0002c0054000b03cf0002c1694000b04450002c0efc000b03bb0002c323c000b03b50002c0ec4000b0c8d0002c0ee4000b03bd0002c1034000b00010002c33a4000b03e10002c0aa4000b03cb0002c0f24000b03c70002c0a6c000b0d410002c0b34000b00170002c0a84000b0a5f0002c2e44000b0bf70002c0064000b009f0002c3594000b0d7d0002c3024000b0c2b0002c30ec000b06d70002c28a4000b000503c6400661b2e0019830580066002a001981e380066191a001981dc80066077a0019820680066079e001982d28006600020019822280066077e001981dd8006619d2001981f08006607920019800b8006614be001985fb8006605fa0019864780066076a001981d8800660536001981508006617220019866380066068e001983f4800660552001981e5800661a82001981668006617fe0019800e80066185600198083800660032002382c18008e03ee002385178008e182e0023854c8008e00260023861d8008e0f16002382d88008e02960023808b800ba00330d97000cc182c00330015000cc0f3c003305a5000cc1114003303bf000cc0eec00330c8f000cc0ed4003303b1000cc0a6c00330017000cc0a8400330b91000cc2ffc0033001d000cc30ac00330107000cc0f1c00330c8d000cc0ee4003303bd000cc103400330001000cc33a4003303e1000cc0f2400330a5f000cc2fdc003302fd000cc0c2c00330cc7000cc00e4003307b3000cc208c003307f9000cc0f34003303cb000cc0064004700850011c2eac00470ac50694400761b2e001d830580076002a001d81e7800760b4a001d822280076077e001d81dd80076191e001d81da800760762001d814d80076002e001d8150800761722001d837280076078e001d8646800760772001d81de80076081a001d80008007619d2001d81f0800760792001d852f8007617ee001d8663800760566001d83d9800760552001d81e6800760796001d86a080076059a001d82d9800761042001d8398800761ad6001d8604800760b8e001d81e8800760c0a001d833180076010a001d805281102002f02b3000bc365c002f0c8d000bc0ee4002f03bd000bc1034002f060b000bc0054002f03cf000bc1694002f0001000bc1114002f03bf000bc0eec002f0ce9000bc0f84002f023b000bc323c002f03b5000bc0ec4002f0cc9000bc0aa4002f0453000bc0f34002f03cb000bc0f24002f03c7000bc3504002f02cd000bc0dac002f0c45000bc0c34002f0017000ec301c003b0925000ec1f34003b06e5000ec0d44003b001d0011c0a240047009f0011c35940047084b0011c3024004705c70011c30ac00470c170011c1b5c00470ced0011c096c004703390011c07ec00470a350011c0d14004708010011c1bac004705250011c2b9c004702ad0011c0a4c0047071f0011c20e4004707470011c0a54004707570011c01ec004709d50011c0b0c0a05) (ReplayFast.packedGroup 3 0x17816a8005e03ca001784318005e0572001786af8005e19aa001780c48005e0c72001785588005e192e001780cd827fa002b01fb04914000e05660003816c8000e0002000386458000e1a82000381cf8000e0742000386cb8000e05ca000381b78000e1926000381b98000e12be0003864e8000e1966000386468000e0dba0003834e8000e191e000381da8000e0762000384488000e0d1e000381668000e0bce000382228000e0d9e000382d28000e05c6000381108000e043e000383e08000e0d920003800b8000e078a0003800a8000e020e000380588000e003a0003864d8000e11e60003800180086031200218644800861562002180a7800861b260021816d80e3a003b0445000ec1694003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1781cf8005e0742001786cb8005e05ca001781b78005e1926001781b98005e12be0017864e8005e00060017800a8005e1936001780428005e05fa001781888005e19660017834e8005e191e001781da8005e0762001784488005e0d1e001781668005e0bce001782228005e0d9e0017835b8005e0bca001782f18005e05c6001781108005e043e) (ReplayFast.packedGroup 0 0x5e0002001786458005e191a001786a08005e0f820017836e8005e1152))))
def a17 : List (Nat × Nat) := [(0,0x7101e20c0), (1,0xf106002600f202d), (2,0x18d0aa80f1074039415209104200bc04e004), (10,0x1e20e506282a4132091), (11,0x1e20c004f81fc0f202d), (12,0x31a07141ca0bc05d82b815209f04c02440fe03f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21817280086043e0021841580086191600218646800860f820021836e800861b2e0021811a80086088a002182d2800860006002181e780086136a0021845480086059a002182f380086073e002181d08008606de002181b98008612be0021864e800860d9e002186808008603ce0021823e80086192e0021811f8008602d200218356800860b02002181c780086029208f8800cc350400330001000cc1a7400330c8f000cc0ed4003303b1000cc1b2400330c93000cc365c00330235000cc3234003302e3000cc0b940033021f000cc1b7400330445000cc169400330003000cc0f3c003309b5000cc322c0033039f000cc0e840033036f000cc0dcc0033095f000cc327400330cb3000cc22440033068f000cc0884003307c1000cc0b34003301fb000cc001400330527000cc26ac00330861000cc0b8400330c99000cc325c003309b7000cc006400430aa30010c005c004301910010c16240043092b055d400660002001986a080066191a0019836e80066088a001982d2800660006001981e78006605ca001986cb8006606de001986498006606e6001984af8006603f6001985238006608b200198645800660dea001981148006606ee00198329800660e5e001981a5800660a4a001981718006604420019810f80066046a0019843080066073e001981d08006613560019841580066136a0019864e800660e4a0019834e80066191e0019815c8006601560019842a800661912001980f18006603920019835e800660c9e0019800c80086092a00218257800861052002181038128a002f05e7000bc1114002f06cf000bc2a8c002f0189000bc1394002f006f027d4000e0002000386458000e1a82000381cf8000e0742000386cb8000e05ca000381b78000e1926000381b98000e12be0003864e8000e1966000386468000e0dba0003834e8000e191e000381da8000e0762000384488000e0d1e000382228000e0b4a000381718000e043e000381bb8000e0f82000381668000e0006001782c48005e1256001780fc8005e1366001782938005e0dea001783628005e05c2001781358005e078a001784548005e003a001783638005e13460016800ec02c4003b0aaf000ec060c0c6d001786a08005e00020017834e8005e191e001781da8005e0762001781728005e06e6001786cb8005e06ee001780018005e0b12001784d98005e0d8a001783648005e05e2001781cf8005e07420017800b800761936001d8188800761916001d8646800760f82001d836e80076088a001d82d2800761926001d80fc800760dea001d813580076078a001d845480076045a001d8115800760a4e001d8170800761256001d816c800761122001d8171800760442001d83928007606de001d84af80076043e001d8166800761336001d864c800760d2e001d826280076134a001d84db8007601d6001d833d8007615ba001d83ea8007619f2001d8085800760322001d85f780076053e001d8148800761562001d84be8007601ee001d815c80076060a001d82158007605ae07ce800bc3504002f0c8d000bc0004002f06dd000bc1114002f05a5000bc324c002f0d97000bc1a74002f0c8f000bc0ed4002f0003000bc1624002f01f9000bc1bd4002f026b000bc0f14002f02e5000bc149c002f02e1000bc0ec4002f0373000bc0ddc002f09b3000bc1b14002f092b000bc2244002f039f000bc0e84002f036f000bc257c002f0c9d000bc0b8c002f0221000bc1c94002f0235000bc087c002f07c1000bc32cc002f0c8b000bc0b34002f0733000bc248c002f0017000ec1b1c003b04bf000ec02c4003b099d000ec333417b5001786a08005e1b2e001780008005e0d3a001786478005e076a001780018005e0b12001780fc8005e05ca001784918005e191a0017836e8005e088a001782d28005e19260017837a8005e04d6001781e28005e0a4e001781708005e0762001781b98005e06ee001784d98005e0d8a001784958005e05b2001781b78005e12be001781718005e043e001783e08005e0742001781cf8005e1916001781668005e1336001782628005e134a001781aa8005e0faa001780c88005e00320ab08001c000400070c8b0001c35040007039f0001c0e8400070d970001c0b940007036f0001c324c000703730001c257c00070c9d0001c32cc00070c8d0001c1b740007069d0001c323c000703b50001c0ec4000708910001c1a3c000702cd0001c179c000704450001c1b3c000705a50001c08d4000702e30001c0884000707c10001c000c002f0015000bc326c002f0017000ec0f14003b026b000ec192c003b048f000ec3264003b02e1000ec0a1c003b060d000ec325c003b001d0010c1b1c004300210012c3224004b00230012c02b4004b05850012c2f5c004b06f90012c2a5417dd002380428008e05fa002381888008e1916002383478008e0cf20023866a8008e010600238356823e2004303210010c0214004302fd0010c0c4400430c8b0010c02a4004309170010c335411f1001d86a0800760002001d81cf800760742001d8646800760dba001d8222800760b4a001d800b80076078a001d86cb800761926001d811a8007605ca001d81b98007606de001d813580076091e001d814380076192e001d81708007612be001d864e800760006001d800a800761936001d8042800760566001d834e80076191e001d8171800760442001d810f8007603ca001d83ec800761306001d8431800760b0a001d815c83342002f0001000bc3504002f039f000bc0e84002f0d97000bc0b94002f0003000bc0054002f0c9b000bc0acc002f0c8b000bc0dbc002f0c93000bc0dcc002f095f000bc3274002f0cb3000bc3234002f06dd000bc1a74002f0c8f000bc0ed4002f03b1000bc2244002f068f000bc0b34002f05e7000bc1114002f06cf000bc1adc002f0235000bc0b8c002f021f000bc1f04002f08a9000bc005c003b06c7000ec02c4003b0abf000ec23cc003b0c97000ec0624003b0ab1000ec0b84003b019b000ec2e9c1931) (ReplayFast.packedGroup 4 0xc8d0010c1f04004306dd0010c365c004302350010c1114004305a50010c000c004303cf0010c26d4004308a90010c26bc0043036f0010c0dcc0043095f0010c327400430cb30010c22440043068f0010c0b34004305e70010c1b3c004302210010c1c94004303750010c0dac004308f30010c01ec004301890010c043c004300830010c0084004b0ce70012c0094004f02a90013c24a4004f03570013c1304004f049d0013c0924004f02db0013c1454004f08290013c0e3c004f01db0013c0b5c004f046f0013c0d740fa10025800080096191600258646800961a82002581d080096073e0025864c80096136e002586cb8009605ca002581b7800961926002581b98009612be0025864e80096010a0025817e8009605660025834e80096191e002581da80096076200258363800960f820025836e80096046a0025817180096043e00258222800960b4a0025800180096079e002584da800961152002586598009611220025834780096059a002582f3800960d9e002580128009e193e002781898009e0b8e002783398009e08b60027814b8009e17de002783df8009e0ec6002781638009e0d8a0027866c81de2004b0c930012c0b8c004b02e50012c087c004b082b0012c0884004b07250012c0dd4004b036f0012c0dcc004b04d50012c281c004b02c70012c0924004b01e30012c076c004b03910012c20a4004b046f0012c0b0c004b036303594008605c20021800080086192600218171800861a82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x39f0010c0e840043069d0010c323c004303b50010c0ec4004306c70010c006400430c9b0010c324c004302e30010c0b940043021f0010c20ac004306c90010c322c0043) (ReplayFast.packedGroup 0 0x4302e10010c0acc004300010010c35040043))))
def a18 : List (Nat × Nat) := [(1,0x3c4180079), (11,0x6b106a02000fe07d032015009e03e01780b404c00e), (12,0xf106002a413e098), (14,0x1ac4aa80d404001fc0f206402f015005e02000f807401c004), (16,0x3c418009804080f805a01e), (17,0x65d2aa07141980c803e81e40dc03e01780b4052004)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b0002c0364000b08d10002c0c1c0c65000382228000e0b4a0003822f8000e0bf2000382f38000e11ce000384a78000e1296000383ad81fd200030c8d0000c3504000302cd0000c365c000300010001c0b8c000702e50001c322c00070c930001c1a740007039f0001c0e8400070cb30001c1b74000707c10001c0dcc0007036f0001c0ddc0007021f0001c08d400070c8f0001c11140007095f0001c0ed4000705a50001c3274000703b10001c2244000700030002c0f3c000b09b50002c0064000b06c70002c02c4000b0005000ac1624002b0849000ac24ac002b09b3000ac0b84002b028b000ac1b14002b0ccd064b40016000200058649800161b2e0005811a800161a82000586468001605c60005817280016043e0005836e80016088a000582d2800160006000581e780016136a000581cf800160742000581b78001606e6000584af80016193a0005834e80016191e000581da8001607620005800c800160d8e000580588001619160005800280056135a0015864c80056136e0015800a800861936002181a6800860f820021845480086135e002186598008611220021834780086059a002182f3800860d9e002181ba80086056600218042800860cf200218012800860312002180878008605c20021867380086116a0021823a8008605ae0021816180086071e0021816d80086093a002182338008606ae0021816380086124e0390800cc000400330d41000cc0e7c003303a1000cc365c003302e5000cc001400330015000cc326c00330c8d000cc1b7400330445000cc169400330003000cc0f3c00330c93000cc0b8c0033021f000cc26b40033034d000cc08d4003309af000cc0dbc00330373000cc257c00330c9d000cc1a7400330c8f000cc0ed400330221000cc1c9400330375000cc0da4003309a3000cc20ac003301e5000cc162400330863000cc0214003302b9000cc0094003302e1000cc339c003306e7000cc1b34003308b5000cc1c0400330829000cc1e9c003308e9023340016000200058649800161b2e0005811a800161a82000586468001605c60005817280016043e0005836e80016088a000582d2800160006000581e780016136a0005834e80016191e000581da8001607620005844880016073e000581d08001606de000581b98001612be0005864e8001606ee000583e08001619660005864580016059a0005800c80016016200058002800860b1200218424800861256002184d98008605c200218145800860d8a002186668325a000b00010002c324c000b0d970002c08d4000b0d410002c3234000b02e30002c0b94000b021f0002c1b74000b04450002c1694000b00030002c0f3c000b09b50002c0e7c000b03a10002c0dbc000b03730002c257c000b0c9d0002c0064000b00b10002c0a9c000b069d0002c323c000b03b50002c0ec4000b06c90002c322c000b07c10002c22a4000b0cb30002c2244000b068f0002c0b34000b05e70002c1b3c000b05e50002c0acc000b00050010c326c004308f30010c02140043007f0010c0094004302e10010c0084004f0c990013c3384004f004f0013c2594004f08f702c040086054e00218649800861362002186828340a000b00010002c324c000b0d970002c08d4000b0d410002c3234000b02e30002c0b94000b021f0002c1b74000b04450002c1694000b00030002c0f3c000b09b50002c322c000b039f0002c0e84000b036f0002c0dcc000b095f0002c3274000b0cb30002c1a74000b0c8f0002c0ed4000b03b10002c2244000b068f0002c0884000b07c10002c0b34000b01fb0002c0014004305270010c2184004302e10010c005c192d001986a08006600020019834e80066191e001981da8006607620019836480066191600198646800660f820019836e800661926001986cb80066046a001981718006605ca0019810f80066088a001982d2800660006001981e780066136a00198454800661122001981cf800660742001981b78006606e6001984af80066193a001981108006606ee001983638006610560019800c800861936002180108009e0b12002784248009e1256002784d98009e108e002781708009e0516002783628009e19320027864b8009e05e2002784db8009e15760027854d8009e15220027866e8009e0546002786448009e135205848010c000400430d410010c0e7c004303a10010c1a7400430c8f0010c0ed4004303b10010c1b1c004300190010c326c004306c90010c322c00430c8d0010c1f04004306dd0010c324c00430d970010c08d4004302e30010c0b940043021f0010c1114004305a50010c000c004303cf0010c26d4004308a90010c0dbc004303730010c257c00430c9d0010c0884004302b30010c0214004300210013c0094004f02b90013c336c004f00ab0013c02bc004f06b10013c2154004f0c990013c3224004f02a90013c3364004f09b70013c1a94004f064f0013c2aec004f02f10013c2fbc004f07b70013c04240d3d0025800080096191600258646800961a82002583e0800960dba00258649800961b2e0025811a8009605c60025817280096043e00258222800960b4a0025800180096079e002584da800961152002581cf800960742002581b78009606e6002584af80096193a00258659800960d3a0025864780096076a002581d88009611220025834780096059a002582f3800960d9e002581ba800961922002581db8009611e6002585ea8009603120025816d80096153a0025838e8009609d60025864b800960b0a0025816b80096144a002581458009612ca06a88010c000400430c930010c365c004302350010c350400430c8d0010c0b8c004302e50010c087c004306dd0010c1114004305a50010c000c004303cf0010c26d4004309af0010c0e7c004303a10010c0dbc004303730010c257c00430c9d0010c1a7400430c8f0010c0dd4004302e10010c0084004b02b90012c336c004b00ab0012c02bc004b06b10012c2924004b0ce70012c3224004b08290012c2b7c140d) (ReplayFast.packedGroup 3 0x2582c6800960b1e002581198009604aa002581e68009606a6002582fc800960266002581e3800960bce002581c2800960486002584808009600420025824f8009605b60025813e8009614e6002584138009607ae002582a080096057a060e8010c11a4004303790010c0dec045d001981dd800660b1a001982c78006604660019812a80066079a001981a98006607920019800a8006600320021847d80086105a002180eb80086149e0021811180086047a002182678008611fe002181188008604f60021842b8008606fe0826800cc0eec0033058d000cc163c00330233000cc095400330469000cc0de40033037d000cc215c00330759000cc23f41201001581c280056049608aa8002c04a4000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1290009c0f2c002701330009c1864002703c70009c0c3c002700650009c226c002700250009c05fc002701870009c2b5c0027048b0009c004c0c810025816f800960e9a002581e48009615b6002580ad82a82002301290008c04cc0023089b0008c1fe4002303010008c0044004b066d0012c104411050019816f80066003200258128800960776) (ReplayFast.packedGroup 0 0x27))))
def a19 : List (Nat × Nat) := [(0,0x1e20c0), (1,0xd621c4078020405e02d), (2,0x4001e40ec071037013409203c01c00c005a02a), (8,0x3ab1c0c3880e404001fc0f207102680bc05a005), (9,0x3589748aa81c4072038413809004001fc0f207102680bc05a020), (10,0x10007e83c01c80e106a83301780ac), (12,0x3969ac4cbe1c407e83c01c80e106a833015809f04001fc0f206c027012005e02a), (16,0x1e00ed07203781a00cf06602b011c04e), (18,0x35887102fc0e407082000fe07103200e005e020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x418004801061526004182108010601ba00418167801060fee004182138010603fe004185f980036038a000d80ef81412001304230004c04a4001303cb0004c01940013089b0004c0f1c0013013f0004c0504001305070004c122c00130a9f0004c1f8c001303010004c0034001300090020c0bb41231003d82f3800f6088a003d8000800f60bf2003d8001800f60b4a003d81e7800f60072003d8211800f60252003d81e5800f600ca003d844d800f60e9a003d8009800f61976003d801e8010617ea0041821480106027e004180a0801060a0e0041818082ae2007b0445001ec179c007b0001001ec17e4007b089b001ec0f2c007b0065001ec000c007b05a5001ec0f3c007b0039001ec108c007b0013001ec2fcc007b03c9001ec20bc007b0257001ec00f400830bf10020c1f6c00830a750020c1d74008300d90020c1a340083058f0020c09e40ca9003d8417800f6088a003d82f3800f60002003d82fc800f61136003d81e5800f600ca003d8001800f60b4a003d81e7800f60072003d8211800f60026003d8094800f6078e003d8187800f60da6003d81e6800f60792003d816e800f61402003d8462800f615a6003d806d800f6111a003d8270800f6118e003d80a081d7200730129001cc0f2c00730065001cc226c007307f9001cc179c00730445001cc0c6400730119001cc1e5400730413001cc0c0c00730323001cc036c00730173001cc1524007308c5001cc031c0bbd000580008001600060005815980016056a00058255800160bf20005844d800160e9a000581d880016076a00058647800160776000583fc80016078e00058222800160b4a0005864880016076e0005816f800160eb60005809980016078600058002800e6109a003983fa800e616be00398166800e6006e00398008800e60052003981f1800e60e1e0039853b800e60c0e05f68014c0f24005303490014c0e04005303cd0014c0d4c005303c70014c18f400530a0d0014c0974005303390014c190c005302010014c12ec005304a50014c0cac005301d90383400460b160011850e80046025204e08002c1114000b05a50002c0004000b05f90002c1d6c000b03c30002c04cc000b00030002c0f2c000b00650002c226c000b03b10002c0ed4000b0c8f0002c179c000b0c910002c0edc000b03cf0002c2dac000b06190002c0f8c000b00370002c2a4c000b00110002c001400530bf30014c00a400730035001cc037c00730c0f001cc190c0b1d00118000800460bf2001180018004607960011809980046088a001182d280046079e0011830c80046006e0011864880046076e0011844d8004616d6001181f1800460eb6001181e1800460762001181da80046191e001181dd80046002200398371800e615de003983218163a006f03c9001bc064c006f014105504004607920011864880046076e00118000800460006001182fc80046113600118222800460b4a001181e78004616d6001181f180046068a001181e58004602660011830c80046078e001180a1800460eb6001181e18004605be001183a680046056a001181d880046076a0011864780046077600118159800460766001182f2800460d820011835b800460bce001182f180046167a00118008800de049a00378013800de0d1a003782fb800de03da00378336800de003200378155800de059e04268008c0f2c002301330008c18640023089b0008c1d34002302b50008c0f1c002302b30008c162c00230aef0008c0044006f0141001bc2204158100358094800d6001a0035806e800d609160035809f82a2a005303c90014c0d14005300010014c000c005305f90014c0f2c005301330014c1114005305a50014c0f3c005306190014c0f1c005301430014c1d6c005303c30014c0b7c005300650014c226c0053074d0014c0ad4005302b30014c179c00530b3d0014c004c00530c0f0014c321c005300270014c1a34005305f70014c07b40053066d0014c0064005302ab0014c0b3c084d001380948004e001a001383508004e027e048a8002c0eec000b058d0002c0004000b00030002c17e4000b03cb0002c04cc000b04450002c1694000b03cf0002c1864000b03c70002c050c000b030f0002c0f34000b075b0002c0f0c000b03530002c0acc000b02b50002c12ac000b00650002c226c000b074d0002c1fe4000b00130002c0e0c000b00290002c163c000b011b0002c2a14000b0005001ac0064006b05bf001ac162c006b05f7001ac09a4006b024d001ac19a4006b02db024f400a606720029836a800a60792002981a2800a6000200298001800a60bf2002981e5800a602660029830c800a605be0029844d800a60e9a0029815a800a6079a002981e3800a605660029812f800a6097600298213800a60a4a00298394800a6034a00298156800a603fe0029835e800a6038a002983f1800a609a6002980c4800a602b6089e8009c0f24002703450009c0004002700030009c17e4002703cb0009c04cc002704450009c1694002703cf0009c1864002703c70009c050c0027075b0009c0f0c002702df0009c226c0027074d0009c0ad4002702b30009c179c00270b3d0009c004c0053024d0014c009c0053068d0014c17dc005301ed0014c19b4005300190014c0aac005302cf02134009e0eba002780ad8234a003307c9000cc04840033019302714004e1076001382228004e0002001380018004e0bf2001381e58004e02660013830c8004e07b6001381dd8004e0b1a001381e38004e0286001381878004e0b4a001383ad8004e0786001381598004e056a001382558004e00ca0013844d8004e0ff2001386488004e076e001381d98004e0bca001383608004e0bce001382f18004e0b16001380948004e000a001382c78004e0032001380138004e0552001380128004e0026002980c9800a60d4207ac8013c1b54004f03c90013c0d14004f089b0013c1d34004f03cd0013c0f1c004f086b0013c25a4004f03290013c0cdc004f01a50013c0a64004f07f70013c1c540c61) (ReplayFast.packedGroup 3 0x41805c801060532004182d1801060b1e0041848480106100a004184fa801060bbe03c2801ec1114007b05a5001ec0f3c007b0005001ec0f14007b0001001ec000c007b05f9001ec226c007b03b1001ec0ed4007b0c8f001ec0f2c007b03c7001ec3244007b03b7001ec0ecc007b05e5001ec1b04007b05e7001ec178c007b0129001ec00e4007b0423001ec17c4007b03e3001ec00f4008303390020c0104008b04290022c04fc008b01410022c141c008b0a9f0022c0c041101004181e480106068a004182f380106088a00418000801060bf20041800180106007200418211801060da60041815980106056a00418255801061136004181dd80106079a004181e3801060bca004182f1801060b1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4181dd801060ff2004181e480106088a004182d2801060bce0041809a80106025e00418096801060846004182c680106081e00418208801060f52004183ca8010608260041858f8010606060041819180106028e0041804480106057e00418041801060146004180ac8010602e6004182a480106053a00418277801060d260041818b801060586) (ReplayFast.packedGroup 0 0x4181e380106061e004181e58010600ca0041844d801060e9a))))
def a20 : List (Nat × Nat) := [(2,0x6b12e8871018009003f80bc05a01e), (4,0x75638187102e2071032013809a02f016808803c012), (6,0x3fc19e0be05d827c12c08b), (8,0x1a2438817007c8330100071037018406002d), (9,0x3ab1c0c1c808003c81c40dc04d01800b4054011), (12,0x2000fe07603881b80d606801f00ec06002d), (19,0x7101fa0e406e0334100079038819c05e02d), (20,0xe203f41f20e506682c0152090), (26,0xeac70303f81e40e204d01800b4054011), (27,0x35887102e208003f81c40c802f), (28,0xd621c407f82000f2071032813405e02d), (30,0xd625d10e203e018009002680bc05a01e), (32,0x358997c3880ff072033410007903881bc05e02d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b802d8017607c6005d825680176023a005d85358017616920bf2802dc0eec00b7058d002dc000400b705f9002dc253c00b70445002dc169400b703cf002dc0f2400b705e7002dc1fc400b701f3002dc014c00b7038d002dc036c00b700d9002dc037400b705bf002dc163c00b70acd05f94014e0236005380888014e0b1e005383468014e04f206548028c000400a305f90028c04a400a3094f0028c111400a305a50028c0f3c00a30c910028c0ec400a300050028c0f9c00a303b50028c323c00a303bb0028c0acc00a302cd0028c046400a3002d0028c142400a3041f0028c014400a7058d0029c2c8417e5002d8222800b60b4a002d81e7800b60646002d8181800b60002002d82fc800b60232002d818c800b60252002d81e3800b6061e002d84a7800b61046002d83fc800b61922002d81db800b60766002d809d800b6027e002d80b0800b602f6002d82a3800b607e2002d8279800b6104a002d85b4800b609de002d82cf800b6166a002d80168014e0e8208c48028c0b3400a303bb0028c000400a305f90028c221c00a305090028c0e3400a3041f0028c16fc00a3058d0028c036400a30bf30028c2b340b1d000f81698003e078e000f82228003e0b4a000f81e78003e061e000f80008003e0bf2000f84a78003e1922000f81d88003e000a000f81f38003e0dbe000f81da8003e191e000f81dd8003e1046000f83fc8003e079a000f81e58003e0792000f81598003e05d2000f835b8003e0bce000f81e28003e0fd6000f84398003e014e000f80a18003e0262000f820b8003e06a6000f808c8003e0606000f81918003e024a000f83d48003e0a16000f82c68003e167a000f81588003e032a000f80b08003e02b2000f82a58003e07f6000f859f8003e1586000f82218003e053a000f815f8003e052e000f80648003e0b16000f85948003e049a000f84138003e094e000f80f88003e08ca000f81128003e10a2000f821c8003e095a000f819b8003e15f2000f825e8003e044e000f84588003e03ea04b88002c0ec4000b03b50002c323c000b03bb0002c0f34000b03cb0002c0f24000b03c70002c0acc000b04450002c1694000b00010002c17e4000b05e70002c3244000b03b70002c0ad4000b074d0002c226c000b04ab0002c000c000b00050007c0f14001f06d30007c003c00a3083d0028c21c400a303490028c09dc00a305bf0028c0f0c00a301270028c013c00a300510029c17c400a703e30029c014c00b70057002dc138400b70af1002dc0e6400b700e1002dc224c00b70055002dc163400b70bf3002dc20ac00b70059002dc2bd400b70829002dc2bcc00b7063d002dc078400b704cb002dc07fc0715005981e48016604ee00598369801661592085c802bc0f2c00af0141002bc105400af075d03f24015604c205a08029c049c00a700650029c0eec00a702cd0029c104c00a7013f0029c020c00a706b90029c2bc400a703990029c137c00a702bf0029c098400a7058d0029c0a6400a705a1048440146088a005182f3801460002005182fc8014607760051800180146107a005182df801460b4a0051843880146078600518027801460da6005181e58014600ca0051844d8014607920051816980146026a0051821180146007a005182c68014608260051832d8014601f20051809f8014605b600518578801461242005185798014604ae0c6e8027c226c009f07f90027c0f2c009f058b0027c03d4009f003d0027c0044009f06610027c04fc009f030702f0400f6025e003d8211800f60bbe003d80b98104a001f04450007c1694001f00050007c0f14001f00010007c000c001f05f90007c226c001f03b10007c0ed4001f0c8f0007c0eec001f03c90007c0f1c001f02e90007c179c001f0c910007c0edc001f03cf0007c00f4001f058b0007c003c009f02cd0027c1064009f00490027c0f8c009f004d0027c0504009f07c50027c1f8c009f03c30027c2314009f00890027c190c009f0a8502c7401360672004d81e480136068a004d8000801360bf2004d82228013605d2004d82f3801360832004d8166801360006004d844d80136056a004d815980136008e004d8093801360fb6004d8271801360fc6004d816780136055a04268023c0b34008f089b0023c1114008f05a50023c179c008f03c30023c2314008f06430023c230c0b1d000f81d88003e076a000f86478003e0776000f801e8003e0b16000f81e38003e088a000f82d28003e079e000f81878003e000a000f81e28003e0002000f80018003e0796000f80328003e0bf2000f844d8003e0e9a000f86488003e076e000f81d98003e0bca000f83608003e0bce000f82f18003e0082000f830c8003e0092000f81f18003e008e000f82c68003e0096000f85498003e01a6000f806a8003e0b7e000f84628003e1976000f81908003e0fb6000f855c8003e17e6000f81808003e0b8a000f84118003e0ff2000f841d8003e10b6000f81ee8003e0f76000f8007817020097089b0025c0f2c009703c70025c04fc009701410025c1d7400970a9f0025c103c009708810025c0c040a0d0049808e828a2008f082f0023c0004008f00030023c17e4008f03cb0023c1114008f05a50023c0f3c008f00410023c1864008f03c70023c0c3c008f089b0023c0f34008f03c90023c011c009303c30024c231400930a2d0024c0d4c009300450024c20cc009302570024c0a14009303850024c093c00930bf30024c17ec009307e10024c0384009308270024c0b44009304e10024c19540093013f0024c163c009305070024c0c1c1191004784178011e07960047830c8011e1136004781e48011e0bce004782228011e024e004783ed8011e0f8a004782718011e0eba0047808d8011e0d1a004782c78011e04f206548022c20bc008b03c70022c1114008b05a50022c0f3c008b030f0022c1b4c008b00010022c000c008b03cd0022c0f24008b05f90022c179c008b02dd0022c2804008b08c50022c2b4c008b0aeb0022c09e4008b015b0022c1d740d19) (ReplayFast.packedGroup 3 0xad2802fc0f1c00bf0445002fc169400bf03cf002fc0c3c00bf094f002fc1fe400bf00e7002fc195c00bf045d002fc0c1c00bf089d02fb4016e0762005b81da8016e191e005b81dd8016e0b1a005b80288016e0002005b82fc8016e0252005b84a78016e088a005b82d28016e079e005b86488016e000a005b81f38016e0dbe005b81e68016e0792005b81db8016e00b6005f802e8017e0b1e005f85748017e07c6005f808e8017e1a9e005f81c68017e01b608c4802ec046c00bb00d901c64016e0762005b81da8016e191e005b81dd8016e0b1a005b80288016e0002005b82fc8016e0252005b84a78016e088a005b82d28016e079e005b86488016e000a005b81f38016e0ff2005b81598016e076e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50031c0f9c00c706df0031c0ed400c70c8f0031c1fe400c704530031c0f2c00c703c90031c0acc00c705e70031c0edc00c702af0031c1fc400c701f30031c0d1400c700530031c2bb400c708bd0031c265c00c702c50031c2b3c00c704250031c2b84121d0061836f80186079a006181e480186078e006180008018604ae006180e38018614fe) (ReplayFast.packedGroup 1 0x31c0f3400c703530031c014400c703c70031c111400c705a50031c0f3c00c7030f0031c000400c705f90031c253c00c70c910031c0ec400c7))))
def a21 : List (Nat × Nat) := [(2,0x35897443880c004800bc05a01e), (7,0x1ac4ba21c407f03e018009003780c005a01e), (22,0x35887102e20ff07c030012006502680c005a01e), (30,0xeac70304001f40e206f02e00ec05e02d), (34,0x6b10e203fc1fa0f8072037819e0cd060019005e02d), (35,0x358997c38817007f839419a0a903e01e40e202f), (36,0x7100f207103700bc05a029), (37,0x75638196a038817107202400e206402780bc05a012), (38,0x358997c38817007f839419a0c005481e405e02d), (39,0x3ab1c0cd121c407c833010007d038818405e02d), (40,0x6b12e887101fe0f8077030012006502680c005a01e), (41,0x756381997c1fe0ee072033c16e0a903c81c40d2064), (42,0x1f20f606a83241700a9), (43,0x7030e205c410007d038819005e02d), (44,0xe203fc1f20e406a033c15209f), (45,0xd625d10e205c01fe0f8077030012004e02680c005a01e), (46,0xb802000f20710360134092030), (47,0x35887102f012c07c01c40de064030812406002d), (48,0x3880ff07c03b81c80e0067830015e09f), (49,0x1ac4ba25540e205e025811807f83f41f00ee072033c1920c005482400c204d01800b403c011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6980af813e200c703b10031c0f9c00c707f10031c0abc00c706df0031c0f3400c703cb0031c1b4400c7021105684002e0762000b81da8002e191e000b81dd8002e0bce000b80008002e0bf2000b82228002e05a6000b80078002e00a2000b82c58002e00ca000b820d8002e0b1a000b84a78002e0b4a000b81e78002e1922000b80028002e07ce000b81e68002e0566000b81db8002e07b6000b80338002e0016006381f18018e095a0063808e8018e1a9e006385a48018e071a006384628018e01c20bf28005c179c001700010005c17e4001704450005c1694001703cd0005c3244001703b10005c0014001703e70005c0b4c001703b50005c323c001703bb0005c01440017058b0005c003c001700650005c106c0017058d0005c0f6c001700670005c253c001703cf0005c0f24001700530005c018c0017038d0005c2fcc001700e100054019e024e006780908019e07860067859480f5a001703bb0005c179c001700010005c17e4001704450005c106c0017058d0005c018c001703c90005c1694001703cf0005c0b4c001700530005c0f1c0017030f0005c253c001703cd0005c0f2c001705bf0005c2314001701270005c2b540017058f0005c2b2c001703370005c2b64001701a50005c31bc001705210005c002c00cf068d0033c051400cf0a550033c2a0400cf01590033c0274091500658000801960bf2006584a780196088a006582d280196079e00658648801960762006580028019607ce006581da80196191e006581dd801960566006582f380196076e006581668019606320065808c8019606060065809280196071a00658284801960b1a006580328019e07c6006782568019e1692006785f98019e1942006780708019e14f2006785ba8231200cb0c910032c0ec400cb00050032c0f9c00cb03b50032c323c00cb00010032c17e400cb00630032c2fcc00cb00df0032c163c00cb00650033c03840b7d00658031801960fe2006580f980196078e00658222801960b4a006581e780196061e00658000801960bf2006584a7801960dbe006581e6801960792006582f38019604a60065856580196066e0065856c80196034a006586378019614960065832e801960502006580ac80196118e04a08031c1fc400c701f30031c1b7c00c703cd0031c0f2c00c7084f0031c084415ed005180078014605be00518169801460002005182fc80146129e00518222801460b4a005181e7801461922005181d880146000a005181f3801460dbe005181da80146191e005181dd801460ff2005181e6801460792005181e3801460566005182f380146076e005180288018e0836006382c68018e00b60063809d8018e027a0063809f8018e02c2006383e28018e0786006384628018e14720063802f8018e0b1e006380318019615d2006581f1801960e1e0065844e8282a00c70c910031c0ec400c700050031c0f9c00c707f90031c000400c705f90031c018400c70bf30031c328400c700630032c1bfc18d5) (ReplayFast.packedGroup 0 0x1a6058e))
def a22 : List (Nat × Nat) := [(5,0x358974438817007c039018009003780c005a01e), (40,0x1ac4ba21c407c030012006f02680c005a01e), (49,0x6362e887101fe0ee06782a413e02e), (50,0xd625d10e205c01fe0f8077033418009003280c005a01e), (51,0x1daceac72d077033c19a0bb05781c40da02d), (52,0x5e41ba08003081600a0020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1753 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1753 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1753 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1753 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1753 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1753 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1753 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1753 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1753 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1753 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1753 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1753 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1753 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1753 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1753 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1753 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1753 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1753 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1753 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1753 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1753 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1753 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1753 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1753 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1753 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1753 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1753 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1753 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1753 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1753 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1753 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1753 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1753 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1753 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1753 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1753 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1753 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1753 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1753 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1753 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1753 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1753 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1753 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1753 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1753 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1753 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1753 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1753 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1753 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1753 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1753 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1753 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1753 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1753 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1753 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1753 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1753 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1753 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1753 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1753 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1753 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1753 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1753 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1753 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1753 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1753 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1753 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1753 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1753 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1753 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1753 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1753 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1753 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1753 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1753 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1753 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1753 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1753 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1753 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1753 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1753 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1753 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1753 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1753 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1753 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1753 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1753 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1753 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1753 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1753 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1753 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1753 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1753 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1753 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1753 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1753 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1753 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1753 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1753 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1753 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1753 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1753 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1753 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1753 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1753 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1753 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1753 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1753 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1753 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1753 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1753 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1753 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1753 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1753 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1753 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1753 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1753 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1753 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1753 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1753 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1753 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1753 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1753 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1753 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1753 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1753 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1753 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1753 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1753 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1753 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1753 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1753 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1753 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1753 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1753 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1753 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1753 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1753 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1753 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1753 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1753 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1753 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1753 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1753 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1753 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1753 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 14, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1753 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9358) : outRef i%2≠0 → outRef i/2<1753 ∧ newAt (outRef i/2)=i := by
  by_cases he0_73 : i<4672
  · by_cases he0_36 : i<2304
    · by_cases he0_18 : i<1152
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
        · by_cases he9_13 : i<832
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
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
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
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
          · by_cases he22_24 : i<1536
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · by_cases he25_26 : i<1664
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
        · by_cases he27_31 : i<1984
          · by_cases he27_29 : i<1856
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
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · by_cases he34_35 : i<2240
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
    · by_cases he36_54 : i<3456
      · by_cases he36_45 : i<2880
        · by_cases he36_40 : i<2560
          · by_cases he36_38 : i<2432
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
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
          · by_cases he40_42 : i<2688
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · by_cases he43_44 : i<2816
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
        · by_cases he45_49 : i<3136
          · by_cases he45_47 : i<3008
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
          · by_cases he49_51 : i<3264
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
      · by_cases he54_63 : i<4032
        · by_cases he54_58 : i<3712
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
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
          · by_cases he58_60 : i<3840
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · by_cases he61_62 : i<3968
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
        · by_cases he63_68 : i<4352
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
          · by_cases he68_70 : i<4480
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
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
  · by_cases he73_110 : i<7040
    · by_cases he73_91 : i<5824
      · by_cases he73_82 : i<5248
        · by_cases he73_77 : i<4928
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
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
              · by_cases he80_81 : i<5184
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
        · by_cases he82_86 : i<5504
          · by_cases he82_84 : i<5376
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
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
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
      · by_cases he91_100 : i<6400
        · by_cases he91_95 : i<6080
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
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases he97_98 : i<6272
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
        · by_cases he100_105 : i<6720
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
    · by_cases he110_128 : i<8192
      · by_cases he110_119 : i<7616
        · by_cases he110_114 : i<7296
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
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
          · by_cases he114_116 : i<7424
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
        · by_cases he119_123 : i<7872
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
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
          · by_cases he123_125 : i<8000
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · by_cases he126_127 : i<8128
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
      · by_cases he128_137 : i<8768
        · by_cases he128_132 : i<8448
          · by_cases he128_130 : i<8320
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · by_cases he135_136 : i<8704
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
        · by_cases he137_142 : i<9088
          · by_cases he137_139 : i<8896
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9358 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9358 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9358 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9358 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9358 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9358 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9358 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9358 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9358 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9358 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9358 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9358 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9358 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9358 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9358 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9358 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9358 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9358 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9358 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9358 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9358 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9358 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9358 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9358 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9358 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9358 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9358 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 25, newAt (1728+i.val)<9358 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1753) : newAt i<9358 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
