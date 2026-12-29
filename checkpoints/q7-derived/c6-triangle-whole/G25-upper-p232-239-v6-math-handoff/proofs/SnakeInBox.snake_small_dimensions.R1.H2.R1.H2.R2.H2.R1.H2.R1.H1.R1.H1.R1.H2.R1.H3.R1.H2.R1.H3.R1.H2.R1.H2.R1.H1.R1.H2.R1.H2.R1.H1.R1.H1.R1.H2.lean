import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x6e9db9711f5bc46ee5bb16e99b9638242e1381ce046ee1bb06e95b9534201b233fc62d23c058a2a285f92331baf6e51ba36e4c366276c2cc2765b92068880006807fd0964473097835a11ec18906202a70a9447511bc1860a84369042835f0d781080a6029309b826509901060410178 else (if page < 2 then 0x3aaceb73ad8de73780ddf4c90de33789be66f6dbd36efdbaa6e7525f4984bd92f192264ac4ae82bbcaf44a9499d265899526611b96fbc7261c5471446dc7181c5d1f21c687194841bda11a9bd147282e74099bd86f1dbb32788e0e2781bd76f19bbb6ea080e342c80b6f39bc56ee9bb2 else 0x5c6993966e971e651d99263c987d60cd80f5a7980b5de977f55397025a7d5e959395e056c55a8535d2fd4c112ff4c1d3836f7dbd66f35bc36eddbae6e852c76f79bd56f31bb66eb50ec4aa104f41750616fd9bdc6f51bca6f01bb56ead26449993433cccf463cd0f483cd4f493d14f47)) else (if page < 4 then 0x4cb130e4b252ba4ad12aa4a0d269474cfbf3d34ebc3850de93448cd33194bdd2be09ea26848161ee4729121837109d01486b3dad56b61a7b69f9a3568e5a346cd5b37669d9ab6c91b756c31b08627db226c81b026c11afd6c01b2f48258c85ff50ff5db506341919f85c919585c55998 else (if page < 5 then 0x14e453714d853314c853114b452c145c512143450c142c5091418505141050313f04fb13e84f813dc4f613d04ed13a84e5137c4dc13684d913604d713444ce132c4c4130c4c112ac4aa12a44a8129c4a612944a3127c49d12244884f793d74f3d3b74e7d39b4e2935e4d613514d21340 else 0x22d08b222c48af22b88ad22b08aa22a48a722988a5228c8a2228089f2274897225889321ec87a21e087721d887121c086f21b486c21ac864218885f21708572158855215085221248472114843210883d20f082c1d747591d5c7531d147441d0854e153454c1528546151454114f853c))) else (if page < 9 then (if page < 7 then 0x3890e1e35bcd68359cd663590d633584d5d3568d583548d5034d8d33348cd213478c7d31e0b642d7cb5d2d64b562d4cb522d38b4d2d20b412c70b1a2c64b182c58b152c34b0c2c28b092c20b072c08a632988a5b2968a5728d8a3528c8a2928a0a262890a1c286ca1a2864a1828308b8 else (if page < 8 then 0x1ec8ccb04eccca04e8cc931f0c7731d47b004987ad1d0073f060017770ddc3470c1c274e8936b4da13664d952e64b8d2e24b812d94b612d74b5520848111e247851dd476d1a93bdcef23b94e573958e55394ce523944e503934e4c3928e48391ce453910e423900e3f38f8e3c38ece3a else 0x4311a0f00013d54f35c2e70b5c267095c247089c217081c1f7079c1d7071c1926fc7c13c401032d5cd5f3e4cc383588ef12c0483a41ec8602104f976d11b766e359826d397636d3da5c684576463e975c63c17584c9d3984e4138d474534f4d3133a473c7664a0502225fcdca1ee0cd2)) else (if page < 11 then (if page < 10 then 0x4a758266ce557a55b566c6d9422b235831d70c505c41491a63d0008168104394c55c2a35eca7222f8834061001c1590a96056d3a86ab8f414c58f4a3e911d83218e673ac9c283ce49be471c00d31c073c003cf053974d734be927348288bd4cc93394c811ec4e051b14ed13ac4ed5a5b else 0x49b928a1ee831c0ddccdb4b28789260c28c0a29963420564069b5a6c69943496b21b5e571945a41fc78330c818b0b75b1d32e079b0c6518441f514910dc00430d8c340cf907841e435645003f63e64f9b11241e10be02121dc420b1e2c3170749a4669d59a25aada526939a945e4823d) else (if page < 12 then 0x154483b0c68e2808412f80c7c25066814f22f4d278093d7d61da072e1d200143250c8c70bc73540a83094c4caba158583001f526a5d08c92339c7694e4dc3249bd2794a818e9266c7c70fdd14649c12ce4bed3223978d7446c920b47b51ee397cd754830f0746ccd2808942240b149b1 else 0x12b884d21388ab29b08352c44f024dbcd6b35c972d5fa589c6b08c9643f43f21e843f90c9024a04342b840f04061174e661064568373c12132f533507702260455733233913b32a041b3d08da60b082d84df412e33ad314110c3461f7025370acc931da81fd0f2cc450b58d7c343424e)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x1df1a640cac347066899c6c8d39904500d91ea844d10c40853ce931c3cfcf4b271c9462a44def2a48d9f09847bc04382fb0f6413632e815a1b641bf15c45de36bc3290878a88469d2074b30ca30cb02c341550701e0812f53c588e68b4d6a2f3cdec337824004e53c7658937413204e0 else (if page < 15 then 0x22c0866393da221cf81d72bb4de526142111e392cd1b0d67a62d43360cd05ca6b44c99230137f6d41ac562ddb6f4c40ac157393c35d4c2814628c3104881cf2c791e4154881b2da4e5a2d68d6522fd26d22e52ed2db5a2e29ccc7331d0afb2be935b626059136a8f954e5475530a9317 else 0x195c2442a4ccec37a90d3059c29e23801633c5434808849ab0ca0b95269cca50ea0b982d6c6de1f2867004a049926696333acc8f40ab890036cce6f17f12dd4ecdaca4da536a2d98b6029952dc2c412e101c805702acf2d05581b736d989d6c857de4d9c03e020cd714ba4e5b2818898)) else (if page < 17 then 0x5e193624e3138b6285b496cf5b703128120063596d3f55c352665770282476b3779705324066e4ec478137dda231bfd12365a52ea12c4d2d6530d2e339536d0f4183d3c50ce91bbda68142079507f00250bcc9844df937c34f136c4ea969a1db021870a44871178c39114c3850e70394 else (if page < 18 then 0x4f092ee4b58ab569803c92f409f828286a76b6416d1038d69348134265044fd4bc9ac334f4d2528081537058c414dd8d353bf0e270b281944c0801960d537700c800741d41615cb16113cec54f5e2931e18f1ac05c6cd2f6e3db8c6b5da8b310db8b12c9b6e60f1834004c0186cf9b2c else 0x874ef9373485109e806449881342ea13a162d905669a976f06657d566b595c2d948b7396054229a92f64ead3c637392e422ed39415713614cf9360331035039191d642012eb6a95380677907441f047427ac1be36d13c04efc2454e58cb234f85c90ce483918bc498324455024d93c5))) else (if page < 22 then (if page < 20 then 0x4c0d8385f0da2f37557510ea46f000b807b31105886cc9c18706937b0430586161c8bc2db137a12b45472ab41aa189c6c50d487da09f4008116c14e0bb15804e489cb39ccf193c209c8008537903a49ad5a08cd900f4d2c064011b66a98f307a0c5b3e68acc628061e4b959ce0c448cd else (if page < 21 then 0x1b58db007b46e04c18e951bd058f23dc2132a1496d6a9c63b2484f731640597163041c360cf211c48f5c33542b315a5890329c242686d147132495f23e457c180d35f4afd99d2ed8bb5562425f2eb055952788d413b9b1e34647273628af25e2462e23ed04b1b246c75bed7256db5839 else 0x19e06663cf86f515612a418503322f984ca2af09081e2047a058861a18dce94238c8e21ead27b3e78aa017c0ad22dc4ace065c15e0ce816525e830b071058b2e286c64bf0fa116d12060e2ca5f29c027f1bb8f231158e7903f457b2ae4a8908a80474120e6c0564306164c8f623d4a9b)) else (if page < 24 then (if page < 23 then 0x5f302841604dad5f506153d3058e16d856b1e483fa024c63607c41fa17e864410e009f4c306cd62498b062b58962eb58ab5f01891218d8af19b43f1235c8e125bc9402e1827b07c86131928092096c39618d582d1a747743c485b816dc320180456a0e4c77660ace9609d830719e4e61 else 0x4e2439b525c61d07581172b40015061c5f21f785f10bbcad116c88dc258152316c08ed366c331237c8da258404123c52de379039a58ec38617743b023acdac2a0947c16086761bec79f668d3dc195841e2b3ca9a3988ad824148c627148d82e90acd258cd8c1cb4e6a3d10e7739c48d9) else (if page < 25 then 0x147453f392d3873580e493bbc5014bc568529dc49b319ca593638d8912e987619a53a32dbc5e717605e8369c5fb0258a9418346342e6451336a04f23770e1f15d4e7015e4507134055436344fe133c4de2f89b30183846e1388c4e2e2cc4614706db6ac580660802ed641820216f03b6 else 0x70e08a8)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x6cd047311607cc0c85b346cd0b1236e16ab6a41b344471b346cd07d76cd1b346cd04ca6cd1b3411a8b026cd122020fdb346cd129e29457b66cd1b346cd04bc0bb9b3433d82e06cd1b34115ca8e6cd04a41ff4adf0548a52141049200004a71310858224c7c714393081244490294ca44 else (if page < 2 then 0x1f55b340c81b346cd1b346cd1b341455b34017410d6cd1b340b79b346cd1b342b384d528adb346cd0c576cd1b346cd1b346cd0a2413ddb346cd1b346cd1b346cd1b346cd1b34347049a14f5b344c0883e1fe1b346cd0b0d6cd08666cd18ba346c7de6cd1b34123db34125db346cd1b34 else 0x6cd1b346cd0d18150db346cd04c36cd1b346cd1b34486db345699b342795b3420000f76cd1b346cd1b3449ddb346cd1b346cd1b3415cdb346cd1b3417646c32109b342c408045bd84e46cd1b341f6db346cd0cd66cd07cd5bddb346cd1b341f9db346cd1b346cd1b346cd1b3446907da)) else (if page < 4 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b341529b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else (if page < 5 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd02036cd1b346cd1b346cd1b34))) else (if page < 9 then (if page < 7 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd0544 else (if page < 8 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b3410adb346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34)) else (if page < 11 then (if page < 10 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b341509b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34) else (if page < 12 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd04636cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b3422fdb346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else (if page < 15 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34)) else (if page < 17 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else (if page < 18 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34))) else (if page < 22 then (if page < 20 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else (if page < 21 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34)) else (if page < 24 then (if page < 23 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34) else (if page < 25 then 0x6cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b346cd1b34 else 0x1b346cd1b34)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x12f08ccbc223bc05e027007cb42532d08fcb423b2d08ccb4223ac07602f015f602f015802f580ec05a02bec05e02d015ca423f2908eca423329088e701b80bc04fb80bc04e007dc05e029013e101080740238404201d00cc201d00c80470808403e01d8403e01d008c201f00e80663e11d8f84463a1198e8446100e806c01b6c07601d00df601d00d802fb00f807403719088ee01f00b801eb80dc032017dc032017003ee01f00c805e8804401a009a2021008803e8804401e009a20110078036780bc03e00f9e02f007801ef00f803c00f3c05e00f005de01f007802e780bc02200fbc03e011007de011007801ef008803c0173405a01d006da01d00680166807402200db403a011006f402200d002da01d006802fa011006802e480a4032009920190088026900c804401348064012005c8044012005c8044012007,0x9e109cb09b509870971095b0945092f091908eb08be08900863084d08370821080b07dd07b007830755072706fa06cc069f0672065c06460630061a05ed05bf05920565054f052204f404c7049a046c043e041003e203b403860359032b02fe02d002a302760249021b01ee01c001930167013a010e00e000b200850058002c0000) else (if page < 2 then (0x3881b409a02dfa06d03580b7881b40d602df207103480a7c81a40ca029e206903280a7c81c40d2065f206903380a7881a40ce029b084eec212fb084b6c211fb08466c2111c205d02c8146040c205f028ff030817c03f840be04f00fff030817c09ffc0c205f02de102e813403b840ba05500ee102e816c03b020790308167c81840b2019f205902a8067081640aa019f205902b8067081640ae049a8852f881840a2011e2051024804708144092011e206102881278814409a011c20510268047881840a204de205102780470814409e011e2061028813e9e12fa703380dc05e028013c08c00ea684b6e814409a04bd604d025802ff80fc0760379d84be761299d8476ec0f603b00ddd81ec07602bbb01d80ac03737097cdc2533708fcdc2336e07701b805edc0ee037013db80dc04e0179784b65e12997847e5e11d,0x9de09b009820954092608f808ca089c086e0840082a081407fe07e807d207bc078e075f0731070306d506a70679064b061d05ee05c0059205640536050804f204c404960468043a040c03de03b0038203540326031002ac02960268023a020c01f601e001ca019b016c013d0127011100fb00e500b6008700580042002c00160000) else (0xc105882b4123820b105682a7c41820b1057e082c415e091c105882bc153820b105782b7b41620ad052f0830414209fc1050827c13bbe0a104f826e8413e09b047dd827c13a09bd9050826412fae0b704f825edc13e097043e082c4142091cf057827c11f9e09f047822f3415a09d046e682b411a08bc9054826411392099048822724152089042c081e40e20618103e81e40c30207f0388186040fe079030c081fc0f2071bf84befe12dbf84a6fe11fbf8476fe119bf8446040fe07b02fdf425f7d096df42537d08edf4233fc0f605b01dc081e40ea059f207702b80dfc81dc0ce037fe07903b80dee2161b884bee212db884a6e211fb88476e21198103881a40a3020710378147881bc0da069de06702780bff81bc0ce02fde06b02780bff81bc0d602fe206f02780bff81c40de02fe206f03380bf881bc0d602f,0x9d809a9097a094b091c08ed08be088f08600831080207d307a407750746071706e806b9068a065b062c05fd05ce059f05700541051204e304b4049e04880472045c04460430041a03eb03d503bf03a90393037d034f032002f202c402960280026a0254023e0228021201fc01cd019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x3940cbc2061df02fee81776c0b7b2059d502ae881472c09762031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d89004c28016020fd0708306020fd07c8306020ff07e8307f41f60eb05dff83f41f60bbff07b835c16ffe0f707382dfe41ee0d705bff83bc1ce0cfff07883bc19ffa0ed06682b7f41da0e5056f883b41ca0cdfd07883b41cbf20f10748327c41d20e5064ff837c19e09ffd070837419bfa0dd06d8337e41b20d5064fc83641ae0c9e10688334193e20d10678327fc1de0df067f703781a00cf065023809d0106082c4143f40be05e02ec1640aa04d7d82ec15603bf605f02e016e0b2053025bdc16e09701bfb82dc14e0378083c41820b1f106082c4123e20c105882a7041620a9048f883041620ad,0x962094d09380923090e08f908e408cf08ba08a50890087b08660851083c0827081207fd07e807d307be07a90794077f076a07550740072b071606e606b606860657062805f905ca059b056c053d050e04df04b004810452042303f403c5039603670338030902da02ab0255022501cf01a0014a011b00ec00bc008d005e002f0000) else (if page < 5 then (0x7e033812007c0270043c019c0900380138021c00ce048018009c010f806602400f004c0087803301200700260043801980900300130021e00c804801c0090010e006402400c00480087e02b812007c01700438015c09003000b8021fc0ac04801f8058010fc05602400f802c0087c02b01200780160043c015809003800b0021c00ac0480180058010ce056024009c02c0086602b012004c01600432015809002400b0021fc0a804801f8050010fc05402400f80280087c02a01200780140043c015009003800a0021c00a80480180050010ce054024009c0280086402a01200480140042b015009001600a0021f809003e008c02150090014008c021fc09e04801f803c010f804f02400f001e00878027812007000f00438013c09003000780219c09e048013803c010cc04f024009801e00856027812002c00f0042a013c09001400780213c0900118078021f809c04801f0038010f804e02400f001c00878027012007000e0043f813009003f0060021f809804801f0030010f804c02400f00180084c02400e601800878026012007000c00438013009003000600219c0980480138030010c804c024009001800856026012002c00c0042a0130090014006002150090014004c0213c09000f004c02101040ff81fff40fbf2079f703bfa81d7c40e3de06fed036f581afa40d3ce067,0xf830f3a0ef10ea80e5f0e160dcd0d840d3b0cf20ca90c600c170bce0b850b3c0af30aaa0a610a1809cf0986093d08f408ab0862081907dd07a10758070f06c6067d063405eb05a20559051d04d4048b044203f903b00367032b02e202990250020701be0175013900fd00e700d200bd00a80093007e00690054003f002a00150000) else (0x7e03e013007c03c0063f013007c0398063e01300780398063f81e009803f01c0031f80f004c01f00e0018f807802600f007000c7802600e607000c7f038013007e0300063f01c009803e0180031f00e004c01e00c0018e004c01cc0c0018f007002600e006000c7f033813007e0270063f019c09803e0138031e00ce04c01c009c018e006702600c004e00c7f033013007e0260063f819009803f0120031f80c804c01f0090018e006402600c004800c7e02b813007c0170063e015c09803c00b80315c09803980b8031e00ae04c01c005c018e005702600c002e00c7f02b013007e0160063f015809803e00b0031f00ac04c01e0058018f005602600e002c00c7002b013006001600633815809802700b0031f80a804c01f0050018f805402600f002800c7002a013006001400632015009802400a0031580a804c00b0050018fc04c01f0046018f804c01e0046018f004c01c0046018ac04c00b0046018fe04f02600fc01e00c7c027813007800f0063c013c09803800780319809e04c013003c018c804f026009001e00c56027813002c00f0062a013c0980140078031f809c04c01f0038018f005601c0058013f005401c0050013ac05400b0050013f804f01e003c013fc04c01f0030013f804c01e0030013ac04c00b0030013fe07e02400fc07c0087f03e012007e03c0043f01f009003e01e0021f809003e01cc021fc0f004801f80e0010fc07802400f80700087f038012007e0300043e01c009003c0180021e00e004801c00c0010,0x1163111a10de10a2105910100fc70f8b0f420ef90eb00e740e2b0de20d990d500d070cbe0c750c2c0be30b9a0b510b150acc0a830a3a09f109a8095f091608cd0884083b07f207a90760072406e806ac0670062705de0595054c050304ba0471042803ec03b00374033802fc02c00284023b01f201a9016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0x1f80ae05601f005c02ce005702b00c002e0167f03e015007e03c00a3f81e00a803f01c0051f80f005401f00e0028f807802a00f00700147f038015007e03000a3f01c00a803e0180051f00e005401e00c0028f007002a00e006001470033815006002700a3e01980a803c0130051e00c805401c0090028e006402a00c00480147c02b815007801700a38015c0a803000b8051fc0ac05401f8058028f805602a00f002c0147002b015006001600a3c0158070016008eb015002c014008ff81f009e03f01e003dfc0f004f01f80e001ef807802780f007000f7f038013c07e030007be01c009e03c018003dc009e039818003de00e004f01c00c001ef006702780e004e00f70033813c060027007bc019809e038013003de00c804f01c009001efe05602780fc02c00f7c02b013c078016007ab013c073016007bc015809e03800b003d980ac04f013005801ec8056027809002c00f7c02a013c078014007aa013c073014007b8015009e03000a003d9c0a804f013805001ecc054027809802800f6402a013c048014007ab015009e01600a003df80f004e01f00e001cf807802700f007000e7e038013807c0300073e01c009c03c0180039e00e004e01c00c001cfc05702700f802e00e7c02b813807801700738015c09c03000b8039f80ac04e01f005801cf805602700f002c00e7802b013807001600738015809c03000b0039f80a804e01f005001cf805402700f002800e5402700e602800e7802a013807001400738015009c03000a00395009c014008c039fc0fc04c01f80f8018,0x11e5119c1153110a10c11078102f0fe60f9d0f540f0b0ec20e790e300de70d9e0d550d0c0cc30c7a0c3e0c020bb90b700b270ade0a950a590a1009c7097e093508ec08a3085a081e07d5078c074306fa06be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01e5019c0153011700ce008500490000) else (if page < 8 then (0x2500ae50168096d0128017280a404b4809400b680a404b5808e7011ca023aa01d00af402a005e806402b7009d40271c012007f004801fb51d5fa01cb78b1c0f611abff81f80f803f01f00f1fc0fc07801f80f8070fe07c03c00fc0780387e03e01e007c03c01c3f01e007c03981c3f81f80e003f01f00c1fc0f807001f80f0060fc07c03800f80780307e03800f80730307f03c01c007e0380183f01e00e003e01c00c1f00f007001e00e0060f007001cc0e0060f807803380f00700277e038019c07c030013bf01e00cc03e01c0099f00f006601e00e004cf807003300f00600267803801980700300133f01e00c803e01c0091f80f005701f00e002efc07002b80f80600177e033815c07c02700bbf81f00ac03f01e0059f80f805601f00f002cf805601e00e602cfe07802b00fc0700167e03c015807c03800b3e01e00ac03c01c0059e00ac03981c0059fc0e005601f80c002cfc07002b00f80600167c038015807803000b38015807303000b3c01c00ac0380180059f80ce05601f009c02cf806702b00f004e01670033815806002700b3f01980ac03e0130059f00cc05601e009802cf006602b00e004c01670033015806002600b3f81900ac03f0120059f00c805601e009002c,0xe4e0e3b0e1a0dfa0dd90db90d990d860d730d600d3f0d200d010cef0cdd0cbc0c9e0c860c6e0c560c3e0bf50bac0b630b1a0ade0a950a4c0a0309c7097e093508ec08b00867081e07d5078c074306fa06b10668061f05d6058d0544050804bf0476042d03f103a8035f031602da0291024801ff01b6016d012400db009200490000) else (0x38803ae202db88036ed60fe03f76b07e01f38a1bb7811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315fe7407a01f00f007602a00d58410007903b016004001900b5c0100071036018409e030017e0804401e009002c0418209e03f01f00c001e80830415007c03c01800517003c81c40dc06803081400616004001840bc05c0280082020c105401f80f80600144041820ae03f01f00c002ec105882780e002c014007b0416209e04c00b005001e00c5e00f207603a01c40b0038c1054028413e0600140063c01900c105081c009001e00c5c010007103601a00a0030fd07a8357f41ea0e5fd07c83d7bc1d60abf706c835f741aa095db06be082f4177820b905bfa8257d414b4a095e5054829754132095f2075032fd03c81d7d81cfa81cf781ac097ec0de06bde06d035ef034819fd816c097cc0275c0abe4072037e406e019e406e029ea015ea025,0xabe0aa80a920a7c0a570a320a1a0a0209ea09d209ba09a2098a0972095a0942092a091208fa08a3083f07db079f074806f1068d063605df0588053204cf0478042203bf036803460324030202e002be029c028702650243022e0219020401e201c0019f017e016a01560135011400f300d200b1009d008900680048002800140000))) else (if page < 11 then (if page < 10 then (0xbc02000f20760340163801ba0da06a03301390007883b81d80e80686c02e013209604a02234014009104702301117c0a004f826812c08e8003f41f40ec06e4600ea0580100064011c4030815403e01d00cc7007601f00e8064019d00e077804001e40e807103380def008003c81c40ce05801bda00f007003481980c8048e806ed03881bc0c802faa802f00f803c009c4059cb807c03701800bc05402900774037681a80cc064e046b19701b807c03701800bc054029b4c09c00e5a604c0062d4027013001c00c4b807c03701800bc05400e003d54005001800918030812407001900a00463806102a80ec03e01daa8085005001bb5840418207c03c7101820bfeac70303881bc0c802feac70303501980c9d58e2e0e503881bc05f7004001d40e206e03280c2b807c03001740b40540264b80dc03e01800bc0472c038819407602f016f5638183900e206d03300b7761abfa01c5c0de04f017c001fc0f407603700f807803b015006a9406a02d013809804be406a033019004401200500180096903901a80cc0640115740e405a02b01500250901100480140060026362fc82b805d7e8ba20ac0165fa2e882a0051c08dda0e00306da35783581a805602a6b0343833809d6a0afe09800c74038a83a81cc06a03372c38b83980cdc58dda0e40326b03438330099d58e820f003868832e8320091da41fc0f803f01e3b483f01f007c03c76b07c01e3880ba,0x1058100e0fc50f7b0f320ee90ea00e630e190dcf0d850d6d0d160cbf0c680c1c0bdd0bc70b630b240b0c0aa80a830a5e0a1f09bb0989093208e808b608770854080807c9077d072606cf0685063b05e205ca058b050e04c40455040b03c103770345031302e102af0263023101ff01b30181014f011d00eb00b9007a003b00160000) else (0xe046af02d01580a9c08d860d502d015a3005801b808003a01900b47007802000e806803200c8f00f806e01f00d006402200e9401c40ca03801800a404df00e003c01a80cc06403047009a03c0100074034014bc01fc0f207102480dc0332f02500a803400e006002e3a04a015006801c00c005c001f20f406c03241537804001e40e606801c7283341780ad0550232000fd07d03e419a0bb8003fc1fa0f406682effc1fa0ee06f03041772c01d80bc05a0290067e83e41d00d8060ff03f01f60ea06d6d027813809b0456a02701300950425e010007903b01c40ca0388c01840ae03701000640296004001840b80570280082300370100064028011003cb80dc03e01800bc04c00b8003f41e20ee074033c19b2c03881b007602f01680923807b02d80f004001d00a4700fa061010007402800ca801c00c005102701300917804001e40ec07402c00e2fc08003f81e80ec06e01f4b80dc03e01800bc04c00e84012005001800480180096004001840bc0580280082c008003081700b00500104b007803001680a804800cbc01e40ec07403401600717804001e40e806802c00e29806c02e014009a04a0065f810007f03b01b80bc03e8f017807c02000f806801d7004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc05400e88014006002000880380111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111c02e00f004001d00d00523805c01e008003a0140064400a003001000440180088003e41ec0f406482e2000fd07a03b01b80bb8003f41e80dc06682b7c01620ae05602a01210007c83d81e80e805c4001f20f607a03601710007e83e81e80ec05e7003641ac0d406402625006801800a404c008,0x145c141d13de1387133012cc1275121f11c81171111a10c31079102f0fe60f9c0f520f090ebf0e830e470e0b0dcf0d780d210cca0c730c1c0bc50b6e0b170ac00a690a1209bb0964090d08b6085f080807b1075a070306ac065505fe05a7055004f904a2044b03f4039d034602ef0298024e020401ba0171012700dd0093004a0000)) else (if page < 12 then (0x2bf0240021c00c105402840c002800f0063a00f007003201800b405402400a00331a030416202e0167100fe05701300800320140046b107001838811901800b404802000e80640195500520110050027e41ca0cd06482b7341920ad04c8217811abc0fe05f02a007f811abc0fe06102f8152aa006402200a004f102000f906482a4133550027c80c005f02d01580a804e00f004a3005801c0080032013e8007202d01580a80120050018009d00dda023ed405a02b0150047cf8ddbe00e406002d01640ac054024004afc08003f81b80d605e01d80deaa04400a004901800bc04001100676a35781a80cc064b002000fe06102d816004001d8c01600920380100064028011d506682ec14009f04ed54017804401e004d5e0e003001680ac054cd05d828013e09d04a76a357808e5c04f01f00ec06002f016809b811abc027c08d5e073ed4703d6205a02b01535881fc0c205f02a70235781e40c205a02cff83f41aa0c105d82dc149c08d5e07902d01640331e02f00f807602000f807402d1e03f818407c02000f806801d7e04001fc0e605e01f6ec02d01580a9d001c006a03301900c1c501c0060e280e40325d305600b2e982a005197c190048d120ce02768906601335703300997e015802cbf00a80146ae067013b1a02b805da18190048ba20ac05400b0051bb023006102d00dc04001900470235784600c205a01b8080032008e200c005e029010007c03200b8f01840ae03e01b808003e01a,0x10da10b510520fd60f970f330f0e0e9d0e5e0e220de60d9a0d4e0d0f0cc50cad0c3e0bf40b810b5c0b1d0b050a960a3209bf0980091c08b8086f083007e4079b0776071206ed06c806b0067e063f05f3059d055104ed0489043f040d03c1039c03770352032d030802e302be02990274024f022a020501e001a1013b00c800640000) else (0xba4098048006002155413c09800f0062e9027813001e00c55507002600c0018afe0fc04e01f003974813809800e0062d382a013c02800f55507e02b80f802ee7e0fc07801f00e1d041e00a803800a2aa83f815007e0147101fe0fd0608247880fd0708304133c4078838418209fff07e839419a0c1e0602380030417609101dcb823c0b703700dc06002f010007c03400ee806801e00e00640300148098048014f403e01e00ec06002f015009803400ef403e01d80c005a02a010007403400cbc04a010007903b01a00600290045001e00c004001d00d004401c0059700f8076030017809802200bbf01fc0f2071037017807c0378f017807c03b010007c03a00e9701c40d603e01d80c005e00e8003c81c40dc06501d80bc05b2e03700dc06002f014807c01d0006102c013407801d00a0046f008003e81e40ce037014ca007003001480980220059601c40d603b01800b4049cf8e2a06a0336e02800f806002f013008002200e0044600c205501c00800320088c00e004001900b004400bc407c8246aa071006002f016807c03a019e046af0e205f810007f03701780a803ee202000fe07103380bc052024e202000fe06e02f00c005e02a00f803ba01bb40fe06f03200bfa01bb438808003f81c40c805e01680a63803b016808003a019005cb0076030016809003a00bd620f00384a023803c01c00c005202601000740340059701c40d603e01d80c005e026d6206a03301925c07103700f806e02f014803b701b007c03001780b405402600671010007f03d01c40ce03e014805aaa00a403200a004f57358eb1011eb1009d54088014006002f0100074022008f806002f015009804001f00d005801dc403f81f4041e80b803e01d80b404001d005cb80e206e01f00dc05e02a014e362e882b8150037013d540138034014009,0x14dc149d145e141f13e013a11362132312e412a51266122711ea11ad11701134111c10df10540fd80f5c0ee00e6f0e000d9c0d380cd40c700c0d0ba90b460aef0a980a410a0f0993093c08e508c2085c07dc077806fa06ae062e05d70580055b04d0046c043a03d6036702f602b7029f0287026f01fc0181015100ef008b003f0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x23005802480a404001900a7f83f41e80dc06082ee3805c010007403400cdc03e01e00dc05e02d01500a40191802c00e004001900a001f5881e40b405900cc001fa0fa076038419bdac2000fa07602ec0f2075f007003001680a804001900b004400b55038811e01780ac04001f0025b82000f206501e00dc06403001480538819409e03e01d80bc05a00e9700f807603001780b404c00eaa804f017803c009d001c007103781900c002fed46af03f81c40de064d5e0fe03881bc0c802fe7c71503f81bc05f6e08003f81ac07803b01b80c005e01abc046016e08003c81a00b00370100067811abcaa81c4094818405e01f00ec001fc0e206702f00dc06002f015702357955038812f03080bc03e01daa808003881940a003c01c00b40535500a004f01d80c003a0190088027811abc23006102d00dc03a01900b70030014809804001d008803800bb807c03b01800bc05a0240070032e00f807803700f807403401900771025811c01800b404001d002f1010007f03881ac05e02d01255409400c005202600c802800d2e037013c07c03701780a402355023005801b808003200a0047100ec02f014808003e016008e102e016009e03e00f80680237607f03c81c407603701780a65e03001680a804001d00d00325e05801800a404c02000c80238811e03f815c04001f00ef803200e006a0330190091e00ce03801a80cc0640277f03800fc06a03301900c12803400dc06002f01480923805c01d808003e01d00647009a03b010007403200bbc02000fe07903a016006f7803c81d00e206102480e23005802b80dc04001900a6002d015008003a01a002fa02f01640a904c8217e41ae0cf06482dc13ff20f407383601920b7bf45a707802a00e0028e046af030817c0a801f9601f40ca03001680aa5007903280c00520269400dc05e02d01480225803001680a803a005e7e0fe07e01f80f9fa0e50668324153cfc1fc0f003f01c2e9027012001c0085d204f024003c010,0x168e163715ee15a4153514de149f145513fc1381131b129e123c11d81199114010f410a810690fec0f6e0efb0e8b0e180da50d320cbf0c510be20b730b0f0aab0a4509e1097b091708b5085207ee078a073306dd0687063105da0583052c04d5047e042703d3038a034102f802ac0260021601cc0182013800f900bd007e003f0000) else (if page < 15 then (0x5d22aa83c013007000c5550540260050018aaa0e005601800590007f83f41ea0cf05f02debf1554025600a0038018008003201400880380116004001840bc0580280077a01bb40e206a03480a6f008003c81d00c205701b80678808003c81a00b002901000640280088e013407602000f8074029abc1c006a03301900c12e03700f805e02a01300477816e0a004f826811dc407f03f01f00e00608282000c205802a814007802000e80323806102d80ec04001d00671010007903401840600290120064023fa0f907b03a01830007103701a00a003801800a404c0248e013407602000e8068033c0c1e0070e204001fe0fd06f035f880fd07c83941aa0c1e203c41820a0d621c407f83f41c3c0c0e406a0330192e902601200610108077b41620ae055822b9f84041c20c103f01f3f41da0e505e02e0164094aa811101f00f006e02f01680a802200ad106782440e004c02458010006102f01540a00209600f005e02d015004400b10038818406001d008803001155415809e016007aaa83c01980700265d00480042e9030414201e00e0062aa83f813c07e00f55507e02b00f802caaa0e004f018003d5541c00a803000a2e80260031da8b4e05a02b0152aa83f813007e00c55507f03800fc060ba009e00f4001f20f1074036019e0cd05bdd004e0072e8169c045748b52022b5209e011007ae9169c13c02200f6b006702b80fe071037f0835418209faa81c409780c005a01d00c80465c07f03580ec06e03001780a6e008003881b80ca0500186b1039c780bc03e010007c0276004001840b805802780839f01a80cc064,0x125f121311d41195113e1119109d10460ffa0f960f180ec10e750e1e0dd50d7e0d0e0cb70c390bfd0b800b290b040aba0a700a400a0109c20976093a08ee0898081807cf0778072106bd067e063f061a05ce058f0550051104d204ad046e042f03f003cb03670342031d02f802c60287023b020c01a6014200eb00d3008900320000) else (0xaa81c40b0814006002f010007c023da8d5e12803881a807002f0148023811abcaa81c40bf818405e01f00ef1023e08003f81b80bc030017809a000f2071032814007803001680aafc08003f81c40b604f01f00eeaa071025c12801780a4022006a003b0180074032011007002fe816c07c03b015008003a019aa811c01d8074034019008801b8817e09702000fe06701800bf400f006e02f01680a805200ce204740d00300148080032008fe04f01800bc05402000f806a3e03001680a804001d00d00338813603c815c07002600fc700c205501e008003a01a9401e40ce03001780a404910030813406001d008803a5c07102780dc05e02900ff802780e006a033019003d2e03f813c06e02f01480463c07f03080ec03e01d00b71025c06b01780a403e011c0052026010006402c005e1060828403c0180086af07001e40b405900cfe833415a0aa05202335783f00e206d03300b63006102480a403a0198e00ec03a019008802e3806102d80ec03a019e204b80e206b01780a78812e038819c05e02de200bc05a01f00e8047a083c01c007003073f07f03e00fc078fd07c83ac1b80c1aaa0f807801e00e1cfc1f00f003c01c3a083e013c07800f55507802780e001eaaa0f004e01c00395541e00e00380182aa82a013c02800f6af07001cc0c1d58e0655409701c40c803e01d80c005e00e0024b80e406e03200f806e03001780b402400e002756381955025c06e03200f805e02900880138803f017dd0016809402400a00371025c06e02780c005e007bc04a010007903380dc060029e203fc1c20c104fc001fa0eb06d8337f41f60f906c82ec133ac438807c03c01c2e8026006e02200b8028009e00ae04801c003e00f00255507e02a00f8028aaa0fc07001f00c15541fc0ac03f00b2e8030414201e00e5550640260090018,0x14e0146d13fa1387131612a6124211dc117a111810b2104e0fec0f880f260ec20e6b0e140dbd0d660d0f0cb90c620c0b0bb40b600b170acb0a820a3609ec09a20958090e08c4087a083b07fc07c007810742070306c406850646060705d5053b04a3041603f303a7035002ec02af0272022901ea0191013b00fc00bd007e003f0000))) else (if page < 17 then (0x1be0dd06a025fa0840418207e03901c3ab81cbb51d040e5fe0df06a027ff41c20dd06b6d03581a9d40e607276b0e203f41f60f906c03040412801b80c005202600880178807601c009804001f00d004400ff20ea07482a788033ed073fed45a703081680b2019e203a41ce0c104b5d00e2033018201e00e6ec009f4007001e40d406903000a7880c10508247880ff07e83040472e01f00c005e02300f8047b5871018207e03c4001fc0c205702800dc04001900a71027405d02d80f80550007f83e81c20d705f02dee008003f81c40ca05001780478803de203f41f60f907503901b20d4054eb10e203e40f8060ba40c1050824003c01c0085fa2e8830416202c0147101820af054df806082c4058028fe07a03b01c40c203e01800bc054026d621c407002040f80708f00f807602000f807402c00ed606682ec15a0a004ef40376871025c07903b81b80c8030017f1025c06e01800bc05a0269701b809e03e01800bc054011ff07e83d01d80c105df101e00ac03c01c0058010f2071030816c0b005001d808003a01488014006002d0100074022008ba411804f027013003801b808804001e00500200094007c03001780a804c02000880380197804001fc0f205501b8067b51bb41e0070ed46af07801c31b03c41820b101700a35887100fc07c03876b0e203c40f8078ce05702ac14e090047de02c00f807002000f806803201600a5d008c02701300380100058011da8e826afb505550480048021da8d5e08003f81c40c805e02800ec06002f007702357858010007b03b81840bc05001075638184b80e206401d80dc06002f0076e02800f806e02f01480800320110076e02800f807602f016808003a0110076102f013407c03b00f807402200e,0x13e513b6136a1352132d12fe12cf12ad128b122511ce115d112e1118110010b41077102b10130fba0f8a0f4d0ef60eb70e470dfd0da60d420d2c0cbb0c7c0c230bd70ba70b680aec0aa00a3c09f30973091c08b8086f0818079c07380691061505be058c055a050e04cf0490044703cb036503400301026701e7016700eb006f0000) else (if page < 18 then (0x1dac3880cf06683040fc07ce820fe07001f80c1c4078038018207e03c01c00c1a1c2c00f806602000c205e028008003b0007f83f41dc0de05f02eef017007602f010007c03a0140076b1030817c0a801fe2030414007000f0072e807101c201e00e7101820a00380180040011e205e418374007602d0128074036006e204b823c07b01800bc04001f0075d10e203041220700145fa2e8871018207c03c00b0051ac40f207103501a7880fd06082b41537e03880c101400435887102020f00608183880ff07e837019e0c1c6c5d10e2030405c028ba21c40608244058028ba01c4060825003c01caa8110038818406001d00c8044014006ed46af2e815575787101e00c104f81c00c0020d621c406082a40e17443880c103800b80517ec3880c103800bb1b17441820b101700b38813a03e81ac07c01a005ca00d003701800a4022007d5e5d02aa87101820810388187b515540d406603200880140060027101820af04f8277a09abc3880c105681c35895f825006f035019006002900880280092006a033019004401000500180097804001e40ec06102a80e2aa0710220071030808003a011007001b880f106082475017c0bc050027c13a09a0470233c01c007f03781900c002fd625d22aa8240021c4080038018209e04e0262fc83f815c07103781923806102d80ec05a01d008f101fe0fd0678334183c406082b41237e03880c101600a3880ff07e83e7880ff07e83c7880ff07c8306000fd07a037c1ac0d405e76b0e204041820780107101fa0f9078dd00e20078038010e203f41f20e1e2038413e09de2033c1820ad04f8277c00e407002d01580a80120050018009abc0e406a033019004400a0030013fc1c20df06a70837c1a80cf,0x13c91370133112cd124d11f61187114810fe10bf106810450fec0f7b0f2f0ec90e8a0e4d0e0e0dc20d780d2c0ce00c940c140be20b7c0b3d0af10ab20a660a0f09b8095208df08a2085607c9075907020682065205e2058c054d04f604aa0453040903d9039a036a033a030a02b30267023701f801c80198014e00d1005e002f0000) else (0x1c409481540700240100064011da81820b105681c005dac42f008003c81c40d006102d00dc0537403880c100f0062e8155023009c04c00e0040016008802aaa04780fe06101d80dc04001f0070013e41980900308147b01800b405402000f807400b7e04001fc0f207103080dc05e01fe7e10107f03040fc07c03c7101fa0e10608283b585e01fc0f804001d00b00378003f41d80e106f03701a00c905df101fa0f1070833c19a0be04b7100ec05801c00bc04001900a001e000f907a03241520998003f41f40f407302b6000f907a039c16e0a9ba45a707c02780f001eba457f07c02600f0018bf455507c02b00f002cba455507002400c0010ba455507c02700f001cd5e5d02aa83800c1740aaa0fc07c01f00f1dac3880f407081f80f97804001fc0f206501b80a6e815541f00e003c0183b51abcba455504c0063ab1abc0e7c4016804c023c0c3880c103c01c80e1c40bc03f41c80dc06682000f2071033f410e201f00f00720384640ba05501e00e00492c03600ec06002f0168032aa833815804e0167f83381820980270133ab1c0c2f00ff07b839016e08003c81c40cc038d621c407f81f00c10007f83e81f00e706f035817dda8e7e0f00387101820b0bc02000f206803081540717804001e40e605801c5540e204b825002f014804401f748afe0c1050808803c01cba0555003eaf0bc04a01f80f804001f00d406401b80c0053dac1ec0ee06082f817607e03e76b07b03781820be05d81f80f9da8d5e1c409704a00e202f01480237601cf8817809402000f207102c00a40498d03880c101700a25003701780a4048019008f02357871023806102e015804001d0067022aa830414202200f00638812c01780b404801d008dd2060828412001e00c0042aa008fb51554120010e205e023008003c818404a02000cf6b08083040fc07c,0x150514a1145513d5139613161296125a11f91188112f10f2108c101b0fb70f460efc0eb20e680e1c0dd00d840d380cec0cad0c610c150bbe0b720b260b010ad10a850a0709bb0971091a08db089207f807b907550723070006a9065f05f905a0057b04e1047b041503a2038a031902da0283020301aa015300fa00e200b0003f0000)))) else (if page < 22 then (if page < 20 then (0xed61c404081c40c3c4066030413e09de2030413e0998003fc1f40ee06a033c16f7804001e40ec06102480a7880f407282f0152094e046af0e205e025c11e04001e40c203801800bc04001f008803bb51abcba01c409704b006002f0168046400d406401b80bc04e022008002800974813c02f011004802200f00276b0e203840f0020d606870e204701fe0fd070837817c03b0100074032011ed61c407f83f41c20cfe7c555e7c5a7e826af07801c3c018008003a01a00c804401c005ed46af0b004702300f007002000760370100074032011ed46af2fd071023811807002a007602000e8064023ac4ba455504c0063b51abcba455504f007bb515541e0070aaa0980480060021748aaa0f004801c00216004001840aa050024808003b1e03f818407603700f807400fac42c008003f81840b40490100074023da8ba25540e204b825807001800a00232c03881ac076030016803381871026c0f803e01c007c02600b55408801c4092030017808003a0110056af0bc05c02500b704001e40e407103080e006e03001480440140060026af09703c01c0066032018007c03b01800bc01d740aaa005ba0555005ed03501920b704c8250111740aaa073e205c027408003881ac0d003e018006b5885e025808003c81d80e206402c00ec07003701800b6fc08003f81e40e205b01f00ec06e02fd6217809702dc10007903881840b405601f00ec07003701800be7406b02d80f807803b017806b1b155025c0ae04f01b809e03e01d80c005e0060026af2e815541e0070eac7032aa04b80dc06401f00c005e02900f80123c06102780f805e02000f806b880e106a028013e08ed5e12807803800d406603000e006002901357e01b807c02e00a0025fa078830416202c0144400e2061018009c040011003f1023805b0100074022005e203fc1fa0e1056c001fa0e605d82b414bb80d003e01800bc0520260070022e80278138061010dc00f207103701b00a0030e205f00fa07903080a403bc408003fc1c80cf04fd540e204b823806e02780c005e02000e8047a083e01c00780307101e20c1057f1023802000f807402800ce201fc0f202f014807c03a019,0x18b418751838180817b1175a1710164215c2154514df14a013ec13a013881370133e12d0121c1175113610ea10b81079102d0fc90f650ee50e650e0e0d9b0d1b0c330b990b740b4f0af90ad40a5609a20924085607f2074b070c0672060e05c4053704eb049f043b03e403a7035d02ee02af0258020101b7012a00eb00bb00640000) else (if page < 21 then (0x2aa04b825006501d80dc06002f0148047ab1c0c25007903881bc06e02f014e1028013407803000e8050022008e801c409704a01c006001780a4023d00e046af0e205f02f007d03c81875885c010007903881b80a0030016f40376955038812e09600bc05a011e206102680ec06002900e8064023c08d5e5540e204bc0c202900e8067c815c07c03701900980320140044001e40c205502800ec04001f00ede025007903881840600290130067b587101fe0fd07803841bc0beba05550e204b006002d00e80478817803f81e40c202000f8066000f207603881b80c20490185540e204bc06002900e8064023c404001fc0c205700e8064023c409400c005a02900e8064023c08d5e1c408f01840a801f0077103580f807803701780b40537e04001fc0f407903880dc05f8d0aa81c4078830416203e008ff03b01c40d806102780f8061f40f206501800b40540290136e02800f805e02d01000440171c030813407801d00a0046000ff07703901a80b704fca00f207101b80bc05202494019406e03001780a40110007f83b81bc0d405d82df8817e03f81e40e206b01f5d20e2030415e09f00e00438816104001e40aa02000cf100fe06102d80a803a0198e00f005a01d00d00640231c02e013407601f00e804776840418207c03c01c80e1c0c38811f03f81e40e205ee203f41f20f706082f015b7e03f81e80f206101b807efc07f03c81b80c203700ff5032416e0a9053029011155038801f00e8064022009e2038010007103000bc03f180148080032013008f083041760af04f82123804d01d807c03a019bf41c406080b0050010e204001fe0fd06783371b071018202e01600a38019c0cc0388144023c403701a005e02d014eaf07001f40ba05600ef101c00a104f02701312c01800b404601d008c700c204d01680740337803f81e40c205501bd540e200bc05a029008f102c202f01680a4023820be05d82a414009180030417c0bc05c0247880ff07e83941c3c407f830413e09d,0x16be163e15cb155c14e9147614031390132112ae123f11cf115e10f81092102e0fcb0f650f010e9d0e370dd50d710d0b0ca90c470be50b8e0b370ae00a890a3209db0982092b08d4087d082607cd0774071d06c6066f061905c00569051f04d6048c044003f603aa0361031702cb0281023701ed01a30157010d00c4007a003d0000) else (0xe046af0e202000fe07903881840a802f00f8047811abc2c00e004001e40c204d010007c023d00e046af0e205f82f008003f81e40c202fe806ed2aa07102fa02f0168046e8155038812e03a015407003001780b404c012008eaf0e205f82f00e004001fc0f207103201800b374038817f01f00c005e02d0100074023c0c38817e0bc03f810007f03c81c406002f016808003a00cd621c407f03e0100071030814006002d0106b10e203e010007f038818406002f016807803a010d625d00e2047013c08003f81e40e206101000775887100fe07903881b80c205400e8067811abc38808003f81b80c205a02a0080032014aa803b01800bc05a02000f807401f55038812c08e00c005a02000e803c00dc08d5e1c404001fc0f207103080c005a02000e8047a01c08d5e5540e202000fe079030816005e02d00e8047b51abc2e008003c81c80e206e02800c005bc408e81b80b003001780b404001d00cf02357955038811c03c81840a803001780b404001d00cf100f207103280bc05a014e046af0e205f810007f03701840a9c0c38817809782000fe07903881b80a0030e046af04001fc0f207103701840a805001f00dc04001de046af2aa07102f008003c81c40c203e01800bc04001f00e80475895503880f804001fc0e006101800bc05a01dd621c40bc04b81f008003f81a80c203001780a804001fe201fc0f206102d80a803bc409700f806002f016804400f55003a011006801b8807f03c81840b602000e80331a04bc07603001780b404001d008801b5784bc1c008003f81e409e03701780675787101fc04f01f00c005e02d0148044019c401f00c005e029013008003a0110070030011c401800bc05a02900e8064023a242c00e006602000f2071010007eaa071025c12801f00c005e02a01480475787102f817807e03e01e0070030dd10e204b81fc0f005702b015007003200c25011805b81dc06e0300148080032011d605a707003380c004eaa8110038818406002d010006402200eba455507002700c001ced45d22aa82700398d0ba012808c02b815009801c00dc060020008802a5c07102780dc06002f01500478187102fc17809702000fe07903880f807002fbf04b81760b704001fc0dc03b01b80c005e00e96032416e0a905302200e206b01d80c005bd58e06554097019009e03e01d80c005e004aa807401e00ec0700370120074034019008eb10e205e01e00e004001fc0f20500100077ab1ac438817e0bc01fc0f2071010007c03bc08d5e1c403f81e40c205802b0080032008ba055408c02701300370148080014004e046af0bc02000f207403081680a8037eac7030b802000e2066032014005e02daa81c409404600600290100064014006aa81c409704a022002f014808002200caa808003081540a003c01b8074032011e046af2aa071023811803080a403a019dd85540e2047023006102b00a403a019d625540e201fc0e2064030815003e01d,0x217020d620491fbc1f561eaf1e151d951cd41c471ba01b061a8619ec197918f91852179e1711169315df15881515148813d41306126c11b8116110fd10be105a0fda0f5a0ecd0e350dd10d5e0cde0c6b0bde0b600b140a940a480a09096208fe086407cc074106b40627059a050d0480040003800300028002000180010000800000))) else (if page < 24 then (if page < 23 then (0x3941920b7054829813355038811101800a40400190056b12aa07102380e003f81e405e02000e8064023ac43880e003e01c006002f014f101ca0d505e02a4133ac438808003e81e40c202f016808003a011d621c40bf05e01f00e004001f00e002fe201d005a02900e8064023ac438808003e81e40c20300148080032011aa81c409701d005e02a0148050023f409a03001680a804001d00a7100fe06e03580bc05201a0076af2e815503880fe07c027013003001780a404001d0088013ab1c0cba05540e204001fc0fd07c03c41c809803f81e405e02900e80478802f00f80740320110045d02aa071013809802780c005e0270100074022008e201fc09e02f014807c03a011aa81c40978178060029013008003e0119700f806e02f01680a805200eaa805002780ec06e03001680a404001100276b07f03e0102061eac70304001f40f206401d80dc05a029008fe83841820be05c027ff41c20c105f02e0141fe0fd06082dc141f20e106082f817809fe006682f817009c03000bc03f0006082f81780b70504001820bb04f8266000e106082f81780b804ffc02a014209f03c00a00310006082f81780b80506801f00e006002f014808c03e011bc03e01d80c005e02d013008003e01a00770235787100f206100f8074033c404001840b605801f00a804001d00cf1026c07902b80f804c019eac6b10e205e010007d03c81c00c203e01680a8040019e046af0e205f823c08003f815004001fba05540e204a4138098014808003a01a008802b811abcaa81c402b00bc05402901000740320110047023579740aa81c408c027013007502a00e006002d015008003a011ed46af2aa071025c08003c818406002f014808003e011ba05540e2027013007d03080c005e0290100074022004aa81c402800c005e029013008003a0110070026aa014007c03701800bc054029013008003a0110076b12aa071010007d03c818406002f01480740239e0cd05f02ec14009f04ed801000790308178092020008eb10e202000fe071030814006002f0100074032014d621c40b082000fe07102800c005f55038807f038814006002f0168080032011aa8071028013c07c02f01680a8040019008c001840aa05001e008003a01900670235795502c206101f00ec03e01d008eaf2e8155038809c04c02000fe071030814006002f0100050023c08d5e5540e205801080800308140092030010007c03a011007702357871010006102f01500a002000e8064029c406782b414009f04ef030b801fc0f2072038814006002daa81c402800f806002f0168080032011006002aaa07102fe02f014808002200ce046af0e202000fe071030815005e01f008f6a357871010007f03d01c80e205e02800c005e02d,0x1f2e1ee51e7f1de51d7f1d351ca81c281bd11b441ad11a6f1a0b194a1862180b176417001680161c158f155014c3147a143113f513ac134912ff12c2126b121511cb115c10d3106d0fef0f980ee40e640dca0d230c480b940ae00a46099f090508af084b07a4073106a4061705a705270459038b02f102a70234019a013400a70000) else (0x1dac1fc0f804081c78813c07c03b01780b404001d008803b880ff07e83501780aa054827c109550388111037013c06002f0100074023c4037014007c0300178080032014008803801155038811107f833c13e0840100074032011002f9038813c09a03b01800bc05a01dd5e11803901840b405802a00dc04001900a002800c004e201b806002f0168080032014007801ee807100e204d01800bc04001f00e8047c81c40ce03e01b80c806002f015005b5787101c005002680c005e02000f8074023c402800c004001f00e805802200e0064b00e204d01d80c005e02d00edd02aa071013803001680a4040019008f02357955038806101800b405202000e80678812904001e40d005801000677019a0bc0500274134086e201f40f206101800a404802000c80478807d03c818404001d00cf40376871010007d03c819006002d014f0235787100fa07903080a404001d0065540e204bc0b8030014808003a019aa81c409701c40dc06802e00c005e029013008003a019e204bc1000790340160040019aa806e03400f806002f014809803e019005001388184092030014809803a019dda1c407f83e01c80cf05682040e2060d5e0f803881a80d2029aa811002800c005202000e804401dd60cd05d82b414808ce201c409e02f01480800320110076af0e203e010007102780c005e029013007c034011e205002480dc05e029010004401dac438808003c81c40c204f0100074033ac438808003c81c40c204f01800bc053ac41f0080038818409e03e01d80bc04001f00ef101fe0e405682ac132084eac7032aa02000fe07903901c409a03b018008003a019008f5638184b80e206401d80dc06002f00f804758871010007f03c81c409a03001780475887102fc0fe072038410007903880c005e02000a4001fa0f4070833415bac43880f0040eb10e203f81e00e407082000f203e01800bc04001f008eb10e205e01fc0f0072038410007901f00c005e0200076b12aa05c40c804f01f00ec06002f01680775887102c00f804001840a001f00eeb10e202000f207103381900a003001780b75887102f008003c81c40d006402c015006002d00ef1010007903081540a001d00ceb10e205e01f007103481900c2030016807803a019e201fc0f207103580b4035ac438817804001fc0f207100f8074033ac438812f07c01fc0e2030016807f8808003f81e40e205b01780a803bac438812d07f03e01c207c0388080033c403c81c40dc02f01680a7ab1c0c388171038819009c04d01780b404401e0096b10e203fc100079038819409a02f016eb10e205c410007f038819005f0007f03b01c40dc06b03400f8076030016eb10e203c010202f016d540e200bc05a029013008003a019,0x1f0d1ece1e521de11d611cc91c2f1bc01b0c1a8e1a0e199219051887182317a3171616b2165c15de1587150714871414136012fc126212001180113410c1107810070f600ef10e710df10d570d000c3f0bb20b320a8b0a410a0f095b08a7081a07a7071a0673060f056805110491041e03ad032d02d6022f01af014900bf00730000)) else (if page < 25 then (0x7101f8079038818005e010e203f012007e03e0180021c407e02b00fc07c03000b3880fc03e81c7880f8054027c0fc07803000a3880f8056027c0fc07803000b3880f8057027c0fc07803000bb1b071005c02c0086b10e203c013e060e204001fe0de06a027c11d7403880fc07c00738809801600a0030010e203f0043c407e02700f80780300073a01bb43880fc05001f00e202f01680a7b507101f809104001f00e206001780b40537e8ba21c407e028005801c0087101f809eba05540e203840e002000f80479f87101f807e03e01e3b50710100079038818405e02d014809804001fe204a010206102880bc05202000f8074023cf8dd85540e204a010007903080bc05202000f8068023da838812803c81c40c202f014808003e01d008f400e2038010007d03c818005a029aa81c402800bc05201f00e8046e8071025202f013008003e0110025f80e202a0130090017807c03babcaa81c407e01f00e206101680a404001d008eaf0e203f00f8079038818405a02900e80478807903881940c205b014807f9f87101f007803800b8021c404001f40f206501680a71b071005c02800870235787100f20710308168053cfc1f00b105601e00e002e0165d004e02600d003801800a404c016008dd30e203f01e20e003e81e405e02de202a013809801780b4038018008f1015807d03c01c0058010e202b013c0700160078021748aa81c404f01b807002f016808804001d00c8048023d00dda1c403c81c405e02d014f6a35795543880280085fa058827805001e0087101c20a104f02000fc01e0085a80e202b413c09803c81d00e004901780a4041c407f83901c20cfed46af2aa07100e205001780a404001d008d5402800e006002f014809804001d008803fb51abc3880f804e02400f007103080bc05201f0085d20e202781200700308087880e003880bc04201fe203e40fa020ed46af31b071015a09e04e01c40c20490178042000e206e02480dc05e029008e07102000fd07a03ac17c09ae204001fa0f9075838013e09cf204901c00c004001900a004401c00ce204001fe0fd06b82f81700a6e201c409e02f0168080022008c6855405701c409e03e01d80b4040019008f102680ec06002f016808002200e,0x197f192818d1187a184a17e61782171e16df16a01649160a15c0159d154614c6143913d313b0134a12fe126411d91125108b10180fb20f3f0ed90e3f0db20d4e0cf50c9e0c5f0bf90b930b130aa00a2f09d8098108cd0867081b07cf076b06d106940607057a04d3047a043004000366030302fb02a4024001c4016000fc006f0000) else (0x7022e807102380fc04c01f80f806002b0150070029013008003a017008802b880fc03f01f00c0018,0x13f004a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1602 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7224 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x40000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000100000001000000000000000000000000100000050000001005000000100024120820400
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7225 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7225 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7225 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7225 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7225 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7225 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7225 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7225 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7225 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7225 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7225 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7225 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7225 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7225 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7225 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7225 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7225 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7225 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7225 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7225 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7225 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7225 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7225 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7225 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7225 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 2, refAt (1600+i.val)<7225 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1602) : refAt i<7225 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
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
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := seedPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7225, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1602) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7225, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1602
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d0808cc303c02330093008cc1a24023300c1008cc05440233079d008cc31e402330477008cc16e4023304d9008cc11c40233046d008cc11a402330465008cc118402330c67008cc3174023309fb008cc24ac023301ed008cc21240233047f008cc1c9c023302fd008cc0adc02330297008cc0c040233045f008cc21e402330717008cc280402330463008cc1254023304d1008cc119c02330777008cc11ac0233046f008cc12c402330c1f008cc210402330069008cc1fdc023304e3008cc2b7402330803008cc04641117011f0445c007415c50689860781a260126068980a881a2608f60689820481a2618f20689823b81a260b720689826c81a2608e20689823681a2608d20689823281a2618ce0689862e81a2611d60689849581a2609860689824081a26078e0689806681a26124e0689843c81a260dc60689846e81a26143e0689823181a2608ce0689823581a2608de0689825881a261852068982eb81a260d12088b83668222e1402088b811a8222e061a088b80b08281a0d9b0c0f0366c12c40d9b047f0366c01a40d9b00cd0366c05440d9b079d0366c11ec0d9b04090366c24ac0d9b01ed0366c23ac0d9b047d0366c0fa40d9b0ad70366c2ce40d9b04e30366c2b6c0d9b0ad90366c22cc0d9b008d0366c20cc0d9b007f036641b8e181e06e3806681b8e02a206e3849581b8e03da06e3847581b8e08f606e3802d81b8e01f206e385ef829a2078f0c0f01e3c31e4078f047701e3c3174078f09fb01e3c24ac078f04c301e3c1204078f022d01e3c1c9c078f02fd01e3c05fc078f016101e3c281c078f045f01e3c21e4078f02cb01e3c0b04078f046301e3c318c078f046701e3c12c4078f046f02354024e181e009383ce8024e08f6009382048024e04220093863c8024e08ee009382dc8024e09b2009382388024e08da009382348024e08ca0093862e8024e1256009380f68024e11d60093823f8024e012603c7844580f1e078e06e3808281b8e029206e3809281b8e0aa606e383718268e18d609a3822f8268e108209a382318268e00d209a382338268e08d609a382378268e096209a3824d8268e0e1e09a380e78268e0a4609a380a38268e148209a384d88268e0b9e09a382d78139a0dc70c0f0371c0f1c0dc701490371c11ec0dc708eb0371c222c0dc708210371c31fc0dc704090371c31e40dc704770371c16e40dc70c670371c31740dc7092b0371c07b40dc708490371c11fc0dc706e304d1c01a413470b9104d1c31ec134701cf04d1c1c3c1347078704d1c126c134705c704d1c169c13470039037741c3e181e070f83878268e02e209a2863dc303c18f70013063dc11fc18f70069063dc0fa418f7047b063dc049418f70409063dc23ac18f70149063dc154c18f70105063dc1e7418f7092b063dc07b418f706c9063dc148c18f703ef063dc100418f703fb063dc020418f7007f063dc051c18f7070d063dc13a418f707c3063dc153418f70a41045e41b8e181e06e3823d81b8e078e06e3809281b8e081206e3847581b8e029206e382a981b8e020a06e3844581b8e012606e3863f81b8e0f3a06e3863c81b8e08ee06e382dc81b8e09b206e3823881b8e08da06e3823481b8e08ca06e3863381b8e18ba06e3849581b8e08fe06e3842081b8e107a06e3823181b8e08ce06e3823581b8e08de06e3825881b8e119e06e3824d81b8e0e1e06e380b881b8e134606e380e781b8e089606e3804081b8e00fe06e380a381b8e0f8606e384d881b8e0bce06e382d781af208970c0f0225c1e740897092b0225c07b40897047f0225c11ec0897053b0225c192c0897005f02e740f1e181e03c7810880f1e18f203c7823b80f1e0b7203c7862e80f1e090203c7821680f1e08fa03c7821580f1e098603c781e38112e18d6044b822f8112e08c6044b82338112e08d6044b82378112e0962044b82eb8112e0936044b83a282d12078f0c0f01e3c11fc078f0c7901e3c24ac078f009301e3c0dc4078f017d01e3c31ec078f006901e3c222c078f0c7f01e3c1e74078f047b01e3c1024078f047701e3c319c078f0c5d01e3c07b4078f084901e3c11f4078f03e901e3c2b5c078f044b01e3c0f1c0dc707870371c21e40dc7070d0371c1b8c190708310641c148c190700890641c1bbc0b8d044b86078112e0f3a044b84958112e03da044b82408112e085a044b823e8112e0856044b82618112e08fe044b83878112e168a044b80b88112e1346044b83a28112e039e044b84f28112e0e1a044b83de8112e0c96070081b8c303c06e30c5d01b8c120406e3042d01b8c11f406e3042b01b8c130c06e303710225c112c1689088b86078222e0126088b863f8222e0f3a088b863c8222e08ee088b82dc8222e09b2088b82388222e08da088b82348222e08ca088b82308222e18ce088b862e8222e13f6088b84958222e03da088b82408222e08fe088b823d8222e0e4e088b81778222e1902088b84208222e0e1e088b84458320e02e20c8380828320e02920c8380348320e13460c83833a8320e039e0c8380098320e0a460c83835a8320e028e0c83804d8295201270c0f0049c31fc0127079d0049c084401270c790049c11dc012705b90049c319c01270c5d0049c24ac012701ed0049c12040127042d0049c11f40127042b0049c130c0127047f0049c11ec0127005b0049c1adc012700f90049c3204012700070049c1404012707e70049c018c012700850049c024c190706510641c2cdc19070c830642c31ac190b045f0642c118c190b04670642c11ac190b046f0642c12c4190b05d70642c126c190b074505a24320e181e0c8386408320e000e0c8380f28320e08f60c8382048320e08ee0c8382dc8320e09b20c8382388320e08da0c8382348320e08ca0c8386338320e18ba0c83823f8320e07d20c83828e8320e0a320c8380658320e19060c85822f8321608c60c8582338321608d60c8582378321609620c8584ed832160bae0c8583ca81a2219070c0f0641c11dc190705b90641c319c19070c5d0641c27ec1905) (ReplayFast.packedGroup 3 0x301823d80c0611d60301806680c0609ce030181f480c0617360301841480c0600260301807d80c060b4e030183b780c060aa203018200817ca01f70c0f007dc24ac01f701ed007dc11fc01f704e3007dc136c01f700fb0180c271c0603011f04c740bf6181e02fd863380bf6012602fd808c80bf60dc602fd806680bf60d1202fd806080bf602a202fd823d80bf6081202fd810880bf618f202fd823b80bf60b7202fd826c80bf608e202fd823680bf608d202fd823280bf6125602fd80f680bf608fe02fd842080bf6107a02fd863580bf608c602fd81f480bf6173602fd841480bf608ce02fd823580bf608de02fd846780bf60afe02fd809480bf60aa202fd84b180bf6009202fd801e80bf60f86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x119017ec033405fb0927017ec139c05fb0879017ec0bf40edf006903b7c1fdc0edf030103b7c31ac0edf045f03b7c118c0edf046703b7c11ac0edf046f03b7c12c40edf07c703b7c173c0edf04e303b7c263c0edf011703b7c047c0edf0903031f40c06181e0301806080c0602a20301849580c0603da0301842480c0608fe0301803480c060fee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc0f008cc024c02330151008cc11ec02330409008cc084402330c79008cc11dc02330c67008cc24ac023301ed008cc23ac02330849008cc11fc02330689008cc03040233) (ReplayFast.packedGroup 0 0x233))))))
def a0 : List (Nat × Nat) := [(73,0x3880fc03c81c40c002f), (125,0x1d00dda1c403c81c40cc06402800bc05a00c), (140,0x3880fc03f01e40e202f), (384,0x1d00388079038818405e02d0100074032011), (440,0x7101f80a803f01f00c0028), (483,0x3880fc03880bc030010), (549,0x76a357871025c071037019005e00e), (870,0x7403811abcaa81c403c81c40c202f016808003a019), (881,0xe201e40e206101780a4040019), (903,0xe2038413e08e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e900bbc004c02ef0b9b00bbc20a402ef091300bbc119c02ef046b00bbc11bc02ef0a8f00bbc15fc02ef040100bbc17cc0aa1014386078050e025a0143808c8050e00d6014380498050e18f20143823b8050e0b720143826c8050e08e2014382368050e08d2014382328050e08c20143862e8050e13f6014383938050e056e0143816b8050e08be0143846b8050e0e2e0143845d8050e08c6014382688050e08ce014386228050e08de046a8096c303c025b01190096c01ac025b01510096c024c025b02110096c31e4025b04770096c16e4025b04d90096c11c4025b046d0096c11a4025b0c670096c3174025b01dd0096c24ac025b08c50096c286c025b09790096c31ac025b00f90096c001c025b00cd0096c0fa40ed9011986078046600d6011980a88046601260119863c8046608ee011982dc8046609b2011982388046608da011982348046618ce0119862e8046613f6011984758046612560119861e8046618e20119832a8046601f2011981fa80466019a011985ef8245200d70c0f0035c024c00d702110035c31e400d704770035c16e400d704d90035c11c400d7046d0035c11a400d70c5d0035c120400d7042d0035c11f400d7042b0035c130c00d701190035c0bf400d7015f0035c01ac025b0c6b0096c117c025b08d70096c118c025b04a10096c119c025b08bb0096c11ac025b03210096c1354025b046f0096c2d14025b09e30096c050c0e89006b8607801ae0126006b808c801ae05fa006b80af801ae08f6006b8204801ae18f2006b823b801ae0b72006b8633801ae11d6006b8424801ae08fe006b80bb801ae0146006b80a4801ae024a006b82a9801ae0a66006b8489801ae08ce006b8235801ae08de006b8370801ae00d6012d82d7804b60086012d809680726147201c9809f814f200d70c0f0035c31e400d704770035c16e400d704d90035c11c400d7046d0035c11a400d700930035c319c00d701190035c0bf400d7015f0035c14cc00d708d70035c244c00d704670035c11ac00d7046f0035c233c00d701770035c052400d7047b0035c23ac00d708210035c102400d701250035c154c00d700130035c076c00d70c5d0035c27ec00d7092b0035c07b400d7047f0035c1a8c00d704e70035c100400d705cf0035c17cc00d7006b05964057e181e015f84a18057e18f2015f823b8057e0b72015f826c8057e08e2015f82368057e08d2015f82328057e08c2015f86338057e18ba015f84fd8057e1256015f80f68057e0902015f823f8057e08f6015f83938057e05de015f815b8057e05ae015f846b8057e0e1e015f85118057e0e2e015f80af8072603920371824a80dc605ca037183bb80dc601660b5880bbc303c02ef02fd00bbc046402ef009300bbc31e402ef0c6700bbc317402ef048100bbc10b402ef047d00bbc10ac02ef092b00bbc130c02ef0c8100bbc14cc02ef037100bbc05dc075b044901d6c2d14075905338607814ce002605338495814ce03da05338424814ce09020533823f814ce01f205338003814ce07ea0533852d814ce0fce0533803c814ce14720533804b814ca05fb0c0f017ec046405fb0093017ec31e405fb0477017ec16e405fb04d9017ec11c405fb046d017ec11a405fb0c5d017ec27ec05fb092b017ec30f405fb02fd0344c19540d1301430344c11bc0d13046b0344c119c0d1304630344c16340d13045f0344c05e40e65014386078050e0292014384758050e01f20143823d8050e024a0143827f8050e12960143823f8050e0146014381088050e18f20143823b8050e0b72014384958050e03da014383708050e0b5e014385c28050e025a0143848f8050e0286053c832ac303c0cab022d032ac05e405ad02fd860780bf6125602fd824080bf608fe02fd863e80bf602f202fd82248197a02330c0f008cc024c02330211008cc31e402330477008cc16e4023304d9008cc11c40233046d008cc11a402330c67008cc3174023309fb008cc07740233092b008cc07b402330481008cc10b40233047d008cc10ac023308eb008cc130c0233047f008cc11ec023308c5008cc286c023305f9008cc31c402330979008cc31ac023300f9008cc001c02330467008cc0fa4023301db008cc1f9c0233046b008cc1f0c0233046f008cc12c4023308cf008cc175c0233049b008cc2d1402330217008cc1d140233076d008cc0494023305af008cc19540233004305984024e181e009381088024e18f20093823b8024e0b720093826c8024e08e2009382368024e08d2009382328024e08c2009386338024e18ba009384fd8024e1256009380f68024e0126011980fe80466023202fd810a80bf60ec602fd80b780bf605fa0689806081a260d12076f83b78222e0542088b855382c620edf0c0f03b7c319c0edf011903b7c04140edf079d03b7c0bf40edf009303b7c03040edf068903b7c29340edf094303b7c11ec0edf08eb03b7c28340edf015103b7c31e40edf047703b7c16e40edf0c5d03b7c07740edf092b03b7c07b40edf047f03b7c11f40edf001303b7c2b440edf080303b7c11bc0edf001d03b7c11ac0edf046703b7c118c0edf0ac103b7c117c0edf083103b7c25e40edf079b03b7c02240edf00cd03b7c17cc0af50689860781a2601260689817e81a2601820689823d81a2611d60689808c81a26141a0689823f81a2609020689835b81a26020a068980a881a260f3a0689810881a2618f20689823b81a260b720689826c81a2608e20689823681a2608d20689823281a2618ce0689849581a2610820689841e81a2618d60689823181a2615a20689823381a2608de046a817ec303c05fb0093017ec07f405fb0211017ec046405fb0215017ec1d8c05fb0859017ec11ec05fb047f017ec120405fb06b7017ec31e405fb0477017ec16e405fb04d9017ec11c405fb046d017ec11a405fb0465017ec118405fb0c67017ec317405fb01dd017ec0f1c05fb08dd017ec287c05fb0843017ec0a2c05fb0905017ec118c05fb0879017ec1b3405fb0467017ec11bc08d5) (ReplayFast.packedGroup 4 0x4b6181e012d862e804b603ba012d8049804b60962012d8237804b608d6012d8233804b608c6012d822f804b612f2012d81f4804b603b6012d808c804b6000e012d823d804b600b6012d8203804b6122e012d842e804b60f3a012d8035804b618ce012d84fd804b61256012d80f6804b608fe012d84f2804b614be012d8328804b616fa012d84e1804b6025a014380318050e1662014384088050e0a3a014385488050e00860143801c8050e07ee014384bf81752025b0c0f0096c1efc025b09e50096c11ec025b005b0096c24ac025b01ed0096c11fc025b0a7f0096c1404025b00ef038040466181e01198049804660962011982378046608d6011982338046608c60119822f8046618f20119823b804661256011982408046608fe0119846e804660e66011980bf804660cbe011982c980466042e0c608049c303c0127006b0049c31e4012704770049c16e401270c5d0049c12040127042d0049c130c012705d70049c126c012708650049c2d340909006b8607801ae18f2006b823b801ae0b72006b826c801ae08e2006b8236801ae08d2006b8633801ae1256006b80f6801ae0422006b8049801ae00d6011980a8804660232012d80968050e028601c980bb8072618d601c9846b8072601f201c981fa81d7202ef0c0f00bbc033402ef00c100bbc054402ef092b00bbc07b402ef08eb00bbc11fc02ef047b00bbc14cc02ef))
def a1 : List (Nat × Nat) := [(53,0xe203f00f2071), (73,0x6ed0e203f00e2060), (140,0x3880fc038818005e010), (150,0x39f07101f807103000bc05201d), (175,0xe203f00e206001700b4030011), (187,0x1c08388079038818405c02d0100074032011), (665,0x1c403c81c405a0290100074032011), (810,0x3f016209803e00b8030010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x291823180a4608ce0291823580a4608de0291825880a46119e029182eb80a4618b2029180a682c42051701db0145c11ec051704070145c04640517012d0145c0304051701fd0145c1e740517006b0145c31e4051704770145c082c05170c670145c11fc051700070145c092c051709e50145c3164051701050145c0534051708050145c006c0517001d0145c0a2c0523045f0148c118c052304670148c11ac0523046f0148c0a34052300810148c01fc052300eb04ee40a36181e028d840780a360962028d849580a3603da028d83df80a361232028d83b880a36023a05268145c303c051701190145c31e40517006b0145c279405170c590145c0534051701e50145c04b4051701eb0145c11dc05170c670145c3174051709fb0145c24ac051701ed0145c11ec051708cf0145c11bc0517046b0145c119c0517027f0145c01fc051700850552409fe181e027f84de809fe020a027f823d809fe00b6027f83ce809fe1256027f80f6809fe0902027f823f809fe0f7e027f825b809fe0c0a027f83c6809fe0132027f861b809fe0c2e027f807a822f204970c0f0125c001c0497047b0125c016c0497079d0125c24ac049701ed0125c11fc0497060d0125c297c0497065105be4067e181e019f808c8067e025a019f80608067e00d6019f863c8067e08ee019f82dc8067e09b2019f82388067e08da019f82348067e08ca019f82308067e18ce019f862e8067e13f6019f80ee8067e1256019f82408067e08fa019f823d8067e0e4e019f82698067e056e019f814b8067e0596019f817f8067e08be019f84208067e13c6019f838b8067e08c6019f862c8067e092a019f82338067e020a019f80a68067e0eee019f82358067e1822019f82378067e05b6019f860f8067e0542019f83988067e13fa019f82e18067e106a019f80ad8067e0bde019f82128067e0852019f80cf8092e1786024b834b821c2025b0c0f0096c0464025b079d0096c01ac025b0c790096c11dc025b05b90096c1364025b04710096c11b4025b04690096c1194025b04610096c0f7c025b0c670096c3174025b01dd0096c24ac025b01ed0096c130c025b04810096c11fc025b047b0096c04b4049700690125c092c04ff088f013fc117c04ff0463013fc119c04ff046b013fc11bc04ff04b1013fc251404ff05d7013fc219404ff0c59013fc121404ff014d013fc18d404ff0843013fc1a0c04ff09fd013fc2c8404ff027f0145c02bc051700d90145c1b5405170b010145c1f1c05170a510145c115c0517012304044092e181e024b823f8092e025a024b80348092e08f6024b81e38092e080e024b808c8092e0f3a024b80358092e18f2024b823b8092e0b72024b86338092e1256024b80f68092e07d2024b812580a2e11ba028b823180a2e08ce028b823580a2e08de028b825880a2e1852028b82eb80a2e18b2028b808280a2e029a028b851d80a2e15ce028b820580a2e0192028b806980a2e15b6028b848780a2e0c4e028b800b80a2e099a028b85f780a2e099e028b803f81bda04970c0f0125c04b4049701e90125c0f1c049701eb0125c01ac04970c790125c082c04970c670125c24ac0497047b0125c07940497005b0125c142c04970b810125c18d4049709e50125c121410c9012d8607804b6078e012d808c804b600d6012d863c804b608ee012d82dc804b609b2012d8238804b608da012d8234804b608ca012d8230804b618ce012d862e804b603ba012d850f804b6025a024b81468092e0e66024b82ff8092e0516024b812580a46120a0291844b80a4608be0291843c80a46052202ef823180bbe020a02ef823380bbe08d602ef823780bbe039202ef84918317a03930c0f00e4c12c40393047b00e4c016c0393079d00e4c24ac039301ed00e4c29bc039307bf00e4c152c0393077100e4c1854039307e700e4c1404039300630542404b6181e012d8035804b618f2012d8495804b602fe012d831a80e9a02330c0f008cc1e74023301eb008cc01ac02330c79008cc319c02330c5d008cc0774023304c3008cc12040233047f008cc024c023304b1008cc11bc0233046b008cc119c02330463008cc117c023301190096c25e4025b012d00e4c072405df0c650177c1e0c05df085f0177c23bc05df0b210177c1e1c05df0c0301dd40726181e01c980e480bbe020a02ef823f80bbe025a02ef803480bbe08f602ef862e80bbe03ba02ef804980bbe096202ef823780bbe08d602ef823380bbe08c602ef822f80bbe12f202ef820380bbe023202ef83ce80bbe18f202ef863380bbe125602ef80f680bbe109202ef823e80bbe05de02fd83c380bf60e1a02fd841880bf60a4602fd804480bf60dde05c68177c303c05df01c90177c041405df047f0177c04b405df00690177c317405df01dd0177c024c05df04b10177c11bc05df046b0177c119c05df04630177c117c05df09790177c046405df079d0177c01ac05df0c790177c24ac05df01ed0177c120405df042d0177c130c05df0b4d0177c1c3c05df094f0177c073c05df070d029140726181e01c980358072618f201c980e480bbe079202ef844b80f3203930c0f00e4c01ac03930c7900e4c31740393048100e4c10b4039304c300e4c1e5403930b4d01eb404b6181e012d862e804b603ba012d8049804b60962012d8237804b608d6012d8233804b608c6012d822f804b612f2012d808c804b600d6012d863c804b618ce012d8495804b6107a012d82c9804b6025a01c98632807260f0601c9847780726161601c981dd8050e00420bc08096c303c025b047b0096c016c025b0c5d0096c0774025b00930096c12c4025b046f0096c11ac025b04670096c118c025b045f0096c25e4025b01190096c31e4025b04770096c245c025b08790096c1e74025b006b0096c319c025b09fb0096c24ac025b01ed0096c1204025b042d0096c130c025b047f0096c076c025b012d00a1c219402870c5900a1c12140287010500a1c2d340287078700a1c297c0287065100a1c181402870a7900a1c025c1661) (ReplayFast.packedGroup 4 0x67e181e019f808c8067e025a019f80608067e0f3a019f80358067e18f2019f823b8067e0b72019f826c8067e08e2019f82368067e08d2019f82328067e18ce019f862e8067e03ba019f84958067e03da019f82408067e085a019f823e8067e0856019f82618067e08fe019f80cf80a2e05160291814880b6e11c602db844e80b6e0f0602db838d80b6e11a602db842f80b6e08c602db85a080b6e164202db80e980b6e08ce02db810b80b6e08d602db823780b6e092e02db825880b6e119e02db808380b6e004202db82eb80b6e17ee02db862c80b6e0bce02db806c80b6e00da02db840580b6e105e02db80908212a05230c0f0148c0a2c0523019f0148c04640523012d0148c0304052301d10148c07ac0523006b0148c31e4052304770148c082c05230c670148c31740523092b0148c0794052300070148c050c0523050b0148c0a4405b70c59016dc0a3405b7046f016dc163c05b7046b016dc222405b70467016dc1c6c05b70463022f40a36029a028d808280a3608f6028d820380a360b72028d814680b6e00fe02db80a380b6e0c720ad48148c303c052305d70148c278c052304b10148c13540523058f0148c05bc1615028b860780a2e033e028b808c80a2e025a028b806080a2e00d6028b863c80a2e08ee028b82dc80a2e09b2028b823880a2e08da028b823480a2e08ca028b863380a2e18ba028b84fd80a2e1256028b80f680a2e03b6028b81f480a2e05160291847180a46113a))
def a2 : List (Nat × Nat) := [(140,0x1c407e01c40c002f), (150,0x1c407e01c405e010), (161,0xe201c409e02f0148080032011), (207,0x1c407e01c405e02c), (228,0x7403811abcaa81c403881b80c202f014808003a019), (293,0x5540e2014005e0290100074032011), (319,0x3b51740aaa1c4097027013008003f81c407002f0148044014006), (326,0x3b51abc38807f03881840a002f0148080032008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9384898024e08be0093845d82f8a00d70c0f0035c059400d7019f0035c024c00d700c10035c056c00d7015f0035c046400d7006b0051c31e4014704770051c16e4014704d90051c11c40147046d0051c11a401470c670051c3174014701dd0051c24ac014701ed0051c130c014704810051c11fc0147047b0051c12c4014705d70051c3164014700a3006cc053401b300e5006cc235c01b30783006cc1c6c01b3085f006cc2c8401b308bb006cc0eac01b30711006cc036402d3016300b4c073c02d30aab00b4c04ec02d300e300b4c1cf40c61016386078058e0902016382e48058e02d2016382168058e09860163823e8058e0eca0163827a8058e10fe016380b182f7201cb0c0f0072c024c01cb0c790072c01ac01cb04b10072c175c01cb0c590072c053401cb04770072c203c01cb01650072c067c01cb00c10072c056c01cb01e90072c11ec01cb015f0072c101c01cb01d10072c16e401cb020b0072c319c01cb0c5d0072c24ac01cb08490072c079401cb00070072c0fd401cb06d10072c142c01cb06290072c22ec01cb00d70072c17a401cb04d50072c218c01cb05850072c24ec01cb00e5029a40596181e016580cf805960126016580608059602b6016580af8059602320165863c8059618ce016584958059603da016580b28063e0ce2018f841f8063e0f12018f80038063e14b6018f80308209a02cb0c0f00b2c076c02cb015b00b2c057c02cb019f00b2c046402cb0c6700b2c24ac02cb01ed00b2c0594031f046f00c7c11ac031f046700c7c118c031f091300c7c117c17c5016580cf805960126016580608059602be016580358059618f20165823b805960b7201658633805960962016582eb8059618b2016580a68074a01270c0f0049c056c0127015f0049c067c012701190049c01ac01270c790049c319c01270c5d0049c24ac012701ed0049c024c02cb04b100b2c11bc02cb046b00b2c119c02cb046300b2c163402cb091300b2c117c02cb08bb00b2c319402cb0be300b2c296c02cb007905324056e181e015b80af8056e033e015b80e88056e0232015b80358056e18f2015b823b8056e0b72015b826c8056e08e2015b82368056e08d2015b81058056e18ce015b862e8056e03ba015b82408056e085a015b823e8056e0856015b84958056e0986015b826f8056e118a015b850d8056e0bf2015b80f28056e08ce015b82358056e08de015b82588056e119e015b82eb8056e0126015b84328056e18b2015b80608056e090a015b810a8056e029a015b80e98056e0f06015b838d8056e11a6015b842f8056e1642015b845d8056e02d2015b82e48056e084a015b82858056e106a015b80ad80596085e016580b28063e0372018f84568063e1786018f80c780a46102a029182ac8064a03a7084900e9c11ec03a703e900e9c2a1c03a705e905864057e181e015f80cf8057e0232015f863c8057e08ee015f82dc8057e09b2015f82388057e08da015f82348057e08ca015f82308057e18ce015f862e8057e13f6015f84958057e0e4e015f815b8057e052e015f816b8057e08be015f84628057e11ae015f838b8057e1176015f82318057e02be01d3824a8074e0cea01d382338074e0eee01d382358074e188e046e80cfc303c033f011900cfc01ac033f0c7900cfc11dc033f05b900cfc1364033f047100cfc11b4033f046900cfc1194033f046100cfc319c033f0c5d00cfc27ec033f092b00cfc07b4033f0c3d00cfc31c4033f065500cfc04b4033f046700cfc11ac033f046f00cfc12c4033f05d700cfc024c033f086500cfc1214033f063500cfc09bc033f090500cfc2f84147d012d8607804b608c6012d82c6804b608be012d80bc81cca02330c0f008cc01ac02330c79008cc11dc023305b9008cc136402330471008cc11b402330469008cc119402330461008cc319c02330c5d008cc24ac023301ed008cc130c02330481008cc11fc0233047b008cc1e74023301190096c04b4033f00c100cfc067c03a7006900e9c0a4403a702e500e9c0bbc03a70c5900e9c041403a7014d00e9c2c6403a70a4d00e9c2a9c03a7016f00e9c27f403a705c300e9c2c8403a701d3017ec214405fb02fd017fc163c05ff0021017fc301405ff082f017fc036405ff06e9017fc000c05ff0001017fc051c05ff00eb017fc1b5405ff05d3017fc1fd405ff073d017fc1764117902fd860780bf6029a02fd806080bf60f3a02fd82dc80bf609b202fd849580bf603da02fd823f80bf6119e02fd822f80bf608c602fd823380bf608d602fd824b80bf6004202fd806c80bf60dd2080a8177c303c05df02e50177c0a4405df047f0177c067c05df00690177c046405df012d0177c030405df079d0177c319c05df0c5d0177c130c05df04810177c175c05df09e50177c278c05df04b10177c2c5c05df04d50177c163c05df016f0177c2c8413f902e5860780b96052202e5809680b96033e02e584a180b9608fe02e5803480b96023202e5806080b960f3a02e5803580b9618f202e5823b80b9618ce02e5849580b9603da02e5842480b96002602e5816d80b96160e02e584f280b960eee02e5862c80b9608ba02e580a680b96147602e5852e80b96162a0724816dc303c05b7092b016dc07b405b7047f016dc006c0fe10291860780a46025a029180cf80a4612860291808c80a460182029183ce80a4600d60291863c80a4608ee029182dc80a4609b20291823880a4608da0291823480a4608ca0291823080a4618ce0291862e80a4613f6029180ee80a461256029180f680a4609860291824080a4608fe0291839380a4609a60291815b80a4608be029184f180a460e2e0291823180a4618b20291824a80a4608ce0291808280a46029a029183bb80a4608d60291823780a4605160291815080a460e62029184fe80a4616420291817280a4600420291806c80a460dd2080a8145c303c051708490145c11fc051700690145c11ec0517079d0145c2934051707410145c24ac051701ed0145c200c0517060d0145c11540b8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd9823080366093e00d9844f819fa01470c0f0051c3174014709fb0051c1c9c0147045f0051c118c014704670051c11ac0147046f0051c01ac014704eb0051c1d54014708b90051c22bc043d009386078024e18ba009384fd8024e0e4e0093822f8024e08c6009382338024e08d6009382378024e00d6009386338024e119a009383328024e115e02248035c303c00d70c5d0035c31e400d704770035c16e400d704d90035c11c400d7046d0035c11a400d704650035c118400d701190035c059400d7006b0049c19c4012708bb0553401ae181e006b80ad801ae02be006b80cf801ae0232006b8633801ae18ba006b8495801ae03da006b80358024e08de009382358024e08ce009382318024e0b1a) (ReplayFast.packedGroup 2 0x6cc303c01b303f5006cc11fc01b30069006cc1e7401b3092b006cc07b401b3047b006cc04c401b30133006cc04d401b30137006cc1a3401b306c5006cc189401b30b5b006cc0f84099900a386078028e18ba00a384fd8028e0e4e00a380518036609b200d982388036608da00d982348036608ca))))
def a3 : List (Nat × Nat) := [(53,0x7101f8071), (73,0x1c407e0180030010), (81,0x1c407e00b0030010), (108,0x2aa07102fa02f01680a404001d), (150,0x31a02c405c010), (177,0x3880cd050027c13a08e), (233,0x3811abcaa81c404001fc0c20500100074032011), (325,0x5540e201b80a002f016808003a011), (365,0x7100a002f00e806402200b)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1318098805a602ca01698332805a60302016983bd805a617b2016981d2805a61282016984ab805a609b201698232805a608e201698236811a202cb0c0f00b2c279402cb0c6700b2c305402cb060900b2c01ac02cb0c5d00b2c1ecc02cb068500b2c2f6402cb079503d44057e181e015f86338057e182a015f862e8057e1256015f844e8057e08c6015f82338057e08d6015f82378057e0232015f83328057e0302015f80c28057e06b6015f85ec80d7202630c0f0098c319c02630c150098c1824026300a30098c024c0263079d0098c31740263092b0098c092c026301f10098c04c402bf018100afc062402bf0a5300afc119c02bf046b00afc11bc02bf04b100afc175c02bf015f00b2c2f6402cb00b100b2c02f402cb00b700b2c1edc02cb038f00b2c0e0402cb038900b2c06d402cb098b00b2c06bc02cb01a9027d4057e181e015f83ce8057e0126015f84958057e0146015f80988057e14a6015f82338057e08d6015f82378057e0302015f862e8057e0cca015f80f68057e08f6015f802d8057e08fe015f852f8057e0ca2015f80038057e18ce015f860a8057e0c12015f81f48057e03b6015f82038057e13f6015f84338057e1092015f82408057e0bea015f863a8057e08e2015f820e8057e14da015f82368057e16da015f850a8057e08d2015f804b8057e08ca015f828b8057e1532015f824f8057e0092015f81fb82a4202630c0f0098c024c0263092b0098c07b402630a5f0098c11ec0263005b0098c0fa4026301db0098c101c02630c670098c3174026309fb0098c04640263046f0098c11ac026304670098c118c0263045f0098c04c402bf0b2900afc190402bf001100afc01940a8501318607804c61256013180f6804c608f60131802d804c601260131823f804c60f3a01318328804c618ce01318304804c603b601318035804c618ba013184fd804c6090201318476804c602e2013183dc804c611f60131853c804c6083a01318598804c6012e0b6c808cc303c02330c67008cc18240233006b008cc31740233081d008cc233402330bd904294028e181e00a380358028e18ba00a384fd8028e03ba00a384958028e026200a380ad8028e02be00a38051804660232016583a7805960302016582cf81cc202bf0c0f00afc0bdc02bf018101654056e181e015b809b8056e0302015b82cf8056e0562015b81498056e0e2e015b824a81dda026f0623009bc1dfc026f0471009bc1184026f046d009bc11a408c901318607804c618ba013184fd804c60e4e01318035804c6125601318420804c608ca01318234804c608da01318238804c60c4601318465804c6030202b8808cc303c02330c67008cc305402330c5d008cc27ec02330727008cc024c0233092b008cc07b4023300a3008cc199402330181008cc0b140233049f008cc0b2402330465008cc053c02330469008cc2c8c0233047102364028e181e00a386338028e182a00a3862e8028e13f600a383938028e08be00a382318028e08ce00a382358028e08de00a382588028e012600a383ce8028e00d600a384958028e03da00a384758028e08fe00a3823d8028e0eaa00a3817a8028e13c200a384668028e029e00a3853b8028e0c8600a380998028e026e00a3853f8028e156a00a380378136a01270c0f0049c01ac01270c670049c3174012701dd0049c24ac012700930051c23c4014708590051c05c40147016f0051c210c014702310051c08d4014701810051c30540147059f0051c30d40465009386078024e00d6009386338024e012600a380518046602320131823b804c60262015b80728056e13aa015b84578241202630c0f0098c11dc0263006b0098c24ac026308dd0098c118c026304670098c11ac0263046f0098c2074026308af0098c061404b101198607804660126011980518046600d6011986338046618ba011984958046609020119823f804660c120119860a80466023201318237804c608d601318233804c608c60131822f804c611ba01318399804c601ca013180c3804c60cbe013184f2804c6136e01318342804c60f620131810b804c610fa013183ca804c617b20c4e808cc303c02330c67008cc305402330093008cc028c0233006b008cc12c4023305d7008cc0464026300e50098c04c402b70bd900adc120c02b707b100adc22bc120901318607804c618ce0131860a804c600d60131862e804c6119a01318332804c6115e01318141804c6186a0954808cc303c023304b1008cc175c02330c67008cc30540233006b008cc24ac023301190098c2f64026307b10098c22bc02630185012b40466181e011980358046618ce0119862e80466125601198466804660cca0119845780466030a02528072c11ec01cb005b05c04028e181e00a380358028e125600a3806c8028e08c600a382338028e08d600a382378028e096200a38051803960bae00e5833780396115e00e580c0809a201b30c0f006cc117c01b30593006cc227c0e6500a386078028e18ce00a3860a8028e00d600a384958028e096200a382eb8028e014600d985ec803660f6200d980c0830c201470c0f0051c01ac01470c670051c31740147092b0051c2334014706650051c22bc0147018101314024e181e009380358024e18ce0093862e8024e13f6009384958024e03da009382408024e08fe0093823d8024e0e4e0093822f8024e08c6009382338024e08d6009382378024e0962009380518024e00d20093806c8024e00b6009380728024e182a009380498046613a6011980c3804660cbe0119817a8046613c20119810b80466149e0bd68072c303c01cb0c5d0072c27ec01cb04d30072c278c01cb006b0072c19bc01cb08af011640366181e00d9862e8036613f600d983938036600d600d984958036611ca00d9810e80366030a02268049c303c01270c670049c3054012700a30049c024c01b30c5d006cc27ec01b30727006cc117c01b30463006cc119c01b3046b006cc11bc01b3006b006cc23ac01b300d90072c2acc01cb098d0072c22bc0455) (ReplayFast.packedGroup 3 0x18f80af8063e017a018f805b8063e0762018f81dc8063e02d2018f81e88063e112e018f82f78063e07aa018f82fb8063e030e018f80328063e00c60a8280c3c303c030f047b00c3c016c030f079d00c3c24ac030f01ed00c3c11fc030f0a7f00c3c2494030f05a100c3c1b740a7501698607805a61256016980f6805a614be01698003805a608f60169802d805a607d201698203805a60f3a01698433805a6109201698240805a608fe01698066805a614da0169828e805a6009201698031805a60f820169855a805a60b4e0169804b81f7a02bf0c0f00afc01ac02bf0c6700afc317402bf03c300afc05c411d901318607804c6014601318035804c618ce0131862e804c612560131860a804c602be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79d00cfc219c033f084900cfc1204033f047f00cfc0334033f0a6d00cfc1474033f0b2f00cfc0124033f009700cfc1f04033f07df02bf4063e181e018f80498063e1256018f80f68063e14be018f86338063e0496018f80038063e08f6018f802d8063e03ca018f823b8063e07d2018f80e88063e03d6018f80358063e0cde018f82858063e103e) (ReplayFast.packedGroup 0 0xcfc001c033f047b00cfc016c033f03e900cfc101c033f))))
def a4 : List (Nat × Nat) := [(73,0xe203f005e010), (81,0x1c407e00bc058018), (108,0x2fc0710058010), (114,0x2aa071005e02d014808003a019), (140,0x1abc3880fc07801f403a019), (152,0x3880fc03e80bc05801d), (155,0x55507802600e0018), (173,0xaaa0b104c01c0058018), (175,0x3880fc07801f00c0011), (178,0x15543880fc07801f403a019), (180,0x1bb0aa81c403c818405e0290100074032011), (195,0xe7c5540e204b82500e403f80bc052011), (199,0x5540e203f01e007c01780a403a019), (207,0x3811abcaa81c403c818405e0290100074032011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1338035804ce18ce0133823d804ce0cde013381e7804ce02be0133840e804ce103e01338237804ce08d601338233804ce08c60133822f804ce0266018f803a8063e1216018f83458063e1272018f81fe8063e0b8e018f83d08063e0826018f83738063e00be0700809ac303c026b03e9009ac11ec026b0407009ac1e74026b092b009ac07b4026b047f009ac11f4026b051d009ac15ec026b05e7009ac02240ca101338607804ce0026013384a1804ce1256013380f6804ce08fe0133823d804ce0f82013383e1804ce0bce013383cd804ce0be60586807ec303c01fb0477007ec16e401fb00a3007ec024c01fb006b007ec317401fb09fb007ec077401fb092b007ec0bdc01fb02b7007ec1d3c01fb0185007ec243401fb0a0b01604030e181e00c380518030e012600c380098030e128600c3823f8030e00d200c383ce8030e18ce00c3862e8030e125600c380f68030e090200c3823e8030e08f600c383048030e182a00c3807e8030e0cca00c380c28030e031200c380998030e157200c381f48030e0fde00c382c88030e08c600c382338030e08d600c382378030e07b200c38061804d60e52013583bb804d60cd6013585ec804d60a860135822e804d6090601358024804d610c6013582dc804d60aa20135856d804d60afa01358104804d610ee0a428061c303c0187092b0061c03f4018701850061c024c018700a30061c07b4018701330061c2ae4018705910061c118c018704670061c11ac0187046f0061c0fa401870c670061c3054018700130061c01ac0187070d0061c030c026b0bd9009ac150c026b0483009ac01d4026b09c904f84030e181e00c380498030e014600c384958030e03da00c383ce8030e026600c383868030e158e00c3807e8030e030a00c3855c8030e0b2200c382318030e08ce00c382358030e08de00c382588030e08fe00c380348030e18ce00c381f48030e16d600c383f78030e08f600c382038030e18ba00c383328030e182a00c383048030e002600c380358030e10ce00c384248030e18ee00c3824d8030e0f4a00c3820e8030e10f600c382fd8030e07f600c381fe8030e0b8e00c382668030e153600c386048030e0fe200c383e18030e008200c382b58030e0a8200c3804e8030e118600c38061812aa02670c0f0099c03f40267074f0099c3174026706650099c319c02670c150099c028c026700930099c004c0267006b0099c27ec026701dd0099c11fc02670133009ac282c026b055d009ac19e4026b013500c7c2634031f02b500c7c0bec031f09410486404ce181e0133862e804ce13f601338393804ce12560133807e804ce030a013383a7804ce0cca01338633804ce182a01338051804ce01260133824e804ce057a013385a1804ce08ca013380a7804ce16ea01338234804ce08e2046c807ec303c01fb0c67007ec305401fb00a3007ec024c01fb0013007ec250c01fb047f007ec01a401fb079d007ec01ac01fb092b007ec07b401fb047b007ec04c401fb0407007ec0fa401fb0119007ec1fbc01fb0165007ec11bc01fb070d007ec11ac01fb0467007ec118c01fb045f007ec04cc01fb0bd9007ec150c01fb0483007ec1ec401fb0049007ec01d401fb081f007ec154401fb090b007ec1a4401fb0939007ec169c01fb0401007ec03f4031f0af700c7c017c0e0101338607804ce02620133808c804ce08de01338235804ce08ce01338231804ce08be01338049804ce014601338495804ce03da013383ce804ce02ca01338386804ce158e013381f4804ce08f601338203804ce18ce01338304804ce0026013384a1804ce08fe01338034804ce00d60133862e804ce10ce01338424804ce11da013380b8804ce077e013383dc804ce11f60133820e804ce0bf6013381fd804ce07fa013383cd804ce11d2013382e3804ce0f42013383e1804ce0ad601338328804ce082e0133802f8169202630c0f0098c01ac026306230098c11c40263046d0098c11a4026304650098c1184026307550098c319c02630c150098c1824026300a30098c024c02630c5d0098c27ec026308eb0098c1c9c026302f30098c0bd4026302f90098c1dfc0263045f0098c21ec026307950098c118c0263048b0098c0ba4026304670098c11ac0263046f0098c12c402630af9053b4028e181e00a380498028e00d600a3862e8028e03ba00a384958028e014601318098804ce11e2013380b7804ce025e01338192804ce030203148097c303c025f0c5d0097c0774025f006b0097c23c4025f07830097c05bc025f01710097c319c025f092b0097c07b4025f0c150097c04bc026701810099c06140267030f0099c0c4c0267049f0099c16240267014f0099c119402670b6f0099c11a4026704710236404be181e012f8633804be182a012f862e804be03ba012f8035804be11e2012f83c1804be08be012f8231804be08ce012f8235804be08de012f80b7804be08f6012f8203804be1256012f80f6804be11d6012f823e804be0622012f8191804be119a012f8559804be02fa012f820e804be019a012f80a7804be025e013380998063e060e018f8557814fa02630c0f0098c01ac0263092b0098c04c4031f047700c7c06a4031f018f00d5c1cb40357018104ea406a6181e01a9823b806a60b7201a9826c806a608e201a98236806a608d201a98232806a6133a01a981d0806a602fa037680c7c303c031f013100c7c11dc031f05b900c7c1364031f047100c7c11cc031f00a300c7c0fa4031f047b00c7c101c031f009300c7c1e74031f0c6700c7c3174031f092b00c7c2124031f048100c7c11fc031f047d00c7c016c031f000700c7c092c031f018f00d4c19940353018100d4c062403530a5300d4c0e640353046700d4c02c4035300bd00d4c02dc0353046b00d4c0e440353048900d4c0e2c0353046f00d4c12c4035305d700d4c21940353019f00d4c31640353048500d4c17dc035301ab00d4c1a6403530b2f00d4c1c740353009700d4c07d4035301a100d4c14740353049900d4c01240fbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x92b007ec0a8401fb0131007ec0614186500c386078030e014600c380498030e00d600c384958030e03da00c38061803f608ee00fd807e804ce1572013380998057e13aa015f80c281e2202670c0f0099c024c026700a30099c24ac026701ed0099c030c026700fd0099c2ae4026704770099c16e4026704d90099c11c40267046d0099c11a4026704650099c1e7402670c670099c31740267047f0099c1c340267013300afc199402bf018500afc294c02bf049d00afc119c02bf046b00afc11bc02bf09f100afc01d402bf007304ed404ce181e01338049804ce014601338495804ce03da013383ce804ce01860133807e804ce0e1a01338563804ce08ee01338009804ce12860133823f804ce00d2) (ReplayFast.packedGroup 2 0x1318607804c618ba013180ee804c6018601318035804c611e2013183c1804c608be01318231804c608ce01318235804c608de01318258804c602de013180b8804c6014601318049804c611d60131818e804c613c20131857c82aca01fb0c0f007ec317401fb006b007ec077401fb00c3007ec23c401fb016f007ec028c01fb0093007ec27ec01fb))))
def a5 : List (Nat × Nat) := [(81,0xe203f005e02c), (97,0xe203f005e01d), (126,0xe203f005e018), (151,0x7101f807d0160070032011), (152,0xaa81c407e03e01e002f), (154,0xaa81c409704600b002f0100074032011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1190097c291c025f05750097c29f4025f03ff0097c0fdc025f09a70097c02040ed5011986078046608fe0119801f804660f3a011984958046603da011984248046608f6011980328046600ce01198042804660ae2011981f58046609c2011983768137201fb0c0f007ec01ac01fb0667007ec265c045d00c386078030e01b200c382318030e08ce00c382358030e08de00c382588030e00d600c382408030e085a00c3823e8030e085600c382618030e08fe00c3823d8030e03be00c385a08030e16a200c380e28030e182e00c384bc8030e012600c38061803f60d6e00fd8241803f60b7200fd826c803f608e200fd8236803f608d200fd8232803f608c200fd824f803f6113e00fd8340803f613f607488061c303c0187006b0061c11f4018701df0061c2d3c018704810061c10b4018704c30061c10ac01870b410061c084c018709010061c16e4018704d90061c11c40187046d0061c11a4018704650061c11840187049f0061c227c018702470061c27ec0e91009386078024e00d6009382408024e085a009382618024e08fa009382158024e1682009380e28024e169e009385a88024e08fe0093823d8024e0936009382758024e11fa0093835b8261a00d70c0f0035c317400d701dd0035c01ac012700930061c03f4018708f10061c05bc018700c3008cc0c9402330985018d4030e181e00c380618046600d6011980498046618ba011980ee8046601fa01198478804660f06011984648046607ea011984638046608c2011983988046610b2011984218046602de011980b88046618ce011984958046603da0119860a804660232012f84c2804be0632012f85ed80c5a02330c0f008cc319c02330c15008cc030c0233006b008cc024c02330c5d008cc0774023300fd008cc23c402330783008cc2324023303f5008cc231c02330461008cc1cc402330859008cc210c0233016f008cc05c40233092b008cc07b402330323008cc2f6c063900fd8607803f6018600fd8049803f600d600fd8633803f618ba00fd84fd803f6125600fd80f6803f603b600fd807e8046608ee011982dc8046609b2011982388046608da01198234804660232012f8097804c6115e013184c2804c6103601318338804c604de01318250804c608be0be28097c303c025f092b0097c3174025f09fb0097c01ac025f00930097c03f4025f01190097c11dc025f01db0097c030c025f0c670097c07b4025f03af0097c2074025f09d50097c20fc025f01790097c11bc025f03770097c0a1c025f046b0097c2f8c025f04670097c118c08bd011986078046605ae011980bd80bda01fb0c0f007ec030c01fb0093007ec319c01fb092b007ec07b401fb0c15007ec03f4023303e9008cc0464025f09850097c0614025f012f0098c004c026301310099c2f64026705430099c0d8c02670065052d404c6181e01318097804c612560131808c804c6030a013184c2804c618ba01318332804c601fa01318633804c6182a01318304804c6018601318049804c618e6013181b0804c6083a0b708097c303c025f00930097c0464025f09850097c1634025f04670097c11ac025f046f0097c12c4025f05d70097c22bc025f0c5d0097c1994025f00fd0097c319c025f0c150097c01ac025f0c410097c2f6404d9011986078046601fa011980ed804660186011980498046618ce011984958046603da0119808c804be02ca012f8237804be08d6012f8233804be08c6012f8489804be025a012f822f82f8a01fb0c0f007ec319c01fb0c15007ec030c01fb006b007ec024c01fb08c7007ec118401fb0c5d007ec27ec01fb047f007ec11ec01fb0727007ec117c01fb08c9007ec118c01fb0467007ec11ac01fb046f007ec03f4025f06650097c22bc025f09850097c0b3c025f067f0097c0b54025f02d30097c053c025f00130097c21ec025f0c3f0097c2d5417a900fd8607803f618ba00fd84fd803f60e4e00fd822f803f608c600fd8233803f608d600fd8237803f6096200fd8035803f6012600fd8464803f618ce00fd860a803f6018600fd8495803f603da00fd817a803f613c200fd8466803f6029e00fd861f82f5a01870c0f0061c01ac018700930061c231c018704610061c3174018709fb0061c07740187092b0061c028c018700fd0061c030c025f08f10097c04bc026308590421403f6181e00fd8049803f6125600fd82fc803f608ce00fd8235803f608de00fd8258803f60bae00fd8035803f608ee00fd8337803f612fa00fd84c280dfa01870c0f0061c24ac01870c5d0061c27ec0187006b0061c024c018708c70061c028c018705f90061c119c0187046b0061c11bc018704b10061c175c01870c670061c3054018701190061c1994018709850061c06040187037d0061c2f64187100a386078028e0e4e00a3824f8028e02ea00a380c080b4201270c0f0049c01ac01270c5d0049c07740127092b0049c024c014700a30061c250c018700c3007ec23c401fb016f007ec03f4026303250098c19dc026301850098c1ddc02630a0b0186403f6181e00fd807e804c618ba01318035804c603ba01318061804c611e2013180b7804c602e201318049804c60146013184a1804c618ce01318495804c603da0131860a804c60262013383d5804ce0eee013380c2804ce0266018f80af8063e186a018f84918063e07de018f85ed80c0a02bf048300afc254c02bf05b900afc118402bf04d900afc119402bf047100afc11b408d101338607804ce00d60133862e804ce03ba01338061804ce11e2013380b7804ce0262013383d5804ce18ce0133860a804ce02e201338051804ce15520133861a80c7a02630c0f0098c319c02630c150098c03f402630c5d0098c0774026300c30098c01ac026308f10098c1e0c0263016f0098c05c40263047f0098c028c026300690098c024c0263079d0098c23ac0263092b0098c282c026301310099c06140267049d0099c0c14026703090099c0c2c026704650099c21ec0267014f0099c11a402670b350099c11c408d9) (ReplayFast.packedGroup 3 0xc0f007ec079401fb04b1007ec07ac01fb006b007ec120401fb042d007ec11f401fb042b007ec24ac01fb0093007ec216401fb0195007ec142c01fb00fd0097c04bc026302830098c0894026304370098c28c40263075b0098c141c026301670098c1e440263086104af404be181e012f8035804be0cce012f8446808aa01fb0c0f007ec24ac01fb04b1007ec024c01fb0195007ec216401fb047b007ec016c01fb0405007ec076c01fb079d007ec07b401fb047d007ec10ac01fb04c3007ec120401fb047f007ec1adc01fb00fd0097c17d4025f049b0097c1e94025f02250097c11c4025f087b0097c2d1c025f046d0097c0904025f04690097c2d2c025f04650097c09d4025f04610097c2554025f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9010098c091c026305b90098c1b4c02630c3b0098c1b5c026307bf0098c310c0263079702e7404be181e012f80a8804be08f6012f823f804be0902012f835b804be00d6012f8495804be03da012f8475804be02fe012f8334804be0f0a012f819f804be08f2012f82dc804be0da6012f861d804be0dae012f83df804be1886012f83cb8173a01fb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1510098c11ec0263047f0098c1204026306b70098c01ac026302130098c24ac026301ed0098c10b40263047d0098c10ac026308eb0098c130c02630b410098c2d3c0263) (ReplayFast.packedGroup 0 0x98c303c0263))))))
def a6 : List (Nat × Nat) := [(53,0x3880fc), (73,0x1bb43880a0038818005e029), (81,0x17e816209803800b8058018), (97,0x1c403880bc0580290108074030010), (126,0x1abc3880f0038818005e0290100074030010), (140,0x5540e204a409a02f014808003e01d), (151,0x1abc38809e04881e40e206101780b005201d), (152,0x6af2aa071014009e04801e40e206101780a403a010), (175,0x55507c02700f001c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed850f803b608ca00ed8234803b608da00ed8238803b60bea00ed83ce803b611d600ed823f803b608f600ed8108803b6081200ed8097803b602e600ed82cf803b6047600ed8454803b6007e00ed85db803b604c200ed8076805d6024a01758506805d60aa60a808076c303c01db047b0076c102401db04710076c136401db05b90076c17d401db079d0076c01ac01db02130076c24ac01db01ed0076c120401db042d0076c23ac01db04c30076c212401db047f0076c11f401db09010076c11e401db08ff0076c06fc01db07790076c097c01db0ab70076c141401db00b50076c039c01db01230076c03ac01db00ed00bac081c02eb058100bac26bc02eb09ad00bac2384087901738607805ce0bfe0173822e805ce08f601738204805ce04220173826c805ce0b72017383ce805ce11d601738495805ce08fe017380be805ce0b3a01738339805ce1152017385db805ce04a2017380b8805ce024a01738506805ce0aa60a8080b8c303c02e3092b00b8c05f402e3006b00b8c084c02e304c300b8c120402e3047d00b8c096c02e3090100b8c06fc02e3077900b8c257c02e301bb00b8c06dc1239012f8607804be00d6012f8495804be0986012f8240804be08f6012f80bf804be02c2012f8503804be0cd2012f846a804be064e012f81af804be15d6012f809f825ba01fb0c0f007ec287c01fb0465007ec11a401fb046d007ec11c401fb05f5007ec01ac01fb0c17007ec264401fb08d5007ec08e401fb08df011d4030e181e00c3806c8030e08c600c382338030e08d600c382378030e03b600c380f58030e00d600c384958030e03da00c382408030e085a00c3823e8030e085600c3823d8030e03ca00c382028030e00b600c38061803f601fa012f8097805c602e201738285805ce02e6017584fd805d604560175833f805d6038a0175821b805d6113601758518805d608c201758284805d6045e01758288805d608ca01758101805d6020a017580a6805d6044201758234805d6017601758236805d60a4e017583ac805d608e2017581fc82e1a02e70c0f00b9c07f402e7006b00b9c084c02e7048100b9c10b402e7047d00b9c10ac02e704c300b9c05cc02eb04c500bac120c02eb0b4900bac229c02eb043700bac28c402eb050900bac141c02eb016700bac1e4402eb086104af405ce181e01738235805ce08de01738035805ce090201738216805ce08fa01738215805ce0b720173826c805ce08e201738236805ce08d201738232805ce182601738230805ce091201738340805ce1836017380e2805ce086e017385188144202e30c0f00b8c1e7402e3006b00b8c24ac02e301ed00b8c120402e3047f00b8c11f402e3047b00b8c05fc02e3066900b8c197c02e3063500b8c0ea402e302c900b8c085c02e3089300b8c041402e309fb00b8c16e402e3033d00b8c136402e300dd00b8c11c402e307f900b8c11b402e307d300b8c11a402e3008d00b8c119402e3052b00b8c255c0ff5012f8607804be01b2012f8231804be08ce012f8235804be08de012f8061804be01fa012f80f2804be03d6012f8035804be1256012f80f6804be0986012f8240804be08fe012f823e804be08f6012f835b804be02a2012f8097805c613f601718098805c60a1601718117805c60cfe017180e1805c608c201718232805c608d201718236805c608e2017185dc805c60446017184c5805c60ef2017180d8820b202630c0f0098c01ac0263092b0098c05fc026306690166404be181e012f806c804be08c6012f8233804be08d6012f8237804be0186012f807e804be02a2012f823d804be08fe012f8240804be0d6e012f80f2804be03d6012f8035804be0426012f8495804be025e01318285804c6026201718482805c612020171823c805c610ae017180df805c6029e017180b7805c602ca0171826c805c60b7a01718238805c6101a01718236805c60e2e01718234805c608ca046080b7c1c5402df0219040640596181e016584758059608f6016582028059601f2016580a8805960ace0165802d805960f3a016584958059603da0165823f80596007e0165809980596024201658042805960142016584da805960aea074a8099c303c0267047b0099c11fc026704810099c1adc026704790099c23ac026704050099c03e4026701510099c159c0267087b0099c1e740267006b0099c084c0267092b0099c07b4026704c30099c11f4026707d90099c1efc0267074b0099c07fc026705530099c310c026709330099c04a4026709af0099c24740267091b0099c0664092d01318607804c602a20131807c804c608f60131823f804c609020131835b804c603fa013180ed804c600d601318109804c61256013180f6804c611d601318261804c608fa01318098804ce032a01338099805961212016581238059608c2016582328059608d2016582368059608e20165826c8059612f6016585dc805960b72016580fb80596047e0165847f8059611b2016583bc8059609fa016584168059602e605b08099c303c0267047b0099c1014026708eb0099c0544026700f90099c24a40267047f0099c04cc02cb0c3b00b2c1a4c02cb06d700b2c034402cb0a4700b2c0ffc02cb03f700b2c138411e901338607804ce08fe0133801f804ce11d60133823d804ce080a0133807c804ce0ace01338240804ce0d6e0133802d804ce0f3a01338035804ce1256013380f6804ce0b720133823c804ce037e013380a7804ce02660165809080596010a0165805080596136a016582ba81d2a02670c0f0099c23ac0267047b0099c1014026700f90099c159c0267087b0099c1e740267092b0099c07b4026708670099c21240267047f0099c11f4026707bf0099c04cc02cb006700b2c1d2c02cb055300b2c1bac02cb008d00b2c0fac02cb04e1041b4053e181e014f80358053e11d6014f823d8053e0402014f82748053e041a095e8099c303c0267047b0099c016c026704050099c1e740267092b0099c07b402670a470099c15d402670a7d0099c0fdc134d) (ReplayFast.packedGroup 3 0xa0501134030e181e00c380ed8030e03d600c380358030e042600c384958030e03da00c382408030e085a00c3823e8030e085600c382618030e018600fd850f803f618d200fd8232803f60cce00fd84fd803f608d200fd8236803f608e200fd826c803f6175200fd82fa803f60b7200fd807e8059e01da016782628059e10a6016782418059e140a016780978059e0a160167811d8059e0bca0167806e8059e04ba0167805d8059e16360167839e8059e089a0167829b8059e01a201678062816da025f0c0f0097c01ac025f04370097c1204025f042d0097c11f4025f04c30097c2d24025f042b0097c28c4025f075b0097c141c025f01670097c1e44025f086104af403b6181e00ed80ed803b601fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x167807e8059e0936016783118059e08e2016782368059e08d2016782328059e13c20167840e8059e00d6016784758059e1256016780bf8059e0cd2016781638059e07460167824f8059e16ae016784fd8059e15f60167838f8059e135207fa807ec303c01fb006b007ec120401fb042d007ec11f401fb042b007ec130c01fb01c7007ec199c01fb) (ReplayFast.packedGroup 1 0x16786078059e04220167806c8059e08c6016782338059e08d6016782378059e0962016780618059e0eaa))))
def a7 : List (Nat × Nat) := [(97,0xe203c00e202f0160074030010), (118,0x7101c009e04001e40e202f01600a003a010), (126,0x3880f007081c0030010), (151,0x1c408003e415a099), (152,0x38809804881f8058018), (153,0x3b59c0cd0e1c409701e40e206603080bc05201f), (167,0xe204001f40ad04001e40e2067), (178,0x3b59c0cd0e1c403c81c40cc06101780a403e01d), (179,0x1c407802440f202f0160074030010), (183,0xaaa09e048008803c010), (184,0x3b5871019e0ad04801f8050010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed008ec130c023b047d008ec070c023b0857008ec2d3c023b01bf008ec2434023b014f008ec0f6c023b05b9008ec05e4023b011d00bdc113c02f7020900bdc12f402f70933048e405e6181e01798475805e608f601798204805e602a20179807c805e60ace0179843d805e600b601798495805e603da017982ba805e614fa0179825f805e6089e0179809081efa00c30c0f0030c11ec00c3005b0030c24ac00c301ed0030c307400c30b270030c2f1400c30061028040596181e0165807c8059608f60165802d8059600b201658060805960812016583ce8059600d6016584958059603da016584248059608fe0165800f80596007e0165859f80596189a016583298059602ca01798237805e602ea01798235805e608ce01798231805e608be0179838c805e6137601798625805e608ba017984cf805e6148e01798305805e617ce017980f0805e603ce017980e681f2202cb0c0f00b2c11fc02cb003f00b2c007c02cb047b00b2c102402cb08eb00b2c054402cb00f900b2c24a402cb048100b2c1adc02cb005b00b2c016402cb00c100b2c07f402cb021100b2c24ac02cb01ed00b2c2fa402cb0bbf00b2c05e402cb045f00b2c118c02cb046700b2c11ac02cb016500bdc11e402f705b900bdc314402f70067052c40596181e016580a88059600d601658240805960386016580df80596029e016580b2805ee09b2017b8246805ee1142049680b2c05940b7101798607805e601820179802c805e6109201798495805e603da0179823f805e6007e0179800f805e60ca601798626805e60f3a0179807c805e608f601798204805e6167e01798475805e602a2017982b3805e600b60179823e805e60e3201798490805e6137601798625805e608ba017984e0805e6133e0179808d820da01870c0f0061c02740187079d0061c01ac0187092b0061c07b4018708eb0061c11fc0187047b0061c030c02f3017300bcc1c9c02f3084100bcc119402f3046900bcc11b402f3047100bcc136402f3061300bcc2ea402f30c6f00bcc17d402f3074d00bcc16e402f3044500bcc11e402f3005100bcc2e9c02f30a9500bcc07fc02f3014705d8405ce181e0173844e805ce08c601738233805ce08d6017380ed805ce00d601738495805ce03da0173823e805ce085601738261805ce0cce017384fd805ce0bea01738238805ce08da01738234805ce08ca01738420805ce0e3e0173860b805ce1696017385f68123201870c0f0061c0844018701d10061c1e74018701eb0061c24ac018701ed0061c12040187047f0061c11ec018701e50061c016c018706b70061c03e40187050b0061c030c02e7072700b9c117c02e7046300b9c119c02e7046b00b9c11bc02e704b100b9c024c02e701df00b9c065402e7017300bcc0bac02f3067900bcc0bc402f3087b00bcc05e402f7016700bdc0b8402f7010700bdc008402f700b300bdc2c9c132501738393805ce08be01738231805ce08ce01738235805ce08de01738035805ce0902017384cb805ce08f201738391805ce183e017380f8805ce017e0173805c805ce01660173816e805ce05be01738173805ce034a017380d9805ce1756017384b3805ce087608808061c303c018701d10061c07ac0187092b0061c07940187050b0061c11ec0187047f0061c1204018706b70061c08440187006b0061c084c018701ed0061c199c018709fb0061c030c02e7017300bdc25e402f7045300bdc0d3c02f7072b00bdc0d2c02f7045f00bdc21ec02f7046300bdc119c02f7046b00bdc11bc02f704b100bdc05e402f7016700bdc0d1402f7010700bdc008402f700b300bdc2fe4178901798607805e609620179824d805e60b7201798240805e600d6017980df805e603a2017980f5805e61256017980f2805e60a160179807c805e608f60179823f805e60d6e0179802d805e60812017983ce805e60426017980f6805e611d601798261805e610ce01798424805e608fa017980a7805e602f2017b84d0805ee0ed2017b8042805ee03fe017b8375805ee1266017b81f5805ee123a017b82e3805ee0412061a80bcc303c02f3047b00bcc016c02f3079d00bcc24ac02f301ed00bcc11fc02f307bf00bcc048402f3008500bcc028402f309b500bcc21b402f308c100bcc0104099901738607805ce018601738035805ce0cce017380ed805ce08fa01738215805ce0986017385a5805ce02ea01738258805ce02e60179824d805e608f205b880bac303c02eb092b00bac07b402eb046f00bac165402eb046b00bac2fb402eb046700bac118c08bd01738607805ce08fa01738215805ce0986017380ed805ce169601738513805ce0bea01738495805ce03da01738258805ce02ce0173850c805ce189a017385f4805ce12a201738246805ce08be01738235805ce08ce046280b3c303c02cf021700b3c01ac02cf04c300b3c120402cf047d00b3c2f2402cf077900b3c06c4105900c386078030e13f600c380358030e0cce00c381098030e090200c382168030e08fa00c382158030e098600c380ef8030e182e00c3822982d02013b0c0f004ec01ac013b0213004ec0364013b0463004ec119c013b046b004ec11bc013b04b1004ec175c013b00c3004ec1d54013b05bb004ec027402cf07b100b3c20ac02cf0a3500b3c18d402cf012f011340276181e009d806c8027608c6009d82338027608d6009d8237802760962009d8061802760eaa009d807e802760936009d823d802760c46009d82388027608da009d82348027608ca009d850f8027600b6009d82028027608c2009d84f0802761256009d80f68027611d6009d80b380276044e009d84e88027613f6009d8121802761832009d8369802760dae009d834780276013a0173826d805ce01e201738093805ce0fba017383cb805ce080201738067814c2013b0c0f004ec11fc013b003f004ec11ec013b005b004ec1014013b079d004ec07ac013b092b004ec07b4013b0849004ec01bc013b04d7004ec1374013b0415004ec1e2c013b045b004ec02740c41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17b823f805ee007e017b83ce805ee00d6017b8495805ee03da017b8240805ee08fa017b823d805ee02f6018f80738063e01d6018f83268063e0cba018f80fd8063e0412055e80bdc303c02f7048100bdc01ac02f701bf00bdc070c02f70ba100bdc123402f701b300bdc228402f704f300bdc125c02f701f900bdc036c0899016586078059600b2016580608059608f6016582048059603a2016580f5805961256016582408059608fe016580f2805960d6e0165807c805960a16016580b2805ee00c2017b808e805ee0e46017b84fd81cba023b0c0f008ec23ac023b047b008ec1024023b0151008ec03e4023b0567008ec21ec023b047f008ec1204023b06b7008ec01ac023b0213008ec24ac023b) (ReplayFast.packedGroup 2 0x666181e0199802c806661256019980f68066608de019980fe806660182019985f48066602a20199823f8066614d60199801f80666003e01998108806660f3a019984758066602fa019980bd80666031e0199857f806660cd60ace80c7c16e4031f047900c7c0374031f0a3302d5405ee181e))))
def a8 : List (Nat × Nat) := [(48,0xaa81c4034014007002f014808003a011), (78,0x7101e002f0160074030010), (97,0x1c407801e40e206001780b003a018), (142,0x2aa87101fe0ad03c81c40c205001780a403c018), (178,0x3880f003c81c40c202f0148074030011), (179,0x6ed0e203fc1f00cf05682040e2060), (185,0x1c404c81c40c002f01600a003a011), (186,0x6ae0e203300e202f010007c03a011), (188,0xe061c409401e40e2066030814005e029), (189,0xd0e1c407f83e015a080030814009802f010007c03a00e), (199,0x1c0c3880fe03c81c40c203e010007c03400e), (204,0x1a1c3880ad03c81c40c202f014007c03a011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0075c016401d7006b0075c045401d700eb008dc07140237089b008dc04bc0e4500eb8607803ae00b200eb800f803ae08fe00eb801f803ae08f600eb802d803ae022a00eb8429803ae018200eb8626803ae13ca00eb8432803ae00d600eb8240803ae090e00eb80e1803ae037e00eb808d803ae02ea00eb80d9803ae114200eb8279803ae0b1e00eb80fc803ae01b600eb83ec803ae01d6044c808dc303c0237001f008dc0164023701fd008dc24ac023701ed008dc2fa4023708cf008dc05ec0237045f008dc11ac02370467023140456181e011583ce804561256011580f680456020a0115806e804560ff205aa8019c303c0067007d0019c0274006701d10019c07ac0067006b0019c12040067042d0019c11f40067042b0019c24ac0067047b0019c02ac00670033008ac25e4022b045f008ac118c022b0467008ac11ac022b046f008ac12c4022b0115008dc079402370405008dc024c0237050b008dc0654023700ad008dc044c02370679008dc0bb402370437008dc28c402370509008dc144402370203008dc0b64023700bf003040456181e011580198045612f20115803e80456013a01158035804560426011584958045602e60115847180456088a011582328045618de011582348045608e2046c8089c303c0227006b0089c12040227042d0089c11f40227042b0089c130c0227088d0089c2d14055900ad8607802b600d600ad8333802b613f600ad809780d3200670c0f0019c01f40067009d0019c01ac006702130019c02b400670ba90019c11c40067046d0019c11a4006704650019c00cc022701730089c238c0e4d00338607800ce175200338238800ce08da00338234800ce08ca00338230800ce042e003380ee800ce0156003380e8800ce03b6003380f5800ce1256003380f6800ce08fa00338215800ce0986003380f2800ce0a16003380198044e189a011380618044e1696011384538044e02ea011380978044e17d203b48061c303c0187006b0061c199c0187088d0061c0a540187095903bb400ce181e0033823d800ce00b60033800f800ce0f3a00338495800ce03da00338089800ce022a00338323800ce132600338040800ce010a003380198030e0d5200c381ff8260a015b0c0f0056c11fc015b003f0056c007c015b00ab0056c01ac015b092b0056c07b4015b08490056c11f4015b047b0056c289c015b06670056c2234015b09eb0056c1c9c015b04d30056c0b24015b05b90056c117c015b09e30056c05f4015b09970056c118c015b07b70056c0afc015b04670056c0414015b06db0056c1014015b046b0056c191c015b046f0056c0204015b00830056c051c015b01210056c0214015b0bc70056c2ccc015b07fd0056c149c015b03ed0056c00cc130500ab8607802ae00d600ab8240802ae085a00ab823e802ae085600ab8261802ae03be00ab8028802ae168200ab85a8802ae038a00ab8176802ae13f6034c803ec303c00fb009d003ec23ac00fb092b003ec030c00fb01fd003ec030400fb0151003ec016400fb0165003ec039c00fb0979003ec210400fb0465003ec11a400fb046d003ec11c400fb0a97003ec063c00fb059f003ec01f4015707370055c27ec13b1007d8607801f608e2007d826c801f60b72007d823c801f600d6007d8109801f61202007d8309801f600b2007d80a8801f60182007d823d801f60812007d8495801f603da007d8475801f60986007d8240801f608fa007d808d801f600fa00ab82cb802ae0cc600ab8450802ae0ac200ab82cc802ae041a00ab8083802ae09d200ab85fc802ae126600ab8306802ae116200ab848d802ae07c600ab83cc802ae03f600ab8056802aa031f0c0f00c7c24ac031f017d00c7c063c033307a700ccc27ec0ef9018f86078063e1256018f80be8063e0b3a018f80a88063e0902018f80358063e08e2018f826c8063e0b72018f823c8063e037e018f81098063e1202018f80a78063e0c26018f80608063e08f6018f82048063e11d6018f82618063e08fa018f808d8063e00fa018f82cb8063e0cc6018f82b08063e031e019984998066608760199833d8066610ee091a803ec303c00fb0059003ec054400fb00c1003ec11ec00fb0409003ec1e7400fb092b003ec07b400fb08eb003ec11fc00fb047d003ec035400fb0015003ec1f6c00fb0047003ec01f4033300e300ccc1d7c0333054f04d74063e181e018f84fd8063e1256018f80be8063e0902018f80358063e037e018f802c8063e0182018f823d8063e0812018f80f68063e11d6018f823e8063e0366018f84508063e0ac2018f83788063e09e6018f81968063e0852018f821d8063e0d42018f80d18063e020e018f85fc8063e0652018f84dc8063e0396060c808dc303c0237006b008dc24ac023701ed008dc212402370021008dc171c02370599008dc0fac02370455008dc287402370a7b02cb4039e181e00e7844e8039e08c600e782338039e08d600e782378039e00b200e780a88039e018200e781088039e0f3a00e784958039e03da00e784758039e08fe00e7800f8039e007e00e785358039e033200e780738046e08e2011b82368046e08d2011b82328046e1082011b808d8063e031e01ab857f806ae0f0a0ace808dc303c02370059008dc24ac023701ed008dc11bc023701fd008dc030402370be9008dc1e7402370211008dc05440237001f008dc11fc02370a6b008dc039c0237048d008dc21240237003f008dc194c0237006b008dc23ac02370481008dc11ec023701c3008dc215c023701a9008dc228402370561008dc24dc0237020d008dc041c023709a5008dc13a402370083008dc046c035709b700d5c2484035709bb00d5c192c0357070904424039e08fe00e7801f8039e174200e784798039e01ce052880d4c303c0353005900d4c24ac035301ed00d4c11bc035301fd00d4c030403530be900d4c11fc0353003f00d4c1e740353006b00d4c1ffc03530ba100d4c1234035308a100d4c125c0353010700d4c26940353004d00d4c020c1311) (ReplayFast.packedGroup 3 0x1eb0075c01ac01d7092b0075c11ec01d701e50075c2ef401d70c4d0075c142c01d709e50075c219401d700eb008dc085c0237014d008dc2ea4023709ff008dc229c0237012f008dc121c0237011b00acc05d402b308a100acc163c02b307d900acc020c1349011b86078046e0902011b80358046e037e011b82388046e03ba011b80ed8046e114e011b84958046e03da011b82168046e0986011b826f8046e17d2011b84678046e08be011b82318046e08ce011b82358046e0912011b82468046e0bda011b80d98046e0cc6011b82b08046e176a011b82798046e084e011b83e48046e0326011b80d18046e02b205568075c303c01d700c10075c313401d7047b0075c016c01d7047f0075c00fc01d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5900acc07b402b301fd00acc030402b3046f00acc2fa402b3047f00acc00fc02b3001f00acc1e7402b3048300acc05ec02b305b900acc0dec02b305ab00acc2c0c02b3004d02644046e181e011b80358046e038a012e8075c303c01d7047f0075c00fc01d7001f0075c077401d700590075c030401d701fd0075c074401d701db0075c1e7401d7) (ReplayFast.packedGroup 0 0xacc303c02b3092b00acc05f402b3))))
def a9 : List (Nat × Nat) := [(25,0xe203c00e206001780b003a018), (62,0xe203c00f207101780b003a018), (85,0x7100f00600108074030011), (86,0x7102000ad04c81e00c001e), (97,0xba45550e203840f0018), (115,0x388079038818405e02c014007c03a011), (117,0x7101e0078038818405e02900f8074030011), (137,0x7102000e104c01e003c018), (138,0x71010007f038818405e026010007c03400e), (141,0xe203e415a099), (172,0x6870e203e015a08003c01c40c202f014007c03a011), (212,0x34395503880ff07c02000e2061017807c03a011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1398607804e608f601398204804e600b20139800f804e61256013980f6804e600b601398365804e608fe0139801f804e600d601398475804e6189a01398058804e6016e01398075804e60d1e013983cb804e60272016582ca805960b1e016584508059602ca0173823c805ce024a0173806e805ce10d6017385ae81fca02cb092d00b2c207c18a5013983aa804e60962013984f0804e60da6013983e88136a01d70c0f0075c1e7401d7092b0075c07b401d7047b0075c019c01d700850075c1bb409b900518607801460066005183118014608e2005182368014608d2005182328014608c2005183aa8014600d60051824080146085a0051823e801460856005182618014600fa00518028803ae12f200eb822f803ae08c600eb8233803ae08d600eb8237803ae096200eb84f0803ae093600eb82ed803ae038e00eb8333803ae168a00eb83898134a00fb0c0f003ec188c00fb0471003ec11b400fb0469003ec119400fb006b003ec24ac00fb0841003ec1c9c00fb0667003ec0db400fb08df01c940146181e0051804e8014600a2007d823f801f6007e007d800f801f608f6007d8204801f60066007d8311801f608e2007d8236801f608d2007d8232801f608c2007d80e8801f60f3a007d80f5801f600d6007d8495801f603da007d8424801f603ca007d802d801f60a16007d8365801f600fa00eb8052803ae0cce00eb84cb803ae056600eb817c803ae026e00eb838b803ae024a00eb824a803ae0d7600eb84cf803ae00da00eb8328803ae0cb200eb809c82d72014b0c0f0052c11ec014b005b0052c0144014b047f0052c00fc014b001f0052c076c014b079d0052c24ac014b01ed0052c11f4014b042b0052c130c014b07a90052c1ee4014b0b4b0052c3134014b03b30052c0054014b01190052c2aec014b0a790052c17c4014b00810052c01b4014b056d0052c029c0d4d007d8607801f608f6007d8204801f6013a007d8028801f6003e007d8495801f603da007d802d801f60d96007d80e8801f603d6007d80f2801f60a16007d823f801f6007e007d8019801f60c46007d8238801f608da007d8234801f608ca007d8230801f60f3a007d8035801f611d6007d8424801f608fa007d803e802960cce00a584cb80296056600a5817c8029605e600a58624802960e2e00a58092802960db600a584a58029610f600a5823180296092a00a5835d80296091600a5823380296133e00a58235802960ca200a5823780296010a00a58258802960f2e04da803ec303c00fb047b003ec016c00fb0051003ec11fc00fb003f003ec007c00fb01db003ec1e7400fb092b003ec07b400fb047d003ec10ac00fb08eb003ec130c00fb07a9003ec1ee400fb0b4b003ec0ecc00fb0015003ec046400fb0abb003ec1a3c00fb0a79003ec1e5c00fb05f1003ec169400fb006d003ec02940ad900338607800ce013a003380e8800ce03d600338035800ce042600338495800ce03da0033803e800ce006600eb8060803ae00b200eb80758059612f2016580b2805ce11c601738232805ce08d201738236805ce08e20173826c805ce1752017382dc805ce098a01738429805ce09060173858d805ce086e017380b9805d60a160175806b805d61396017582cd805d60ad2017580fa805d60a6a017583b9805d601a605b4806bc034401af00d70226405ce181e01738035805ce086e0173802c805ce090201738216805ce08fa01738215805ce1256017380be805ce023601738518805ce0a0e01738288805ce03ea0173815d805ce0b9a09ca80b2c303c02cb005900b2c030402cb01d100b2c07ac02cb006b00b2c120402cb042d00b2c11f402cb042b00b2c24ac02cb047b00b2c079402cb040500b2c142c02cb016500b9c071402e7043700b9c226c02e7011b00b9c28c402e7075b00b9c144402e7020300b9c018402e7072300b9c1e0402e7010500b9c05341821016586078059612f20165822f8059608c6016582338059608d601658237805960906016582dc80596183e0165826c805960b7a016583bb8059608e20165822e8059608da016582348059608ca016582308059612b6016584fd8251a01d70c0f0075c027401d700330075c016401d700c10075c07f401d7007d0075c074401d701db0075c07ac01d7006b0075c24ac01d701ed0075c212401d704810075c11fc01d701dd0075c007c01d7003f0075c194c01d700eb00b2c227402cb046300b2c119c02cb046b00b2c11bc02cb04b100b2c2fa402cb05d700b2c045402cb021700b2c053402cb0ba900b2c27fc02cb08a700b2c11c402cb048d00b2c16e402cb046d00b2c11a402cb046500b2c210402cb08bf00b2c1b4c02cb015900b2c125c02cb0a1d00b2c1edc02cb011b00b2c158c02cb050b00b2c070402cb079100b2c21a40ab501598607805660f3a015980f5805661256015980f68056608fe01598083805660f3209aa808ac303c022b089d008ac118c022b0467008ac11ac022b046f008ac11fc022b003f008ac007c022b01dd008ac0164022b01fd008ac0744022b01db008ac1e74022b01eb008ac01ac022b092b008ac07b4022b0481008ac10b4022b04df008ac11f4022b047b008ac0564022b050b008ac0594022b01c5008ac10dc022b089b008ac229c022b0961008ac1a6c022b011500b9c1e1402e7010500b9c16ac02e7008300b9c0504153d011586078045608fe0115801f80456003e0115802c804560182011583ce804561256011580f6804560ffe011580b9804560b560115808a805d60096017584cd822c202e70c0f00b9c016402e7092b00b9c07b402e7085300b9c0e0c02e705b9058740596181e01658237805960962016582eb80596003e016584958059603da016582408059608fe0165823e8059608f601658241805960b720165826c8059608e2016582368059608d2016582328059612ae016580d4805960da6016583fd805960f6e0165808282a7a02b30c0f00acc077402b301fd00acc076c02b3006b00acc056402cb01c500b2c046c114d) (ReplayFast.packedGroup 3 0x17382d4812a202cb0c0f00b2c04e402cb047b00b2c102402cb005900b2c007c02cb092b00b2c07b402cb005b00b2c1b2c02cb01d100b2c07ac02cb01e500b2c142c02cb047f00b2c00fc02cb021100b2c1e7402cb006b00b2c23ac02cb085700b2c059402e7046f00b9c11ac02e7046700b9c118c02e7045f00b9c312c02e7071900b9c26dc02e709bb00b9c1a3c02e7079700b9c117402e7087b00b9c267c02e7077700b9c122c02e7060b00b9c217402e7006f026d40596181e0165800f8059600b2016580fe805961256016580f68059613520165822f8059608c6016582338059608d6016580b2805ce17d2017a80b2c303c02cb062300b2c01ac02cb00b100b2c02dc02cb049700b2c22840e69))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x139823d804e608120139802c804e6003e01398495804e603da0139802d804e60d960139823f804e6007e013983ce804e611d601398424804e608fa0139809c8059613ca016580b2805ce0d0a01738092805ce01ba0173836d805ce1296017382d5805ce0d7601738435805ce0ff201738041805ce0282017381f3805ce021a0173842a805ce0ca2) (ReplayFast.packedGroup 0 0x4e6181e))))
def a10 : List (Nat × Nat) := [(25,0x7101e007101780b003a018), (40,0xe203c00f206001780b003a018), (62,0x7101e007003000b0050018), (82,0x3880f007001c00c002f014807c03a011), (107,0xb002000fe06102d814004001d), (117,0x5540e204a405e029010007c01c004), (138,0xe203c0100078038818405e02c014007c03a011), (156,0x7101e008003c81c00c202f014807c03a011), (172,0x6362aa071025c09e038813c05e004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6183ce8018600d6006184958018603da0061824080186085a0061823e801860856006184758018609860061823f80186144e006180e3801860cce006185028018604520061833f8018610f6006182308018608ca006182348018608da006182388018609b2006183a680186174a006181178018603fe006185c981e8a00a30c0f0028c01ac00a3047d0028c10ac00a304c30028c077c00a30b51060b400ce181e003380f4800ce0f3a003380f5800ce00d60033823e800ce085600338495800ce098600338424800ce09020033823f800ce08f6003380f2800ce14ae003381fa800ce0d6e003385c6800ce0a1600338523800ce0206003380b0800ce0cd20033803c800ce16a20033825a81aaa001b0c0f0006c01ac001b02130006c1204001b042d0006c11f4001b042b0006c24ac001b04c30006c11ec001b009d0006c00cc001b06230006c1d54001b04710006c11b4001b04690006c1194001b000d0028c014400c300590030c01f400c309790030c037c00c3045f0030c210400c3049f0030c118c00c304050030c119c00c3046b0030c11bc00c304b10030c207400c305bb0030c28d400c304830030c2d2400c304370030c28c400c3075b0030c144400c302030030c10fc00c300bd0030401f6181e007d804e801f600a2007d802c801f6001a007d8019801f60c46007d8238801f608da007d8234801f608ca007d83aa801f60f3a007d8035801f60426007d8240801f608fe007d800f801f600fa00ad844e802b611c600ad8231802b60e4e00ad8233802b608d600ad8237802b6096200ad840e802b60b7600ad851a802b610a600ad8241802b601ba00ad808d802b6100200ad81c3802b60ac600ad83c8821ba00fb0c0f003ec027400fb001f003ec014400fb0059003ec003400fb0033003ec074400fb01eb003ec24ac00fb01ed003ec11ec00fb01e5003ec101400fb005b003ec142c00fb06cb003ec029400fb0165003e40296026e00a5808d81eca00fb0c0f003ec11ec00fb0405003ec027400fb0051003ec016400fb001f003ec24ac00fb01ed003ec016c00fb06cb003ec074400fb01eb003ec079400fb050b003ec11fc00fb003f003ec003400fb0033003ec1e7400fb0849003ec11f400fb0907003ec313400fb00eb003ec02c400fb00bd003ec02dc00fb007d0052c0294015b00dd0056c25d4015b06db0056c2d74015b07f90056c0504015b07f30056c29fc015b010d0056c16a4015b08c10056c129c09c900a581e980296023602f8803ec303c00fb006b003ec226c00fb03bd003ec2284076d00518607801460066005180068014600960051804e8014603a2005180f5801461256005180558014600fa005184768014603ca005180ca801460a160051817480146014a00ac8025c303c0097006b0025c199c0097088d017a40036181e000d8019800360c46000d82388003608da000d82348003608ca000d804e800361256000d80f68003608f6000d8108800360812000d80288003600b2000d80068012e12f2004b822f8012e1082004b82318012e00b6004b82338012e08d6004b82378012e0962004b840e8012e13c2004b806f8012e009600d185ab80346027200d1860e8034201bf0c0f006fc1eb401bf09fb009b4012e181e004b82378012e0962004b82eb8012e13c2004b823d8012e00b6004b802c8012e0eaa004b83118012e0f3a004b84958012e03da004b84758012e009600df80688037e027200df83428037e129600df857d8037e0c5600df80a3814ea01a30c0f0068c11ec01a3005b0068c102401a3079d0068c24ac01a301ed0068c11fc01a300610068c2c9401a300f70068c03c401a3006f026d4012e181e004b82378012e0962004b82eb8012e13c2004b823d8012e00b6004b802c8012e0812004b83aa8012e0c46004b84958012e03da004b84758012e183a004b80168012e0272004b85828012e15f606848006c303c001b00590006c07f4001b047b0006c1024001b02110006c188c001b04710006c11b4001b04690006c1194001b07550006c1e74001b006b0006c084c001b092b0006c07b4001b047f0006c007c001b003f0006c037c001b089d0006c2104001b04630006c119c001b046b0006c11bc001b081d0006c2784001b09a90006c2c4c001b07fb0006c1b4c001b01270006c033c001b014b0006c2d5c001b01390006c2fa4001b048d0006c23fc001b04970006c2694001b06b90006c012c001b00910006c0344001b00d30006c147c001b05210006c15fc001b000d00b9c18040fc101398607804e600d601398058804e6016e0139824b804e61142048c8093c303c024f046f0093c007c024f00590093c07f4024f047b0093c1024024f006b0093c084c024f092b0093c07b4024f08eb0093c1204024f047f0093c2bf4024f0afb0093c27cc024f048d0093c2404024f04790093c0134024f08ff0093c1584024f04c90093c125c024f020d0093c1a4c024f00b10093c2a3c024f00d102264037e181e00df823f8037e007e00df800f8037e00b200df823d8037e081200df80e88037e0f3a00df80f58037e00d600df84958037e03da00df80f28037e00b600df82858037e0d9600df809c8037e042e00df80678037e029600df80b28037e13ca00df83428037e10ae00df80338037e01be012782378049e08d6012782338049e08c60127822f8049e18960127838c8049e136e012784dd8049e0d1e0127822e8049e10f6012783bb8049e133e012782458049e10ba0127835d8049e0c1601278093805ce00de04da806fc303c01bf0481006fc01ac01bf09e5006fc1a1401bf01bf006fc275401bf047f006fc00fc01bf0059006fc07f401bf0623006fc1e7401bf0213006fc24ac01bf01ed006fc26a401bf0be9006fc117c01bf0735006fc118c01bf01b3006fc23fc01bf0467006fc13cc01bf046b006fc07e401bf06b9024b4019e08fe0067801f8019e003e0067802c8019e0f3a0067862a8019e01be00678033814a202cb001f00b2c016402cb0c4d00b2c03ac18a9) (ReplayFast.packedGroup 3 0xc0f0030c003400c3092b0030c00cc00c30061004ec01f4013b05f5004ec1ca4013b0471004ec060c013b046d004ec2554013b0469004ec119408c1007d8607801f600d6007d8240801f6085a007d823e801f60856007d8261801f6038e007d8333801f6140a09d28030c303c00c3000d0030c11fc00c300690030c24ac00c301ed0030c014400c309710030c00fc00c301db0030c1e7400c3006b0030c120400c3042d0030c11f400c3042b0030c130c00c30ae50030c018400fb0217003ec2e0c00fb0a05003ec11c400fb046d003ec11a400fb0465003ec118400fb067f003ec199c00fb0b4b003ec09d400fb0be5003ec006400fb0077003ec021c00fb08e7032b40186181e00618028801860422))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x92b0056c07b4015b047f0056c2b94015b00690056c25c4015b003f0056c1e74015b047d0056c11ec015b005d0056c0224015b04cd0056c20dc015b000f03f140276181e009d80a88027600a2009d80f48027603d6009d8035802761256009d82408027608fe009d823d8027603ca009d802d802760d6e009d82858027618ae009d8334811e200c3) (ReplayFast.packedGroup 0 0x56c303c015b))))
def a11 : List (Nat × Nat) := [(6,0x3880f001780b003a018), (25,0xe203c00f207103000bc05a029), (37,0x3880f007081e00e0018), (40,0x1c403880bc04201f), (48,0x3880f003c81c40c002f00f8074030010), (51,0x1c404081840a202f014807c03a011), (62,0x5550e20384030010), (78,0x1c407801e40e206101780b405201f), (82,0x15543880f005681e00e0018), (86,0x2aa071005e02d013808003e01d), (111,0xaaa1c407801c003c018), (156,0x1ac0d0e1c407f81840a2011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13006dc01ac01b701ed006dc23ac01b704d9006dc184c01b70707006dc31bc01b705f5006dc2ebc01b70b87006dc199c01b7096b006dc2c2401b702a9006dc077c01b700bf006dc2bc401b702a7006dc051401b70147006dc1a1c01b70939006dc1ef4096500af8607802be0f7600af84bc802be08be00af8231802be08ce00af8235802be08de00af8258802be00d600af8240802be085a00af823e802be085600af8261802be015e00db823c8036e0b7200db824d8036e038e00db83338036e168a02ae8057c303c015f07bb0057c25e4015f045f0057c118c015f04670057c11ac015f046f0057c12c4015f006b0057c084c015f04810057c10b4015f047d0057c10ac015f04c30057c070c015f09310057c11c4015f046d0057c11a4015f04650057c1184015f00af006dc16e401b7049b006dc199c01b70b45033d402be181e00af8035802be10ae00af8109802be126200af8238802be08da00af8234802be08ca00af8230802be0e2e00af823e802be169e00af80ef802be0f7600af84bc802be08be00af8231802be08ce00af8235802be128600af803b802be004200af8030802be092e00af83bb802be13ce00af824a802be13f6072a803bc303c00ef079d003bc01ac00ef0213003bc24ac00ef01ed003bc11fc00ef0c01003bc2ff400ef048d003bc23fc092d006186078018600d60061823e80186169e006180ef8018608fe00618034801860f3a006184958018603da006184248018608f600618010801860036006182e380186092e006183a08018608aa0061845080186104e0061805c81232001f0c0f0007c0844001f000d0007c07a4001f01eb0007c01ac001f02130007c24ac001f01ed0007c1204001f042d0007c11f4001f042b0007c130c001f000f0030c25e400c3045f0030c118c00c304670030c11ac00c3046f0030c018400ef0151003bc01dc015f007b0057c1194015f04690057c11b4015f04710057c1364015f06110057c2bb4015f05b90057c2404015f04790057c2814015f050b0057c02b4015f00af006dc05bc01b709fb04e9402b6181e00ad8240802b600d600ad80df802b6085a00ad8261802b608fa00ad8215802b6140a00ad85a4802b608e200ad80f5802b6125600ad826f802b60b3200ad80568036e01b600e983bc803a602d600e980ae803a6105a00e983a38064a015f0c0f0057c0544015f047f0057c01a4015f079d0057c24ac015f01ed0057c2124015f00af0074c041c01d307f70074c2e8c14e900db86078036e090200db82168036e098600db823e8036e085600db85028036e08e200db80358036e0b3200db80568036e034e00db84c58036e18da00db8211816c201a30c0f0068c054401a3079d0068c24ac01a301ed0068c11fc01a300af0068c041c01a305bf0068c048414e900ad8607802b60c2600ad8308802b60c1e00ad826c802b602a200ad8035802b6125600ad80f6802b6047e00ad8450802b6047a00ad85c4802b6016a00ad807f802b6171600ad82608149200f70c0f003dc25e400f7092b003dc118400f70c27003dc127400f709fb003dc060c0cfd00778607801de0962007780f4801de03d600778035801de042600778495801de09020077823f801de08f6007780f2801de0d6e00778615801de0a1600778407801de1202065e8030c00cc00570c0f0015c00ac00c308590030c1f3400c302250030c27ec0481002b8607800ae12f2002b8035800ae0902002b8216800ae08fa002b8215800ae1256002b8261800ae1682002b85a8800ae11b6002b8238800ae08da002b8234800ae08ca002b8613800ae093a002b84fd800ae030602248007c303c001f047f0007c0034001f00690007c24ac001f01ed0007c0144001f00610007c0544001f009d0007c2374001f04630007c119c001f046b0007c11bc001f003b0007c30a4001f002b0007c003c00ef0479003bc041400ef00dd03164003e181e000f80a88003e08fe000f80348003e1256000f80f68003e00a2000f84b88003e007e000f823d8003e0812000f83ce8003e00d6000f84758003e08fa000f83348003e10ae000f803b8003e0112000f80458003e106e000f82a98003e0106000f83f18003e0c96000f8007827ba00ef0c0f003bc054400ef01fd003bc014400ef047f003bc00fc00ef079d003bc24ac00ef01ed003bc2cf400ef00db0068400ae181e002b804e800ae11ba002b8231800ae08ce002b8235800ae08de002b8028800ae0076002b8614800ae02a2002b80fe800ae1256002b80f6800ae08fe002b823e800ae08f6002b8015801de004600778013801de01d2007780f1801de07e20077803d801de00be00778044801de011600778324801de14c20077803b802b612de00ad80a081f4a00ef0c0f003bc11fc00ef0069003bc24ac00ef01ed003bc014400ef0971003bc077400ef0211003bc07a400ef01db003bc1e7400ef01eb003bc01ac00ef0213003bc11f400ef042b003bc130c00ef0481003bc11e400ef0901003bc19a400ef01bf003bc02b400ef08a7003bc301c00ef050b003bc22d400ef0489003bc081400ef0157003bc2dfc00ef0a9d003bc21c400ef0077007bc24bc01ef01fb02d6403a6181e00e980a8803a603fa00e98495803a603da00e9823d803a601a200e9823c803a6020a00e984b7803a6028e08308068c303c01a300510068c00ec01a3046f0068c11fc01a300690068c1e7401a3006b0068c24ac01a301ed0068c19a401a308570068c02b401a3046d0068c11a401a304650068c118401a307170068c22a401a3080d0068c125c01a303e50068c103401a305bd0068c228401a30ad70068c21ec01a3048d0068c130401a300ff0068c00640c3100ad8607802b600a200ad8035802b6125600ad80f6802b608fe00ad82cc802b6114200ad855b802b60b2e00ad807482f9200770c0f001dc11fc00770069001dc24ac007701ed001dc25c40077003f001dc1e740077047b001dc2b94007700ad001dc182c007706e7001dc00ec01a306b50068c003c0999) (ReplayFast.packedGroup 3 0x9b052a403a6181e00e9823f803a600d200e98495803a603da00e98424803a6090200e9823d803a60d3a00e9839d803a6013600e980a28295200630c0f0018c11fc006301050018c1924006304b10018c1e740063006b0018c24ac006301ed0018c11f40063042b0018c23ac006304c30018c11ec006301df0018c2d440063049b0018c1e940063087b0018c00c401d308070074c1b2401d301470074c100401d30af50351400c6181e0031823f800c600d200318495800c603da00318424800c6006200e982e3803a6161200e9808f81cea01b70c0f006dc003401b7047f006dc003c01b700af006dc041401b70649006dc085401b701e9006dc07ac01b7092b006dc074401b7050b006dc1eec01b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4c3006dc036c01ef0471007bc11b401ef0469007bc119401ef0461007bc03dc024300ff0090c071c024306670090c2d140cf500ff8607803fe0e5600ff84fd819e201ef0c0f007bc041401ef0013007bc11fc01ef0069007bc1e7401ef092b007bc07b401ef0481007bc11ec01ef0031007bc03a401ef05c7007bc148c01ef0147007bc1ad401ef) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc0f006dc003401b7000f006dc02bc01b707bb006dc25e401b7045f006dc118c01b70467006dc11ac01b7046f006dc01ac01b70481006dc10b401b7047d006dc10ac01b7) (ReplayFast.packedGroup 0 0x1b7000f006dc003401b700af006dc052401b7))))))
def a12 : List (Nat × Nat) := [(7,0xe203c00f20710178074030010), (21,0x7101e00600140078030010), (24,0x6af2aa071010007f03c81c40c002f016808402200c), (29,0x155038802f016808003e01d), (48,0x1ac0d0e5540e203fc0e202f016807402200f), (59,0x3b59ac0d0e1c403f01c405e02d010007402200e), (61,0xbf41c40140078030010), (86,0x6890e204001fe0a903c81c40c204e01780b403c010), (87,0x1c403f01c40c002f0168074030011), (104,0x6b10e201e40e206102780bc05a026), (109,0xe203c00f207103000bc03a018), (116,0x71010007f03c81c405e02d0100074022005), (127,0xaaa1c4070018003c018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47f0030c01a400c301db0030c1e7400c3006b0030c11f400c3042b0030c23ac00c3092b0030c130c00c308490030c120400c3047b0030c0a0400c30b4b0030c058400c30a070030c19a400c3065f0030c18d400c303b30030c0db400c303c50030c085c00c303c10030c006400c3094b0030c22ac0df1000f86078003e001a000f80f48003e0f3a000f80f58003e1256000f80f68003e001e006180618018603a2006184a1801860026006183dd801860a16006180578018601820061802c8018600c201218082804860516012183bb8048608ba012180908051608e2014582368051608d2014582328051608c20145809d805160e2e014583898051613f60494809dc284402770087025b4049e181e0127822e8049e12b2012784fd8256a02430c0f0090c0534024302150090c01ac0243092b0090c07b4024308490090c2bbc02430b1b0090c0714024304370090c0314024301130090c1184024304650090c11a40243059b0090c15a4024301f50090c14dc0243076102da4044e181e011383088044e13b2011384fd81c4a00c30c0f0030c1eec00c309790030c117c00c304630030c119c00c3046b0030c11bc00c308530030c16e400c304d90030c11c400c3046d0030c11a400c304650030c118400c300610089c275c022709fb04a340186181e0061802c80186018200618009801861256006180f68018608fe006180308044e096a011380388044e0e720113828f8044e08aa05c68057c303c015f000f0057c0034015f00c30057c1eec015f01010057c25e4015f045f0057c118c015f04670057c11ac015f046f0057c12c4015f01e90057c07ac015f092b0057c0744015f050b0057c01ac015f02130057c1204015f00ab0057c02bc022701050089c036c022704710089c03fc0227049b0089c0a2c022704eb0089c16e4022700bf0089c02e4022709870089c1314022704890089c1234022704370089c15a4022705630089c1a1c022701a10089c0704108d010186078040600d6010180e3804060cce0112806dc01ac01b70213006dc136401b70c6f006dc211401b707af02754030e181e00c380078030e001a00c380f48030e03d600c380358030e125600c380f68030e090200c382168030e08fa00c382158030e098600c380618036e011600db806d80406029a01018080804861692012185028048603be01218285804861212012182308048608ca012182348048608da012182388048615da0121821b8048602060121858d80486018a012182cd804860ad2012180fa804860a6e0121829a8048601a605b48062c035c018b09cf0062c16d4018b05b70062c03140ee5010386078040e08fa010380358040e086e010384ae8040e0902010382168040e0986010382158040e140a0103805d8040e12e6010382cd8040e0ac6010383438040e038208708080c303c0203014d0080c04140203008b0080c25e40203045f0080c118c020304670080c11ac0203046f0080c12c40203079d0080c01ac020302130080c24ac020301ed0080c21240203047b0080c0714020304c50080c2bb40203080f0080c11c40203046d0080c11a4020304650080c01ec02030a570080c1dc4142d00db86078036e12f200db822f8036e08c600db82338036e08d600db82378036e096200db82eb8036e10ca00db80358036e125600db84298036e0b7200db826c8036e08e200db82368036e08d200db82328036e00f600db80f28036e0a1600db83348036e0c6a04868045c1e740117047f0045c11f40117047b0045c036c011700ef0045c04140117014d0045c0374011700f70045c02240117008b0080c1f4c020301410295403de181e00f7806e803de0f3a00f78495803de03da00f7823f803de08fa00f7823d803de106200f783fc803de028e00f783e9803de011a052a8077c303c01df09e50077c219401df006b0077c214c01df09050077c19a401df063502434030e181e00c380078030e001a00c380f48030e0f3a00c380f58030e00d600c3823e8030e085600c384958030e098600c384248030e08f600c38061803be020a00ef807b803be005600ef80f2803be14ae00ef850b803be0a1600ef807a803be01de010180b0804060c6a010185a8815ca01ef0c0f007bc120401ef042d007bc11f401ef042b007bc130c01ef00db007bc01f401ef05f5007bc289c01ef0471007bc085c01ef046d007bc281401ef0469007bc255401ef046502304030e181e00c380078030e001a00c380f48030e03d600c380358030e08fa00c382158030e125600c382618030e018600f7806d803de005600f780f2803de0a1600f780b0803de0cd200f7831a803de16a203ca806dc0144007500c386078030e10a600c382dc8030e09b200c382388030e08da00c382348030e08ca00c382308030e00d600c384828030e018600db833481c82001f0c0f0007c0034001f01e90007c1e74001f01eb0007c24ac001f01ed0007c23ac001f047b0007c003c01b701d1006dc250c01b70013006dc1eec01b7050b006dc25e401b701e5006dc117c01b70463006dc119c01b7046b006dc11bc01b700db007bc030401ef0151007bc016401ef00f70080c0854020301050080c049402030ae10080c2b4c020300e90080c293402030a610080c198402030af10080c2b1c020304a30080c04ec02030539039c403de181e00f78495803de03da00f78424803de08fe00f78034803de0fee00f783dd803de12f200f7822f803de002600f784a1803de00c200f783bb803de01ee010183978040613f60722807bc303c01ef045d007bc01ac01ef047d007bc215c01ef0b4f007bc243401ef0077007bc11c401ef046d007bc11a401ef0465007bc118401ef0717007bc1c4c01ef09fb024a401de181e00778495801de03da00778424801de08fe00778034801de0fee00778309801de173e00778546801de0c3a0077808f8271a00c304630030c119c00c3046b0030c11bc00c301eb0030c0a2c00c301010030c040c00c308a50030c173c00c3061d0030c018400ed) (ReplayFast.packedGroup 3 0xf784fb803de01ee0145839f81ab2024306230090c11c40243046d0090c11a4024304650090c0a74024306950090c11740eed00f78607803de08f600f78424803de08fe00f7823e803de125600f780f6803de090200f7832f803de042e00f7836d803de01ba00f78092803de02c200f783ce803de11d600f7802d803de129600f784fb803de167a00f78357803de039e00f780aa813da01870c0f0061c03740187047f0061c01a40187092b0061c07b4018700530061c25c40187003f0061c1e740187047b0061c1f8c018706570061c2734018706b10061c16ac018707050061c106c018700230443402be08fe00af823e802be08f600af807b802be145a00af8044802be028207d28030c303c00c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5382618014e1092005382408014e08fa0053823d8014e007e005380308014e00a600c3801d8030e13ca00c3809b8030e13aa00c384e88030e02c200c385038030e0cd200c3832f8030e0d0a00c3810b8030e112600c380928030e141a00c385648030e0fca00c3836d8030e015e00c380868030e018600f780e6803de003200f78090803de1296) (ReplayFast.packedGroup 1 0x5386078014e001e0053807e8014e0c46005382388014e08da005382348014e08ca005382308014e08fe005380068014e00d2005380358014e1256005380f68014e11d6))))
def a13 : List (Nat × Nat) := [(7,0x3880f003880bc03a018), (41,0x7101e002f00f8074030010), (59,0xe066b10e202000f207102800bc05a00c), (69,0x1c403c01c40c202f016807c03a010), (87,0x38808003f81e40dc06101780b403e01d), (98,0x6b10b002000fe061028012404001d), (109,0xd621c407801e00c001e), (119,0x5550e201f80f0010), (128,0x1c407081e003c018), (129,0x32f87102000f905481c40c2051), (137,0x1ac4ba45a72aa871003c018), (144,0x55507802a00e0028), (147,0x1748afe1c407c01e003c018), (157,0x3700f806002f016808c03a011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf81058003e00d6000f81098003e03da000f80078008e03fa002380118009e1212002782308009e0b3a002782328009e16f2002782348009e08e2046c8011c303c0047047f0011c07f4004700590011c01a4004708af0011c1ccc0047045f0011c118c004704670011c11ac0047046f0011c1d3c004701df0011c01ac004708990011c22440047092b0011c06140047079d0011c07ac004702130011c07b4004708eb0011c21240047047d0011c11ec0047003f0011c25c40047003b0011c2414004708170011c11e400470b570011c102400470a0d0011c037400470ac90011c02bc004706db0011c0434004700710011c11c40047046d0011c11a4004704650011c180c0047049d0011c2cf40047094b0011c008c004f00270048c22d4012306610048c15fc012306b10048c02440fc100718607801c603fa007183a7801c603be00718035801c6112200718105801c6042600718495801c603da00718475801c616e6007180a382b2a00b30c0f002cc22bc00b30733002cc24ac00b30185002cc060400b3020b002cc01ac00b30213002cc07b400b3024d002cc127c00b30b79002cc119400b30471002cc11b408d1000f86078003e001a000f83a78003e03be000f84958003e0302000f84578003e001e00598029801660076005983e680166044a005984fd8090200a7007d0029c17d400a709550029c11c400a704610029c11b400a7046902324003e181e000f80358003e043e000f83338098a001b0c0f0006c07ac001b006b0006c084c001b092b0006c130c001b047d0006c0034001f01e90007c003c00a707550029c014c00b301d1002cc004c00b307bb002cc142c00b30979002cc037c00b3045f002cc118c00b30467002cc11ac00b3046f002cc12c400b3081d002cc278400b30475002cc175c00b30061002cc126c00b300590038c01c4018704c50061c1ec4018708530061c10dc0187095d0061c030c019f028b0067c0434019f01090067c18ac019f04930067c0ff4019f07b50067c3034019f090b0067c07e4019f01d90067c01d40df500c386078030e08fa00c380358030e086e00c384ae8030e090200c382168030e098600c385a48030e12f200c3822f8030e08c600c382338030e08d600c382378030e096200c383aa8030e00c200c3824d8030e03a200c3805e8030e12e600c3821f8030e0ac600c383438030e038208708038c303c00e3000d0038c014c00e307bb0038c25e400e3045f0038c118c00e304670038c11ac00e3046f0038c12c400e3000f0038c1d5400e300610038c126c00e309e10038c037c00e3047f0038c01a400e300710061c052c01870ac90061c16cc15bd00718607801c600a600718006801c60f76007184bc801c608be00718231801c608ce00718235801c608de00718258801c6001e007183aa801c600c20071824d801c600b2007182eb801c608ea007184f0801c6103a0071806f801c60c46007180ed801c600d600718109801c6098600718240801c608fa00718342801c61202007185a7801c6027200718145801c604120071848e801c611ee007180dd801c6018600718067801c600e200f78453803de034e00f7843b803de02da00f78171803de087600f78085803de021e00f786068124a00e30c0f0038c11f400e305d70038c1a1400e3006b0038c084c00e304810038c130c00e300590038c0a2c00e302090038c247400e301bd0038c06ec00e309010038c23dc00e3047b0038c102400e309070038c07a400e301eb0038c24ac00e301d10038c142c00e307bb0038c004c00e309430038c188c00e304710038c11b400e304690038c119400e304610038c11fc00e300690038c07b400e308670038c212400e309fb0038c03dc00e300fd0038c123c00e3041f0038c0ff400e305fb0038c242c00e303eb0038c01c4028b09ed028f403f6181e00fd8035803f6090200fd8216803f6087200fd85bb8225201ef0c0f007bc01ac01ef0213007bc120401ef04c3007bc082401ef091d007bc083c01ef047b007bc102401ef0059007bc0f7401ef079d007bc24ac01ef01ed007bc23ac01ef0849007bc124401ef04af007bc017c01ef0411007bc0d1c01ef0823007bc14c401ef08ff007bc171c01ef0403007bc0d0c01ef0455053d4030e181e00c380358030e090200c382618030e042600c380078030e001a00c380298030e0f7600c384bc8030e08be00c382318030e08ce00c382358030e08de00c3840e8030e120200c382588030e0bae00c383428030e0eaa00c380308030e093600c3802c8030e01be00c383118030e027200c381458030e041200c3847b8030e03f600c3823d8030e08fa00c3848e8030e031a00c380c58030e037600c381078030e169e00c382048030e13c200c380f48030e03d600c384958030e03a200c382858030e002600c380ed8030e03da00c384758030e116600c380718030e01ee00c3821f8030e018600fd8453803f6034e00fd843b803f605c600fd82d8803f6095e00fd82118123a01ef0c0f007bc23ac01ef047f007bc11ec01ef041f007bc0ff401ef0a8f007bc242c01ef007504514038e163e00e380718174201870c0f0061c27ec018702090061c12040187006b0061c06fc018703dd0061c11f40187042b0061c23ac018701570061c2dfc0187048f0061c1244018704af0061c1044018703470061c13fc018709f90061c07d401870421027c40186181e00618035801860902006182168018608fa00618215801860986006180e3801860cce006185a280aaa00a70c0f0029c003c00a706230029c11c400a7046d0029c11a400a704650029c1d5400a7000d0029c07a400a701eb0029c01ac00a702130029c24ac00a701ed0029c23ac00a704810029c11fc00a7047b0029c03f400a700530030c25e400c3007b0030c117c00c301e50030c118c00c3050b0030c119c00c306690030c197c00c3046b0030c085c00c3046f0030c12c400c3081d0030c278400c3049b0030c11e400c304c50030c2bec00c3094b0030c051c1561) (ReplayFast.packedGroup 3 0x4cd001dc1fcc0077006d001dc15b400770081001dc029c146d002786078009e08f6002780928009e0812002784958009e001a002780c08009e0b3e002784838009e0e2e0027823f8009e007e002780078009e003e002783a78009e03be002780c28009e0416002783ce8009e00d6002780f68009e0986002783338009e18b60027815c8009e092a0027824f8009e00b6002786268009e16be0027835d8009e08ca002784358009e0d96002781618009e03aa002784cf8009e08d2002785628009e12ca002780368009e0ca2002782b68009e08da002782cb8009e010200278053828da00470c0f0011c01ac0047039b0011c199c0599000f86078003e1256000f80068003e030a000f83a78003e115e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc0f0013c11fc004f003f0013c003c004f001f0013c24ac004f000d0013c0604004f006b0013c2264004f00230013c1d3c004f01df0013c0614004f01db0013c07b4004f047d0013c10ac004f04c30013c11ec004f04090013c0494004f0027001dc0d6c00770b4b001dc016c00770c4d001dc0e140077086b001dc1b2c00770015001dc04640077) (ReplayFast.packedGroup 0 0x4f))))
def a14 : List (Nat × Nat) := [(6,0x1c407800bc03a018), (7,0x1c40178074030010), (17,0x7101fc0ac03f0180058018), (19,0x5540e201e40c002f016007c03a018), (41,0xaaa1c40480180030010), (44,0x3880f107000bc058010), (48,0x3880f007081c003c018), (56,0xd621c407882000fe06a03080bc05401f), (113,0x2aa02000f206102f0140092030017808002200c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2780138021e010e009983118026613a2009982388026608c2009982368026608d204648043c303c010f006b0043c2234010f04810043c10b4010f04c30043c11f4010f042b0043c071c010f0a050043c009c010f09050043c120c010f000d0043c23ac010f00670043c287c010f04650043c11a4010f046d0043c11c4010f0ba90043c1d34010f0b95023c4019e181e006780358019e111a006782418019e0902006782168019e09860067823e8019e0856006780e38019e140a006780f58019e12560067823f8019e08f6006780f28019e0d6e006782858019e132e04788013c303c004f04810013c10b4004f04c30013c11f4004f042b0013c01ac004f01c70013c2814004f088d0013c11ec004f000d0013c00d4004f004f0013c11fc004f003f0013c0364004f04630013c119c004f046b0013c11bc004f04b10013c175c004f04070013c24ac004f01ed0013c009c00cf07b10033c120c00cf02670033c05f400cf09970033c095c00cf028f0033c016c00cf05830033c1f3c00cf01050033c185400cf04e10033c03ac00cf0b6903fe400ee181e003b80ee800ee001a003b80eb800ee03b6003b824d800ee114e003b83aa800ee042e0a268013c303c004f000d0013c01ac004f04810013c10b4004f047d0013c10ac004f092b0013c130c004f01c70013c2814004f0027001dc09940077017d001dc265c00770255001dc26040511002786078009e001a002780278009e01b2002780358009e11d6002780078009e143e002782328009e08d2002782368009e08e20027826c8009e1752002783a68009e0b72002785ca811e2001f0c0f0007c1204001f042d0007c130c001f047d0007c10ac001f006b0007c071c001f0a050007c11ec001f00350007c1e74001f01eb0007c24ac001f01ed0007c0794001f005b0007c03e4001f05830007c1f3c001f050b0007c2f34001f06150007c1384001f00eb0007c265c001f0a45045240036181e000d8035800360426000d849580036001a000f83a78003e030a000f80078009e0076002783dd8009e12f20027822f8009e08c6002782338009e08d6002782378009e00ce0027803c8009e004e0087840b8021e0b72008782e08243200f30c0f003cc1e9c00f309fb03be4009e181e0027823d8009e00d6002780068009e1132002780078009e0076002783dd8009e00ce002780488009e024a00278013801e60296007984bc801e608be00798231801e608ce00798235801e608de00798009801e608fe00798034801e603fa007983a7801e603be00798448801e61256007980c4801e60416007983ce801e60426007980f6801e611d600798424801e61412007985bc801e60aba0079837c801e60fd20079855e801e613ee00798238801e600f200878043802660152009981048026604060099824b802660912009983468026616b6009982a4802660336009980e780266005e009982468026609f60099847c8026601aa009981038026603f6009982968026603de01968048c303c0123072f0048c27ec0e45006786078019e001e0067801d8019e0f76006784bc8019e004e006780fe8019e00d6006780068019e1122006784958019e030a006781058019e0426006780f68019e14160067824e8019e08ca006782348019e08da006782388019e10320067841c82b3200770c0f001dc009c007701fd001dc24ac0077000d001dc061400770181001dc082c0077006b001dc084c007701ed001dc00ec00cf09790033c162400cf049f0033c2de400cf04650033c11c400cf046d0234400ee181e003b8013800ee001e003b8006800ee0e9e003b80ef800ee00d6003b844c800ee1122003b8495800ee0302003b8105800ee0f3a003b8109800ee08fe003b800f800ee007e003b801d8019e0f0a006782d58019e0106006780a08019e00ce009183c78024612ae009182388024608ca00918236811a200cf0c0f0033c07f400cf006b0033c224400cf020b0033c1e7400cf02130033c24ac00cf01ed0033c23ac00cf04810033c11fc00cf047b0033c052c00cf0a2f0033c2dcc00cf00990033c11c400cf04dd0033c11b400cf099d0033c11a408c9003b8607800ee001e003b800f800ee1256003b8006800ee0302003b82c9800ee08c6003b8233800ee08d6003b8237800ee0962003b82eb800ee10ca003b8013800ee00d6003b844c800ee1122003b80c2800ee0f3a003b8109800ee03da003b823f800ee08f6003b801d8019e102e006782438019e06ba006782dc8019e101e0067802d8019e0dae006783698019e0a760067853f818aa00770c0f001dc11fc0077003f001dc003c0077001f001dc009c007701fd001dc00340077074f001dc077c0077006b001dc22440077020b001dc1e7400770213001dc24ac007701ed001dc23ac00770481001dc11ec0077003b0033c052c00cf05ab0033c020c00cf01410033c28bc00cf0b730033c026400cf04710033c137400cf046d0033c267400cf04690232400ee181e003b8495800ee001a003b80c0800ee0b26003b8231800ee08ce003b8235800ee08de003b8013800ee001e003b83a7800ee03be003b8035800ee1132003b80c2800ee03da003b823c800ee06be003b82dc800ee189a003b8369800ee00ce0b2a8013c303c004f000f0013c24ac004f000d0013c0624004f01850013c1d3c004f006b0013c1204004f042d0013c11f4004f042b0013c130c004f0027001dc1eec0077003b0048c282c012300ff0048c199c01230b45033e400ee181e003b8035800ee0bfa003b8220800ee0cce02a28013c303c004f006b0013c0034004f08910013c24ac004f01890013c0614004f01810013c082c004f02130013c07b4004f04810013c10b4004f047d0013c10ac004f04c30013c00ec004f00910013c009c014f09790053c1624014f049f0053c1194014f04690053c11b4014f04710053c2de4014f06670053c2d140549009186078024600d6009184958024602b60091833381dea00770c0f001dc01ac007702c9001dc199c072d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b0013c084c004f047f0013c11ec004f01dd0013c00d4004f00870013c009c014f01fd0053c13bc014f08a70053c085c014f01c30053c0714014f00990053c1314014f07b10053c25b4014f05b90053c0414014f07d30053c050415a9009986078026603ba009980eb8026603b6009980fe80266114e009980278026600d6009981098026611d60099853180266167600998480816e2010f0c0f0043c0034010f006b0043c24ac010f08af0043c0604010f01850043c2244010f08990043c099c010f026b0043c26040499002786078009e01b2002782318009e08ce002782358009e08de002782588009e00d6002782408009e085a0027823e8009e0856002782618009e0076002780e38009e140a) (ReplayFast.packedGroup 2 0x8786078021e00d6008782408021e085a0087823e8021e0856008784958021e09860087823f8021e08f6008780e38021e168a008785028021e0d020087811d8021e0486008780be8021e132e008782ce8021e0d6e02468013c303c004f00d90013c118c004f04670013c11ac004f046f0013c12c4004f05d70013c0034004f01d70013c076c004f))))
def a15 : List (Nat × Nat) := [(6,0xe200bc03a018), (7,0x2fc95503880f007081e40e202f014808003e019), (19,0x38802f016007c03a010), (29,0x37687101e00e003000bc03e01d), (51,0x1dac3880f007081c405e029), (60,0xaaa1c405400a003c018), (67,0xe203c01c207901780b003c010), (72,0xaaa1c407f01f803c018), (76,0x1abc388079030807c03a019)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x584958001603da0005824080016085a0005823e8001608560005823d80016000a000b80148002e016a000b83118002e103a000b83d88002e1056000b82388002e098a000b831a8002e086e000b80be8002e1462000b82368002e0e66000b812a8002e0eb6000b82888002e08d2000b83018002e0406000b81398002e001600bb83e2802ee00c60500805ac303c016b0029005ac0034016b0005005ac015c016b03e9005ac01ac016b0213005ac24ac016b01ed005ac1204016b042d005ac11f4016b042b005ac02d401770a1f005dc119401770469005dc11b401770471005dc136401770ba9005dc16e401770483005dc131401770853005dc18d401770437005dc2c74017700bb0067c040c019f024f0067c0934019f0a310288402d6181e00b58014802d6000a00b5806c802d608c600b58233802d6001a00b580f5802d600d600b58109802d6125600b580f6802d6090200b5823f802d608f600b580f2802d600b600b585e5802d6016a00cf80618033e0a1600cf832f8033e0c6a00cf82628033e12ae00cf82dc8033e08ca00cf826c8033e08d200cf8238811b201870c0f0061c01ac018702130061c12040187042d0061c11f40187042b0061c227c018709050061c120c018704c50061c10dc01870a310061c14440187059b0061c1224018704690061c11c4018704650061c1184115100b58607802d603ca00b58235802d608de00b580f5802d6125600b58061802d6090600b5805a8033e0c6a050a8061c303c0187047b0061c016c0187000d0061c015c018704b10061c101c0187092b0061c07b4018705b90061c203c018701c90061c138c018705750061c0194018700630542402d6181e00b5844f802d6001a00b5823d802d600b600b58495802d603da00b585e5802d600ae00b581f4802d600d600b58109802d6090200b58216802d608fa00b58215802d6090600b58262802d610a600b584ff802d6086e00b58518802d6020a00b583ad802d60a2200b58101802d6091200b58238802d6163a00b584b9802d60a1a00b580fc802d617a60bd08014c303c005300050014c0364005304630014c119c0053046b0014c11bc0053092b0014c00a4016b0623005ac1d54016b09e1005ac11c4016b046d005ac11a4016b0465005ac1184016b0a1f005ac02d4018700c30067c26a4019f09d10067c05fc093d00c380068030e019a00c3802b8030e096200c3853780282016b0c0f005ac0014016b0029005ac188c016b0471005ac11b4016b0469005ac1194016b0a1f005ac0364016b0463005ac119c016b046b005ac11bc016b09e1005ac2074016b01fd005ac12c4016b05d7005ac0034016b01d7005ac076c016b006b005ac084c016b0209005ac02bc016b0685005ac2404016b0669005ac229c016b00a90132402be181e00af8475802be08f600af80a5802be1296062a8054c029c0d0900a186078028608f600a1802d80286001a00a183ce80286125600a180f6802860a9600a18050802a60c2a00a9835e802a600c6068e8053c303c014f006b0053c084c014f09010053c130c014f04810053c11f4014f08f70053c2474014f08770053c06ec014f099502d840286181e00a1823d8028600b600a180068028607d200a18203802860f3a00a184958028603da00a182a580286106600a1830a802860d7a00a184b18028600c606c08014c303c0053000d0014c0334005300570014c07f40053047b0014c101c0053006b0014c084c0053092b0014c07b4005304810014c10b4005308eb0014c130c0053047d0014c0544005306e30014c249c00530a1f0014c03b40053087b0014c1194005304690014c11b4005304710014c136400530bbb0014c0f6c005305b90014c1664005300290050c2404014304790050c23fc014301bf0050c2364014307790050c262c014305970050c1414014301f90050c12f4014300b50050c081c014305350050c048c131d00298607800a6001a00298475800a608f600298082800a6141a0ae88002c303c000b00270002c0364000b04630002c119c000b046b0002c11bc000b04b10002c0034000b03e90002c01ac000b02130002c24ac000b01ed0002c1204000b042d0002c11f4000b042b0002c11ec000b00050014c036c005304710014c11b4005304690014c119400530a1f0014c016c005300250014c126c005304eb0014c16e4005307550014c261c005304c50014c024c005306350014c10dc005301df0014c098c00530a310014c1d6c005305070014c1444005302030014c07d4005302710014c002c005306ff0014c018c0a01002586078009600d60025824080096085a0025823e8009608560025826180096038e0025844680096168a0025850280912000b0c0f0002c009c000b00d90002c118c000b04670002c11ac000b046f0002c12c4000b00870002c17d4000b049b0002c11c4000b07550002c11b4000b04690002c1194000b04610002c287c000b00930002c2164000b02630002c2554000b0c0f0002c1204000b006b0002c12c4000b049b0002c16e4000b047b0002c11fc000b06b70002c11e4000b01bf0002c024c000b08590002c077c000b02130002c2404000b00f90002c016c000b07a50002c21ec000b02110002c0034000b079d0002c24ac000b01ed0002c0284000b01670002c09ec000b01070002c0014004b09930012c186c004b06150012c0204004b0bd30012c1a94004b01f90012c09d4004b01b3027940016181e0005823d8001600b6000580068001607d200058203800161256000580f68001610ce00058424800160dca00058012800160052000581fb80016000a00a783608029e0cb600a780318029e025604f08050c303c014304810050c01ac014305b90050c11ec0143047f0050c1adc014304790050c06fc014302130050c2404014300f90050c0034014303e90050c1e740143092b0050c07b4014308670050c21240143047d0050c1bac0143014f0050c12fc0143006f0050c1efc014300a10053c2f4c014f0bcf0053c213c0f95) (ReplayFast.packedGroup 4 0x2e181e000b80068002e00aa000b80e88002e07d2000b823d8002e080e000b83ce8002e03d6000b80358002e1256000b80f68002e08fa000b82158002e0986000b84338002e1092000b82408002e08fe000b80f28002e00b6000b80038002e0286000b835b8002e01f2000b82858002e16c6000b83f38002e0a02000b85368002e00c6000b80428002e013e000b85128002e0a3a000b82a68002e0196000b80058009e0eee0027822e8009e004e002982dc800a60e4a0029826c800a60086002982a2800a608e20029822d800a608da002981f9800a608d20029838c800a608ca0029822f800a608c200298231800a60e2600298233800a616a600298235800a613b6046e8013c303c004f006b0013c084c004f04c30013c1204004f047d0013c019c004f09010013c11e4004f05f50013c2ab4004f072b0013c06fc004f00a70013c1de4004f01b704af4002e001a000b802a8002e07d2000b80358002e0426000b84248002e0902000b823f8002e0496000b83f68002e158a000b805c8002e012e000b80218002e0a2a000b85b68002e0972000b820c81292000b0c0f0002c1204000b042d0002c11f4000b042b0002c24ac000b04c30002c009c000b00050005c082c001701810005c0624001700590005c2d14185d000586078001601b2000582318001608ce000582358001608de00058258800160bae000580068001603d600058035800160426))
def a16 : List (Nat × Nat) := [(2,0x1c401780b003a010), (5,0x1c407801e40e206001780a403a011), (18,0x1c407081e003c010), (80,0x3a01bb4aa81c409701e40dc05801780a404001d), (83,0x1dac3880ff07702b413e07e), (84,0x76b39f87101e00ee056827c0fc070), (87,0x74037687100fe079037818405e029), (97,0x1974aaa1c405681e0090010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47f002ec11f400bb047b002ec041400bb0149054f4006e181e001b80208006e000a001b80058006e113a001b82318006e08ce001b82358006e08de001b82588006e004e001b80148006e003605b88014c303c0053006b0014c12040053042d0014c11f40053042b0014c130c005304d90014c126c005304710014c071c00530b450014c11b40053071f0014c11a400530465024f4006e181e001b80028006e03a2001b80f58006e1256001b80208006e0a16001b80058006e113a001b82318006e08ce001b82358006e08de001b80068006e00aa001b823d8006e080e001b83ce8006e03da001b84758006e08fe001b823e8006e07b6001b80338006e0036002980a4800a6024a002982a9800a600ba002981ca800a60052006d8059801b610f6006d8044801b61542006d8403801b6027a006d831b8171a00bb0c0f002ec11ec00bb0125002ec003400bb0407002ec23ac00bb0149002ec154c00bb056f002ec041400bb0215002ec001400bb0027002ec074400bb01eb002ec24ac00bb050b002ec015400bb03e9002ec1e7400bb006b002ec07b400bb0481002ec10b400bb047d002ec10ac00bb04c3002ec11fc00bb0b45002ec0cec00bb0335002ec1c7c00bb087b002ec127c00bb0bb3002ec119400bb0337002ec11a400bb01a5002ec1a1c00bb046d002ec24fc00bb0471002ec187400bb0ba5002ec2eb400bb006f002ec171c00bb013d002ec051c00bb0767002ec02240c6d001b86078006e000a001b80138006e113a001b82318006e08ce001b82358006e08de001b80068006e00aa001b83ce8006e00d6001b81098006e1256001b80f68006e08fa001b82158006e0986001b84248006e0902001b823f8006e08f6001b823c8006e1262001b82388006e08da001b82348006e08ca001b84208006e0e3e001b85a98006e0166001b805a8006e013e001b802e8006e0036006d8291801b600da00bb804b802ee13be04cc800dc303c00370005000dc2b140037006b000dc130c0037047d000dc10ac00370b53000dc084c00370479000dc24c40037000d000dc01540037092b000dc07b400370021000dc006c017705c7005dc0e34017705e7005dc131c01770bf5005dc23fc01770513005dc02e4091900b58607802d600d600b58261802d608fa00b58215802d616a600b581ca802d610f600b58083802d6097a00b584c580e32016700550059c0fa40167047b0059c101c0167047f0059c02040167007f0059c1f0c0167054d0059c179c016704cd0059c14740167099903e54027e181e009f80358027e0986009f823e8027e0856009f85a98027e0f3a009f84958027e03da009f82408027e085a009f826f8027e08fe009f83288027e0a76009f83b38027e0042009f800e8027e03ce009f81c68027e098e009f85fd8027e11b2009f83bc8027e1316009f82188027e0e86082c8020c303c008300050020c002c0083000d0020c1e740083006b0020c24ac008301ed0020c12040083042d0020c11f40083042b0020c130c0083047f0020c11ec0083017d0020c0104013f0729004fc071c013f0b45004fc265c013f07a7004fc19ac013f001f004fc00fc013f0105004fc0524013f0577004fc020c013f0141054f40106181e004184958010602fa004180028010600160041844e8010608c6004182338010608d600418237801060962004180138010600be00418020816e200bf0c0f002fc01ac00bf0481002fc10b400bf047d002fc10ac00bf04c3002fc136400bf049b002fc11c400bf01c7002fc2d1400bf046d002fc1c7c00bf0469002fc1194093900418607801061256004180be80106000a0041800580106113a004182318010608ce004182358010608de004180068010600aa0041823d80106080e004180eb8010603b6004183ce8010603d6004180f68010611d6004184248010608fe0041823e8010600ce0041804f80106029200418092801060aa600418059801060bea004180148010608e20041802f80106011200418236801060ed200418234801060db600418520801060c0600418020802d6027a09768059c303c0167000d0059c11ec016708eb0059c15bc016701490059c0854016700270059c24ac0167017d0059c01540167079d0059c01ac016701ed0059c12040167042d0059c11f40167042b0059c130c0167047f0059c2d140167071f0059c0cc4016703290059c12740167087b0059c119401670bb30059c11a40167032b0059c11b401670bab0059c0674016701a50059c06cc016704710059c10e40167043b0059c259c01670ba50059c22040167002102cc4027e181e009f80028027e004e009f84958027e02fa009f80068027e00aa009f80eb8027e03b6009f83ce8027e00d6009f81098027e03da009f823f8027e08f2009f84cb8027e1262009f81978027e08e2009f80538027e08da009f81048027e08d2009f82328027e1082009f804a8027e06d6009f80108027e0166009f83678027e16c2063a804ac303c012b0481004ac01ac012b01bf004ac130c012b047d004ac1de4012b01b704af4019e181e006780028019e00160067844e8019e08c6006782338019e08d6006782378019e001a0067802a8019e08f6006782038019e03ae006780ed8019e0f3a006780358019e0426006784958019e03da006784758019e10920067823f8019e08fa0067810b8019e038e0067846d8019e1202006782388019e024a006782368019e0aa6006782348019e08ca006784208019e00520067802f8019e0112006783b48019e0db6006785208019e00820067809e825da00530c0f0014c11ec005308eb0014c0034005308210014c0414005307a50014c009c005305e30014c1e740053047f0014c00a400cf01470033c025400cf0abf0033c193c00cf09b10033c2cdc0bc100298607800a6020a0029823d800a6001a00298203800a60f3a00298495800a603da00298475800a609020029823f800a615420029829d800a60ece0029809f800a6003a0029804b81fb2004f000d0013c28a416c5) (ReplayFast.packedGroup 3 0x18001800060002004181068010617e20041829780106151e0041803f8010601e60806800dc303c0037000d000dc0b6c00370055000dc24ac003701ed000dc02cc003705e7000dc04d40037003d03064002e181e000b80068002e000a000b802a8002e0f3a000b80358002e0426000b82408002e085a000b823e8002e0856000b82618002e1092000b823f8002e08f6000b80058006e113a001b82318006e08ce001b82358006e0082001b800d8019e0ef6006780e38019e168a0067839b8019e003e0067801f8019e0aee006783638019e009a006780418019e0282006780fc8019e00ba006783c28019e1262006784f48019e0dfa0067821d8220a00bb0c0f002ec24ac00bb01ed002ec120400bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1800680006080e000184758000602a20001806680006124e0001843d800061092000181f4800060c8a0001802a8000608fe000180608000610520001816d800061736000180eb8000600d600018109800061256000180f6800060902000184808000608f20001805380006012a0001849a8000617760001801080006091a000183ba800060ac2) (ReplayFast.packedGroup 0 0x6181e000182378000608f6))))
def a17 : List (Nat × Nat) := [(0,0x3b59a1c3880ad04f81f80f207103080bc03a011), (5,0xe203c00f207103000bc05801d), (13,0xd5e5540e203800f205802800bc03a011), (19,0xaa81c4017807c03a011), (20,0x1c08dda1c4056018005801e), (46,0xe205f825c07f03c81c405e00e), (47,0x1c08dda1c4054018005001e), (74,0x38810007f83bc19e0ad), (89,0x6af2aa071025e0e003c8074032011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f86078017e001a005f80038017e08f6005f802d8017e13ca005f80608017e05b6005f802a8017e080e005f80eb8017e03b6005f83ce8017e03d6005f80358017e0426005f84958017e03da005f810b8017e0386005f80e28017e098a005f83db8017e020a005f81468017e0c76005f82378017e003a005f82358017e08ce005f82318017e08be005f813f8017e00fe005f804282a92008f0c0f0023c002c008f01fd0023c0004008f00050023c0034008f01d70023c076c008f01dd0023c2d8c008f08a70023c001c008f0217008a4007e181e001f80028007e001a001f80608007e05b6001f802a8007e07d2001f823d8007e080e001f83ce8007e1256001f80f68007e0902001f823f8007e08fa001f81258007e0bce001f844e8007e0c1a001f82318007e008e001f801e8007e08ce001f83e08007e0a9a001f828c8007e08d6001f83f68007e0112001f80468007e08de001f804b8007e0136001f82c28007e1076001f8429816e2001700010005c0034001700050005c01540017006b0005c002c003f001f002fc1dec00bf088d002fc27ac00bf0957002fc16e400bf0465002fc136400bf0469002fc11c408d9001f86078007e00d6001f84958007e02fa001f800f8017e01b6005f82388017e08da005f82348017e08ca005f82308017e0042005f80268017e0e52005f80e2800b2009b04830026c2524009b05b90026c117c009b049b0026c118c009b04b10026c119c009b046f0235400b6181e002d8035800b60902002d8216800b608fa002d8215800b6086e002d8518800b60eb6002d8283800b60406002d80fa8000a00430c0f0010c01ac004304810010c10b40043047d0010c10ac004304c30010c071c0043088d0010c2d140043095b0010c0a640043045d03bb4007e181e001f84958007e02fa001f80068007e0f3a001f80358007e0426001f82408007e08fe001f823d8007e003e002185b180086007e002182bb80086000e002180268008608a2002183948008609da0021851080086111a002180e68008606d2002180d98008617560021837980086084e002180c881f2200170c0f0005c0004001700050005c07440017000d0005c075c001701db0005c07ac0017006b0005c12040017042d0005c11f40017042b0005c24ac001704c30005c11ec001700270005c036c001704710005c11b4001704690005c11940017000b0010c142c0043049f0010c1c7c00430b530010c0e5c004301c50010c10dc00430c0b0010c2574004308690010c21c40043055b0010c1d6c004307510010c108c004309f50010c10cc0043018b0010c1554004305030010c054c1455000b86078002e000a000b80138002e1256000b80be8002e0016002182dc800860042002d844e800b600be002d8231800b60962002d8233800b608de046a8010c303c0043000b0010c16e4004300270010c0034004300550010c1e740043092b0010c07b4004308490010c12040043047f0010c11ec0043005b0010c050c00430a5f0010c092c004300bf0010c02e4004300210016c0414005b053b0016c1d9c005b09250016c00b400cf00970033c01940af1002186078008600d60021824080086085a0021823e800860856002180108019e0936006782588019e08de006782c78019e0b2a006782c58019e1142006781e58019e038a0067821b8019e146205108010c303c0043006b0010c12040043042d0010c11f40043042b0010c130c004301c70010c223400430b450010c265c06a9000b86078002e1256000b80be8002e001a000b802a8002e07d2000b823d8002e080e000b80358002e0426000b80f68002e0902000b82168002e08fa000b82158002e0906000b84f58002e098a000b821b8002e1462000b83ad8002e0a0e000b82888002e0406000b80fa8002e0006000b81b28002e017e000b80048002e0b96000b801e8183200070c0f0001c0034000700550001c0fa40007047b0001c101c0007092b0001c07b40007005b0001c001c000705010001c018c0a390001860780006001a000180028000600aa000181f48000608f6000182038000600d600018475800061092000182408000608fe000180058000603fa0001806080006019a000180a8800060dc6000185cd8000610520001832280006124e0001827380006113a000180738000610f6000182318000608ce000182358000608de0001800d80006000600018000800860f0a0021839b800860386002180108019e091a006782b08019e041a006785478019e008205b88010c0034004303e90010c0334004300050010c01540043047f0010c0304004308290010c054400430b9b0010c11ec004305b70010c008400cf007f02a840106181e00418035801060386004181098010611d6004182618010609020041823e801060cc6004182b08010612660041821d8010610ee091a8010c303c004300050010c0034004300550010c1b8c004300e70010c2274004304630010c119c0043046b0010c0004004301fd0010c0304004300cd0010c11bc0043001b0010c000c004307850010c0fa40043047f0010c20a4004301510010c11ec004304070010c1e740043006b0010c24ac004301ed0010c23ac0043047d0010c2eec004309af0010c24dc004301290010c00e4004308d90010c1164004301f9029a40006181e000180068000600aa000180608000608de000180018000603fa00018066800060036000184248000602a2000181f4800060c8a0001823f800061052000185cd800060dc6000180358000611d6000184958000609020001823d8000602fa000183d3800060cd600018000800860386002182dc8008609b20021854780086091a002181068158200070c0f0001c11ec0007000d0001c101c000708eb0001c0544000700cd0001c249c0007087b0001c139c000703e90001c11fc000708290001c2e6c0007079d0001c24ac000701ed0001c11f4000701050001c049400070ae70001c154c00070ad30001c12fc00070aa10001c187c0007013d0001c02240af5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc0f002fc003400bf03e9002fc01ac00bf0213002fc24ac00bf01ed002fc085c00bf01c3002fc131400bf066b002fc233c00bf0b1d002fc127400bf0471002fc119400bf046d023440076181e001d84958007602fa001d84f280076001a001d80608007605b6001d80fe8007600aa001d823d80076080e001d80eb8007603b6001d83ce8007603d6001d80f68007608fe001d802d80076000e001d80a18007614e2001d802f80076114e001d8016800760906001d8033800760f6e001d808280076029a001d8146800760c76001d823780076003a006d8235801b608ce006d8231801b608be006d813f801b600fe006d804282a9200cf0c0f0033c01ac00cf04810033c24d400cf01a70033c02540abd) (ReplayFast.packedGroup 2 0x1b6181e006d8060801b6001a006d802a801b607d2006d823d801b6080e006d8035801b61256006d80f6801b60902006d8216801b608fa006d8215801b60906006d8429801b613fe006d821b801b61462006d8082801b6163a006d83ad801b60a22006d8238801b60406006d8244801b60a4e006d808b8132a00bf))))
def a18 : List (Nat × Nat) := [(0,0x7101e007903880bc05801d), (1,0x7100d005801780a403a011), (5,0x7101e007103000bc05801d), (14,0xaaa1c405681e00e206101780a403a011), (15,0x2aa07100f007103080bc05801d), (16,0xba45550e203840f001e), (22,0xe204001f20ad01780a403a011), (32,0x76b3ab1c0c3880ff066827c10007e03c81c40cc038), (35,0x7101e007101780b003e01d), (38,0x55507c03800f0060), (47,0x6af2aa87102020a803c01c40c205001780a004001d), (51,0xe204001fe0ad04f826009c04c), (54,0x1daccba1c408002b40f007103080bc03a011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4783288011e01620047805b8011e0f62004785be8011e00ce004781db8011e0bae004781e98011e0bee004780238017e00c6005f85448017e156a005f80c38017e039a005f80f381592008f0c0f0023c0154008f03e90023c24ac008f01ed0023c11ec008f054d0023c2a2c008f006505414007e181e001f80138007e003a001f84958007e02fa001f80068007e00aa001f81f48007e0f3a001f80358007e0426001f80f68007e08fe001f823d8007e042e001f80e18007e038a001f82628007e07a6001f83d88007e06ea001f840f8007e14ba001f802d8007e14be001f83288007e003e004782a68011e15160047803282a0a003f0c0f000fc24ac003f01ed000fc11ec003f047f000fc1c2c003f0063000fc04f4003f0a7f000fc1fac0e01001d8607800761256001d80be80076001a001d802a8007600d6001d847680076032a001d800d80076111a001d801680db200370c0f000dc01ac0037047d000dc10ac003704c3000dc0d4400370b5301e04002e0002000b83118002e08e2000b82368002e08d2000b82328002e000a000b80058006e0036001d81ac80076053e001d824f800760eee001d838c8117200370c0f000dc275400370211000dc003400370055000dc0fa40037047b000dc101c003701d7000dc01ac0037092b000dc07b40037047d000dc10ac003708eb000dc130c00370849000dc05f400370121000dc016c00370007000dc2d8c003707ad000dc2d4c003707a9000dc0334003706b3000dc147400370049000dc018c00370a4b000dc244400370401000dc00540037001b000ec052c0d45001b86078006e1256001b80be8006e0242001b84ea8006e13ca001b83ce8006e08f6001b83428006e0152001b80338006e041206be800ac303c002b006b000ac23ac002b047b000ac085c002b01c304b44002e181e000b81088002e0002000b83aa8002e0c46000b80068002e000a000b802a8002e11d6000b80058005603fa0015806680056002a001b82c98006e073a001b82318006e10f6001b82338006e0916001b82358006e08de001b800d800760166001d840e800760272001d809a8007608f2001d85ab80076027a0afa800ac303c002b000d000ac002c002b00cd000ac07f4002b0211000ac0004002b0755000ac188c002b0005000ac0154002b08eb000ac24ac002b017d000ac0054003b001d000fc2274003f066d000fc118c003f0467000fc11ac003f046f000fc006c003f00b3000fc2074003f0139000fc04d4003f0479000fc2d5c003f013d057d40076181e001d80fe80076001a001d80eb8007603b6001d845380076019a001d81088007600aa001d81f48007608f6001d82038007611d6001d8003800760496001d80b4800760a3a001d805880076016e001d82eb80076103e001d80318007600ce001d8342800761222001d85ab80076080206a2800ac303c002b000d000ac002c002b00cd000ac0004002b0755000ac0014002b0055000ac0fa4002b047b000ac101c002b006b000ac23ac002b0217000ac070c002b0015000ec2274003b0379000ec118c003b0a5d000ec2834003b0125000ec119c003b0963000ec11ac003b0ac5000ec11bc003b0ac302bf40056181e0015823d80056001a001582038005611d60015806680056042e001584938005610f6001582458005600d6001580e18005600aa001584958005603da0015852f8005602d2001582eb8005601420015805781a1200170c0f0005c0014001700270005c00040017006b0005c11f40017042b0005c130c0017000b000ac0ce4002b0b5301c94002e181e000b80028002e004e000b80008002e00d6000b823e8002e0856000b84958002e0986000b80be8002e0016001582238005616a6036c8005c303c0017092b0005c0034001700550005c23b4001701950005c1d54001703e90005c11ec001704070005c1e74001701ed0005c219c0017047f0005c016c001700070005c297c00170a6d0005c19440017000b000ac1ee4002b049b000ac29e4002b0065000ac018c002b054d000ac1474002b04cd000ac032c002b099902d34002e181e000b80068002e00aa000b81258002e03e2000b823d8002e00b6000b81f48002e10ce000b83ce8002e000e000b85368002e1256000b80f68002e14be000b83118002e08e2000b82368002e08d2000b82328002e08c2000b84838002e0e2e000b80138002e0eaa000b80eb8002e00d6000b82408002e085a000b823e8002e0856000b82618002e08fe000b85a28002e132e000b838f8002e06a6000b822f8002e0faa000b82318002e068e000b82338002e08d6000b82378002e165e000b804b8002e0016001581a180056034a001580d98005617560015810680056087600158611800561102001584b380d0200170c0f0005c0034001700550005c24ac001701ed0005c11ec0017005b0005c11fc0017079d0005c297c001706510005c2df4001700150005c1d5c00170065054440006181e000180028000603a2000180068000603ae000180ed8000603d600018495800060002000b80058007603fa001d800f80076008e001d800e8017e0a16005f839b8017e00be00838036801be12ae006f8241801be08ca006f82dc801be08d2006f826c801be08e2046c8036c303c00db006b0036c120400db042d0036c11f400db047b0036c10dc00db0c0b0036c257400db08690036c21c400db055b0036c1d6c00db07510036c108c00db09f50036c10cc00db018b0036c155400db05030036c054c1455005f86078017e003a005f800f8017e000a005f80608017e001a005f802a8017e07d2005f80358017e1256005f80f68017e042e005f80e18017e038a005f83c28017e12ae005f858e8017e08ca005f82388017e08da0468800ec303c003b001f000ec0014003b00c1000ec0034003b0055000ec24ac003b017d000ec007400bf089d002fc118c00bf0467002fc11ac00bf046f002fc017c00db006d0037c16e400df08cf0037c136400df049d0037c11c400df04650037c11b408d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x980068002603ae000980ed8002603d60009803580026125600098013800260012001d828580076073e001d819c80076038a001d8446801b200130c0f0004c009c0013000d0004c0154001303e90004c11ec001304070004c01ac0013092b0004c07b4001304810004c10b40013047d0004c10ac0013017d0004c00740013001f0004c011c001303750004c10dc00130a310004c1444001303670004c132c001300bd0004c0024007b003d03064011e181e004780138011e003a004780fe8011e001a004780eb8011e03b60047800f8011e114e0047802a8011e07d2004783ce8011e1256004780f68011e0902004782168011e08fe0047823d8011e00b6004780038011e14be004781258011e005a) (ReplayFast.packedGroup 2 0xc303c0003000d0000c0014000300550000c0744000301d70000c076c000301eb0000c01ac000302130000c24ac000300010004c002c00130009000ec2754003b07b3000ec27ac003b04c5000ec229c003b006d000ec0484003b002d028540026181e00098005800260002000980028002603a2))))
def a19 : List (Nat × Nat) := [(0,0x1c407800bc05801d), (10,0xed61c408083e00e8058), (13,0x7101f00f003c01c00c001e), (54,0xe204001f20e0054827c138098), (55,0x55507c02b00f002c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1181088004608f600118203800461256001180f68004611d6001185cc8004612520b9c8005c303c0017047b0005c0034001704070005c23ac001700cd0005c0544001709270005c139c0017047f0005c0004001700690005c1e74001700570005c2ce4001703e90005c2b5c001702110005c01ac001702130005c070c001706df0005c2404001700150005c2084001704010005c2b9c001706c303a540026001a0009802b800260002000982dc80026101e06cc8003c303c000f000d0003c0fa4000f00010003c2b5c000f08dd0003c118c000f04670003c11ac000f046f0003c12c4000f02110003c11fc000f00690003c11ec000f04070003c075c000f01db0003c24ac000f01ed0003c23ac000f00050003c077c000f08590003c0654000f00070004c284c0013049b0004c16e4001300090005c2ffc001702850005c049400170b910005c2084001705c50005c1f2c001700390005c110c001704e70005c146c001704010005c1da400170073031f40026181e000981088002600d600098261800260902000980df800260012000b813a8002e0cc6000b82b08002e0876000b843b8002e0ea6000b84978002e10e6000b83c9821c200130c0f0004c00040013000d0004c0fa40013006b0004c24ac001301ed0004c21240013047f0004c2f9400130bf30004c0064001300750004c09ec001305150004c07e411b1000786078001e1256000780ca8001e03be000780068001e07d2000780008001e15ae000781088001e08fe000780348001e08f6000782038001e00d6000781098001e03da000782408001e085a0007823e8001e0856000784758001e0986000785a28001e184e000782328001e08d2000782368001e08e2000785d48001e0e9a000785c78001e184a000780928001e17220007837a826ca000b0c0f0002c0034000b03e90002c0004000b0ad70002c12c4000b047f0002c01a4000b047b0002c101c000b006b0002c1204000b042d0002c11f4000b042b0002c23ac000b04c30002c2d04000b0b510002c2d3c000b02170002c126c000b04eb0002c23f4000b01250002c2e44000b07cb0002c110c000b04e70002c1004000b06c303b44000e181e0003823f8000e0002000380348000e03d2000380068000e0f3a000380f58000e00d6000384958000e03da0003823e8000e0856000384758000e0986000384248000e09020003823d8000e03ca000380728000e0a16000380ef8000e00ae000383348000e0cbe000385a88000e00660003810b8000e0f72000381e28000e1296000384558000e0df20003850b8000e008a0003836d8216a00030c0f0000c24ac000300010001c0604000701850001c0024000700030002c1624000b03570002c0a6c000b07190002c11740eed000386078000e1256000380008000e0302000380358000e1132000380048000e0f0a000384488000e00de000382c98000e08c6000382338000e08d6000382378000e001a000380028000e00aa000381f48000e08f6000382038000e0f3a000380f68000e08fa000382158000e11d6000382618000e10ce0003823f8000e00b6000380038000e1302000385368000e0e6e000385a98000e0ef6000380668000e0296000380018002e1526000b83598002e1296000b84938002e01e2000b838581d2a00130c0f0004c24ac001300010004c0604001305930004c118c001304670004c11ac0013046f0004c01ac001308990004c2244001301850004c082c0013000d0004c0014001300550004c0fa4001301d70004c076c0013079d0004c084c001301ed0004c12040013047f0004c11ec001300090005c205c0017078f0005c0d74001703a90005c16e4001704710005c016c001700070005c297c0017046d0005c1944001705f70005c11a400170b2f0005c1194001700970005c127c00170b310005c21b416cd0009860780026125600098000800260302000982c98002608c6000982338002608d6000982378002600d60009844c80026030a0009800680026000a0009802a800260012000b80fe8002e019a000b80598002e026a000b80248002e0016001184ce8004606be001182328004616f6001182348004608e2046c8005c303c0017000d0005c11fc001700050005c01540017092b0005c0004001701810005c164c001704630005c119c0017046b0005c11bc001700090005c07f4001700b30005c0334001701350005c0124001707c30005c023c001700630005c01ac001708910005c082c0017079d0005c084c001701ed0005c11ec0017005b0005c067c001706c10005c00dc13890009860780026000a000980138002612560009800080026030a000980c0800260416000980358002608fa00098215800260986000980048002e088e000b85a980d6a00130c0f0004c01ac001300010004c22640013092b0004c0604001305930004c118c001304670004c11ac0013046f0004c12c4001300050004c009c001300290004c16e4001304790004c2244001301890004c0034001300550004c0fa40013047b0004c101c001301d70004c076c001301ed0004c11f40013042b0004c130c001308490004c12040013005b0004c002400170b530005c17d4001703950005c11c40017087b0005c11b4001704690005c11940017049f0005c2d9400170b670005c06b4001704390005c1904001700110005c143c001700650005c07e40a2900098607800261256000980f68002608f60009823f8002600d600098000800261132000982dc8002608f20009800280026001a0009852f800260e160009802d800260f3a0009832880026004e00098483800260302000982cf80026067600098389800260e3e0009843d8002608ba0009824f8002608ca000982348002608da00098238800260012000b80318002e10da000b83478002e116e079e8004c303c001300070004c241c001300550004c0fa40013047b0004c101c001301d70004c076c0013092b0004c07b40013054d0004c2a2c0013051d0004c2094001300650004c26640de9) (ReplayFast.packedGroup 3 0xd000ec0334003b0057000ec0004003b092b000ec07b4003b08eb000ec11fc003b047d000ec11ec003b0049000ec01d4003b0adb000ec1b64003b0903000ec04440a8d0019860780066001a001980668006600ae00198237800660002001980eb8006600d6001984958006603da001985078006615b2001982468006601a60019851e80066114200198381824d2002b0c0f000ac11e4002b01fd000ac0034002b01d7000ac076c002b046f000ac002c002b08a7000ac11ec002b0407000ac23ac002b00cd000ac0544002b0927000ac21ec002b04e7000ac015c002b03e9000ac0004002b0ad7000ac24ac002b01ed000ac1304002b0041000ac2b6c002b0a0f024640046181e001180a880046019a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70004c015c001300cd0004c054400130b390004c139c001309270004c0024002b0105000ac2084002b06a3000ac2b9c002b0401000ac1b0c0e950009860780026003a00098006800260002000984958002603da000983198002607d20009856b80026002200098237800260012001580a88005608f20015800a80062003b0c0f000ec0544003b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4670004c11ac0013046f0004c0034001300010004c24ac001301ed0004c18cc0013047f0004c01a4001303e90004c11ec001304070004c1e74001308eb0004c2b5c0013) (ReplayFast.packedGroup 0 0x130c0f0004c000c001308dd0004c118c0013))))))
def a20 : List (Nat × Nat) := [(0,0xe200bc05801d), (1,0x15503880f003c80bc05201d), (2,0x3578710140079038818005e01d), (3,0x3880f003c81c40c002f014007803a010), (4,0x2aa07101e007903880bc03a010), (5,0x76b3578710202079038818405e01d), (8,0xd621c403c81c40c8061016807803a019), (14,0x71023a079038818405e01d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0002c1e74000b006b0002c1204000b042d0002c11f4000b042b0002c130c000b08490002c11ec000b01df0002c015c000b0b410002c1d3c000b0b4f0002c085c000b01c50002c0f04000b03cb0002c0a0c000b01050002c281c000b036f0002c0fd4000b0a570002c285c000b062f0002c03d40ae5000386078000e001a000380008000e1256000380f68000e0c660003823f8000e00d2000383ce8000e0902000382168000e08fa000382158000e0986000380018001600aa0005855c800160e1a0005856380016004e0005801680016026a0005806680016019600058063800160dea00058002800e608e2003980c2800e6031200398529800e608da00398233800e608d200398235800e608ca00398237800e6093a003982e2800e6168a071e8016c303c005b092b0016c07b4005b047f0016c0124005b00730016c1f0c005b068b026640016181e00058002800b60c46002d8238800b608da002d8234800b608ca002d8230800b608f6002d8006800b6080e002d81f4800b60002002d823f800b600d2002d8001800b60026002d801b800b600aa002d8495800b603da002d8319800b6120e002d82f1800b60902002d8216800b608fa002d8215800b60986002d8476800b6005a003980ca800e6168a0039800c800e6185a003981a9800e6021a0039808481f5a006f0c0f001bc24ac006f01ed001bc219c006f0849001bc107c006f03fd02fd400b6181e002d8002800b60eaa002d8001800b6004e002d8000800b61256002d80f6800b60f3a002d8006800b60e1a002d8563800b600aa002d8319800b60bc6002d81a4800b60936002d8466800b608de002d8235800b608ce002d8231800b608be002d800f800b6026a002d8065800b6018e05a68013c303c004f00010013c24ac004f01ed0013c1e74004f000d0013c1c34004f0ac70013c004c004f00550013c11fc004f00690013c2124004f00430013c28e4004f069d0013c195c004f05c70013c1334004f040f02b54007e181e001f80098007e00aa001f84958007e03da001f823f8007e0092001f82f98007e0f86079a800cc303c00330481000cc01ac003301bf000cc003400330055000cc241c003305e3000cc00040033047b000cc101c0033042d000cc11f40033042b000cc130c00330b45000cc213400330c2d000cc21d400330209000cc1bf4003308f7000cc10ec1105000586078001600060005800a80016001a00058000800161256000580f6800160e1a0005802a800160c66000581f4800160f3a000580358001608fa000582158001609860005856b800160f7a0005806080016003200058004800160c3a000582388001608da000582348001608ca0005823080016000a001f82378007e08d6001f82338007e08c6001f822f8007e15e6001f838f8007e16a6001f83558007e0292001f80748007e0b8e005c8004c303c001300010004c004c0013000d0004c0154001303e90004c11ec001304070004c1e740013092b0004c07b40013047f0004c11f40013061f0004c192c001309c70004c02240013002f0004c01cc0a3100058607800160006000580068001607d2000580008001615ae0005800c80016002a000580608001600aa00058483800160bc60005823d80016080e0005824080016085a0005823e8001608560005849580016098600058002800260012001f836f8007e032a001f85a2830b200330c0f000cc0054003300b9000cc03040033000d000cc00040033092b000cc07b40033070d000cc11ec0033047f000cc01a400330aa3000cc075c0033006b000cc24d4003308a1000cc165400330009000cc280c1841001586078005600020015800980056001a0015802a800560f3a001584958005603da0015816d82c1a00130c0f0004c0034001300010004c24ac001301ed0004c1c34001307bd0004c01540013047f0004c01a40013047b0004c101c0013079d0004c21240013047d0004c1da4001309bf0004c187c001305c70004c02240ddd000386078000e0422000380068000e0002000384958000e03da000383198000e00d60003823e8000e0856000382618000e00060009810580026115e000983a780026030a0009844c800260bfe000983998002603be0009822e8002601ca000983398002604b60009824e8002616a6000982328002604a6000982348002602960009823680026159a04708001c303c0007000d0001c00040007092b0001c07b4000706330001c01ac0007047d0001c10ac000708eb0001c130c0007047b0001c000c001308dd0004c118c001304670004c11ac0013046f0004c12c400130009000ac188c002b0755000ac2784002b0471000ac11b4002b0469000ac1194002b0c27000ac2d4c002b049b000ac015c002b0015000cc28340033014b000cc2b640033013f057d40056181e001580068005600060015846e8005608c6001582338005608d60015823780056096200158004800560eaa001580358005609860015823e80056085600158495800560002001580f6800560c66001583118005608e2001582368005608d20015823280056184e001585a9800560936001580668005600ae0015840e800560bae001583ce800560426001582408005608fe0015823d800560d0a00158480800560cd20015800a800660092001980408006615b6001982bd800660412001980448006611ee001982df80066034e027c800ac303c002b0481000ac01ac002b0003000ac2374002b0463000ac119c002b046b000ac11bc002b04b1000ac175c002b0009000ac1a14002b01bf000ac19a4002b0213000ac2074002b0901000ac0034002b0755000ac130c002b047d000ac10ac002b092b000ac0004002b01ed000ac18cc002b0623000ac11c4002b046d000ac11a4002b0465000ac309c002b0b53000ac126c002b0057000ac0844002b042d000ac2124002b04df000ac283c002b0ad9000ac09dc002b01f3000ac1f7c002b0663000ac21dc002b0a49000ac0764002b0753000ac24bc002b0193000ac10d410e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1db0023c0034008f01d70023c0004008f092b0023c07b4008f06330023c0094008f00050023c0394008f00390023c010c008f00450023c2374008f04630023c119c008f046b0023c11bc008f04b10023c175c008f047f0023c01a4008f03e90023c11ec008f04070023c1e74008f006b0023c084c008f08490023c085c008f04c50023c25b4008f05b90023c0414008f0a3b0023c2b9c008f00c90023c034c008f0adb0023c1454008f06270023c005c008f04cd0023c2fbc008f06f70023c01fc0a45004586078011600d60045844d801160cd200458020809e200870c0f0021c00040087000d0021c24ac008701ed0021c11fc00870be50021c01d4141d004186078010609020041803580106037e0041844d80106038600418261801060cc6004182b08010608760041843b801060ea6004184978010610e6004183c9821c2007b0c0f001ec076c007b000d001ec075c007b0003001ec0004007b092b001ec07b4007b0633001ec0094007b0005001ec0394007b0039001ec2374007b0463001ec119c007b046b001ec11bc007b04b1001ec175c007b006b001ec084c007b0c27001ec229c007b0465001ec085c007b01c3001ec0714007b096d001ec11a4007b0aed001ec11c408d900398607800e611ba00398231800e608ce00398235800e608de00398258800e600d600398109800e6093600398275800e60b72003984c3800e6098a0039831a800e6114e003980368094a000b0c0f0002c0004000b) (ReplayFast.packedGroup 0 0x23c303c008f00030023c00f4008f))))
def a21 : List (Nat × Nat) := [(1,0x5540e201e405e01d), (2,0x7101c0078017808403a010), (4,0xe204b80e206b02880bc03a011), (10,0xaa81c402800bc03a011), (12,0x5d22aa07102000ff07080bc03a011), (15,0x5d00e2046405a01d00c8048022006), (19,0xaa81c402d80bc03a011), (22,0x5540e2046405a02a00e8064022006), (27,0xe201e40ca03801680a802800c), (28,0xe2038013809803c0180050010), (30,0x155038809e03880bc03a010), (32,0xe203fc19a09f), (33,0x388071030813405e01d), (34,0x3880ff04f81e0098010), (35,0x155038810103880bc03a010)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2f0004c00f4001300150004c0744001300030004c0004001301e90004c0034001301d70004c076c001301eb0004c24ac0013020b0004c0304001300b90004c0064001300450004c0024008f01050023c142c008f00470024c01b40795002f8607800be001a002f8000800be08fe002f8034800be007a002f8495800be03da002f83ce800be0e1a002f8563800be005a002f800a800be00aa002f81f4800be08f6002f8203800be08fa002f83b3800be0a46002f8044800be005e05188004c303c001300030004c00f4001300150004c0304001300b90004c0064001300450004c011c0013000d0004c00040013092b0004c07b40013070d0004c1ef4001300090024c168c0093063d0024c004c0093047f0024c01a4009303e90024c11ec009304070024c01ac009302130024c219c009308490024c085c009301c50024c25b4009305730024c0414009304b50024c0ff40093011f0024c12ec0bf5004780358011e11360047802080ed2008b0c0f0022c0064008b003d0022c0054008b00c10022c0034008b00010022c24ac008b01ed0022c18cc008b00030022c082c008b00db0022c11c4008b046d0022c11a4008b04650022c1184008b00550022c241c008b05e30022c11ec008b04070022c075c008b01db0022c01ac008b02130022c30b4008b08a70022c041408a50019860780066007a0019800a80066018200198006800660002001984958006603da00198319800660006001981058006601b6001982388006608da001982348006608ca001982308006600aa00198483800660bc60019823d80066080e00198035800660902001982168006608fa00198215800660986001980e380066111a001985a28006600320045861680116020a0354801ec303c007b0003001ec0034007b0001001ec24ac007b01ed001ec18cc007b01e9001ec075c007b01db001ec07ac007b006b001ec084c007b0025001ec0014007b00e5001ec2374007b0463001ec119c007b046b001ec11bc007b04b1001ec00f4008b078f0022c11c4008b046d0022c11a4008b04650022c309c008b00450023c22bc008f01850023c224404ad00458607801160bae004580358011604260045849580116103e004583d880116098a0045831a8011600da050a801ec303c007b01db001ec0034007b01d7001ec000c007b0001001ec24ac007b01ed001ec18cc007b0025001ec0014007b00e5001ec00e4007b08dd001ec118c007b0467001ec11ac007b046f001ec12c4007b05d7001ec11fc007b0069001ec07a4007b03e9001ec11ec007b0407001ec1e74007b01eb001ec1204007b042d001ec11f4007b042b001ec130c007b0849001ec082c007b003d0022c010c008b00450023c011c00930a050024c17fc0093050b0024c11740093006d0024c120c009307b70024c16e4009301050024c053400930a3b0024c2b9c009308630024c034c00930adb0024c1454009306270024c005c009304cd0024c2fbc009306f70024c01fc0a45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x330003c2374000f00070009c118c0027003f0009c013c002700350009c119c00270beb0009c11ac0027046f0009c12c400270c290009c00ec002700090009c0414002701490009c049400270b910009c208400270b970009c12b40027041b0009c1d2c002705af0009c17ac1025000986078002600d6000981098002609860009823c80026129a0009853380026087608828001c303c0007047f0001c0004000700690001c0034000703e90001c1e740007006b0001c084c0007092b0001c07b4000708490001c11ec000700030004c00f4001300550004c004c0013070d0004c0054001300270004c2b1c0013002d0004c04d400130009000cc006400370551000dc0324003700e1000dc169c00370515000dc01d40037068b000dc29cc003704cd000dc24f40037041b030340066181e0019800480066005e00198006800660002001984958006603da0019801e8006615720019802a8006603a200198001800660c66001980f48006603ae001980ed8006603d6001980358006611da001980ca800660032001b82d18006e1426001b800d8011e0dba004780228011e030a0047844880dba008b0c0f0022c24ac008b07b10022c01b40a15001b86078006e0036004584958011611f6004580c280dca00370c0f000dc01ac00370215000dc226411f5001986078006600d60019824080066085a0019823e800660856001984958006609860019844680066168a0019800d80066030a03328004c303c0013) (ReplayFast.packedGroup 3 0x89900044001e181e000781088001e00060007823f8001e0002000780348001e001a000781f48001e08f6000782038001e03ae000780ed8001e0f3a000780f58001e11d60007856b8001e000e000b80fe8002e00ae000b80668002e0dc6000b80a88002e0086000b84938002e1672000b82738002e11ba000b82318002e08ce000b82358002e08de000b86148002e0132000b80058004e0022001384538004e091a001380208004e114a0013823c8004e12d2001385068004e15ce001382008004e0d86074a8003c303c000f000d0003c0fa4000f00010003c2b5c000f020b0003c000c000f047f0003c01a4000f047b0003c101c000f079d0003c24ac000f01ed0003c23ac000f08670003c2124000f))))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1980068006600d60019824080066085a0019823e80066085600198495800660986001980e380066168a0019850280066120a00198004800660016001980c2800660026001984c080056046e016e8009c086c002702490009c16740027071704064002e0c46000b84e88002e08e2000b82308002e08da000b8234811920013006b0004c11e40013) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27803f8009e0bbe0027834f8177200370c0f000dc1ea4003705f5000dc22bc00370471000dc25540037046d000dc118400370469023240066181e00198003800660006) (ReplayFast.packedGroup 0 0x5e08f6001782038005e0f3a001784248005e0df20017826b8005e002e))))))
def a22 : List (Nat × Nat) := [(1,0x2aa071005e01d), (3,0x38807903880bc03a010), (4,0x3b587101c207e), (5,0x55507802400e0010), (9,0x5550540240050010), (10,0x55504f024003c010), (11,0xe801c403901b80b405802a00c005e02d01500a404001d00c8050014006), (12,0x3880e103c80bc03a010), (13,0xaaa1c407001c00c0010), (34,0x73f0e204001e00e005702b013e09c04c02400f0070)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1603 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1603 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1603 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1603 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1603 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1603 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1603 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1603 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1603 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1603 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1603 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1603 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1603 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1603 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1603 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1603 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1603 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1603 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1603 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1603 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1603 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1603 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1603 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1603 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1603 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1603 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1603 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1603 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1603 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1603 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1603 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1603 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1603 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1603 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1603 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1603 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1603 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1603 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1603 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1603 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1603 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1603 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1603 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1603 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1603 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1603 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1603 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1603 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1603 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1603 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1603 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1603 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1603 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1603 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1603 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1603 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1603 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1603 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1603 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1603 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1603 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1603 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1603 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1603 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1603 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1603 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1603 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1603 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1603 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1603 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1603 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1603 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1603 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1603 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1603 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1603 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1603 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1603 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1603 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1603 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1603 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1603 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1603 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1603 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1603 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1603 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1603 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1603 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1603 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1603 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1603 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1603 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1603 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1603 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1603 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1603 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1603 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1603 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1603 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1603 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1603 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1603 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1603 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1603 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1603 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1603 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1603 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1603 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 52, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1603 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<6964) : outRef i%2≠0 → outRef i/2<1603 ∧ newAt (outRef i/2)=i := by
  by_cases he0_54 : i<3456
  · by_cases he0_27 : i<1728
    · by_cases he0_13 : i<832
      · by_cases he0_6 : i<384
        · by_cases he0_3 : i<192
          · by_cases he0_1 : i<64
            · have h := routePg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · by_cases he1_2 : i<128
              · have h := routePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
              · have h := routePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · by_cases he4_5 : i<320
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
        · by_cases he6_9 : i<576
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
      · by_cases he13_20 : i<1280
        · by_cases he13_16 : i<1024
          · by_cases he13_14 : i<896
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
          · by_cases he16_18 : i<1152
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
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
        · by_cases he20_23 : i<1472
          · by_cases he20_21 : i<1344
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
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
    · by_cases he27_40 : i<2560
      · by_cases he27_33 : i<2112
        · by_cases he27_30 : i<1920
          · by_cases he27_28 : i<1792
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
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
        · by_cases he33_36 : i<2304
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
      · by_cases he40_47 : i<3008
        · by_cases he40_43 : i<2752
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
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
        · by_cases he47_50 : i<3200
          · by_cases he47_48 : i<3072
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
          · by_cases he50_52 : i<3328
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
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
  · by_cases he54_81 : i<5184
    · by_cases he54_67 : i<4288
      · by_cases he54_60 : i<3840
        · by_cases he54_57 : i<3648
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
          · by_cases he57_58 : i<3712
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
        · by_cases he60_63 : i<4032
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
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
      · by_cases he67_74 : i<4736
        · by_cases he67_70 : i<4480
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
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
        · by_cases he74_77 : i<4928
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
    · by_cases he81_95 : i<6080
      · by_cases he81_88 : i<5632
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
          · by_cases he84_86 : i<5504
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
        · by_cases he88_91 : i<5824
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
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
      · by_cases he95_102 : i<6528
        · by_cases he95_98 : i<6272
          · by_cases he95_96 : i<6144
            · have h := routePg95 ⟨i-6080,by omega⟩
              rw [show 6080+(i-6080)=i by omega] at h
              exact h
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
          · by_cases he98_100 : i<6400
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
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
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<6964 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<6964 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<6964 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<6964 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<6964 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<6964 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<6964 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<6964 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<6964 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<6964 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<6964 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<6964 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<6964 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<6964 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<6964 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<6964 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<6964 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<6964 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<6964 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<6964 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<6964 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<6964 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<6964 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<6964 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<6964 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 3, newAt (1600+i.val)<6964 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1603) : newAt i<6964 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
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
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := newPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
