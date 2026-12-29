import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x8a69347295cfc64d162b18a5e28120248563a5084f196c6763d646528a5a280897a24589fa25c890cf7009a4e8d060ce82171c61026185a8896e24230b0465118a240270084a05d483a1a282450db01570acc45b115045305481510ab82ad0a8826b094c24c095024d03000bf0510143 else 0x8c3a2b78a76288899624d5a3d1c25a491c35ecd11a44b965e57595db5e48f883e495813e34f8c5da8f8f3e397848ada29c8a1e2648930d69359cd6a5b94d6c5c14c5e31acc6c317564c31a95cc57389fb27b157827d49f45ae16d01a9d5711a7869d57286a358d62b5113c2f30bc558e) else (if page < 3 then 0x7c65a7e7c55e6c683de687a7998b7a5d9897a49bf96ef1d946f49ced740dd846bc1d626bc9d68758da677581cb772bd97472adbf66d95af66389a476855a0d682d8d6654d7495d2d74e5f5e31d8c6e3118aea2a08a2e268894171f8a2a3198c3e2b88a7a289899a24e5bb529d4a992a9 else (if page < 4 then 0x122439409d410c83020c183160c2831a0c9832a0cb86fe1ff88420648162063819a1f47fd1ff67fedff57e31f8b7d55f517d75efe7809db476f1dbf7509d3e74fe118844612b84954775231e3c75513934e5939072752b14ad1c427ba5f4070a9ecd7dc1c327b71edb7cd5ec179c1f1d else 0x1434508141c506141050314004fd13ec4f613d44f413cc4eb13944d713584cf13384cd132c4ca13104c213044be12e84b912e04b612d44af12b84ad12b04a7127449c126c49460518125ffd7ef5f657bd5ead7975dd57525c8570d5c016ee4f4d1d744d4f933a78d7631b89fe21746af))) else (if page < 8 then (if page < 6 then 0x23648d823448d0233c8ce23348cb230c8c022fc8bd22f08bb22e48b722bc8ae22b08a3223487b21e487821d886921a08671d0071d1c5c7161bec6f21bc46ec1b9457615d457415c456f15b856d15a056715985641580559154c552154454f148c522148451f147851614545141448510 else (if page < 7 then 0x2b74ad52b50ad32b48ad12b30aaf2ab8aad2aacaaa2aa4aa72a98aa32a88aa12a80a9e2a70a9b2a68a992a54a932a48a912a40a8f2a38a8d2a2ca8a2a1ca862a08a7d29f0a7229c4a7029b8a6d29a0a652988a6124ec93924e093224b892d24b09282488921247091723788dd23708da else 0x3b2ceca3b20ec73b0ceb43acceb23ac0eaf3748dd036acda43674c12303cc0d302cc063000bfe2fe8bed2f90bdc2f6cbda2f64bd82f5cbd62f54bd32ee0bb02ea4ba82e94ba42e74b972e58b942e48b912e3cb8d2e28b882c20b072c18b022c04b002bfcaf82bdcaf62bd0aed2bb0ae5)) else (if page < 9 then 0x42fd0bd42d90b142b909f427909d426d09a426509840c503040bd02c40ad02a4095024408d022408501c4069019405d00f402d00a401d0064015004400d0024004fe03f7cfde3f70fdb3f5cf253c90f233c78f1d3c70f1a3c64f173c50f0b3c24f073c14ef43bccef13bbceee3bb0ecd else (if page < 10 then 0x71f995463958d863457de56695165da55974d20b5e415d3464f487dc38f92e447c8d931b880d38d763598d3d7f15f297c65f1173c5ced73a5cdd7335cc973157d55ef57a15be56e15af514d4525145450510d442510543e50d142f50b542c50ad0db43690d943490d143310cb43250c6 else 0x5f6d7da5f7203c4d0dfdf497d811602a3578d3a34d8d3234a8d263488d1e3468d163448d080394f8cf9e06ed47b1fd0bff3c587f62e54d0e3c610c84328e594fcccda2e1d2da3b313f2726618c879220f8771d7584b5cc586721988611d2b7f85c727241e7a79c990b79b5e6b7215c81)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x6b059c36b261b801a93564a9416a7e1416251adc5a44840707f49abc10797588d4cf313090b0c24fde7e6cf183a00cdaaf7a081215fd209d746d12244c17b544c5aa96ae235020207f5659219435f400d437d0343ca148f5d1d6cd5b3962d2c2c93e5e0976557097d504895675fdd7fc else 0x3328947176d2dd4b4df0c52194694fc02374b6d3f60010d0b344cd090858dfc08642154b5c00006813ef0f5c3f4460d1840f5441410a81c10bf81e51d9c1df069db478045481671a05c6a819298735b87672db898076019825a079826e07c8419b3a7a0d9b58269b216c55818841e136) else (if page < 14 then 0x3321cfc08b0984473969b5c950353ca50e0524156858b95c340d8f2a58bd6f552450e155a569f3adceb85bbd5a40b35da78180a0e5b1a068869c0770e60e0b395ce4c5c880b61f0cfb529087bc0a440b37be5f437e55cef674a05367559816d0a04a6c9946821820bb75419bd68c98ad else (if page < 15 then 0x7164e0a10191265c3e04e5f49d7f397175731988138d50df61fdc1ae1a35e540f50ad67d30f323a5ce9615dcfe550fd97f5d1423d64056a35d79d1c6a95cf280318fa6c903a726dc67f0496358698061d5d58766760802f01adc6a76c0df503587615f8e35b5d4d69a5a916e210043f5 else 0x63fc4e86601a733c7cc615229f44516d8057be1bc15f3dbc01345bcd139c4bc2f9c89d24bde7f2c24a772208b9a725d56543710de5f34f27712dd3d77f1d3c79f5db57e7938f0fc080520581983324e4a3150463070c61b4d6c2c50bdca0f30dc43733640df4aa1aad74b1ad364000d8))) else (if page < 19 then (if page < 17 then 0x4631c5b3d4d17f450a01e51bd47d071dda10fc89f30f3d909786068081259db52089fa71d1e163ad912510418d07ae915b3ae8cee308cc625d7512044b575b262c9b820301ca1de1b381978080173c27b37fc11f194cf9f3d6c6373d71cf97618e0638154884a88a104b3458e1dc8642 else (if page < 18 then 0x6a8d98371c46644a0927e0769f0d7855cf66e15e0f6efd45637ecad05f5219a7ec928163f9c7b34319d6785e1d75d51480626d8041dc5d997195f7e07f9b1b77d16a0829da042185f5f2c28578218d03250a4f1b3bd8940237d69824f4c172c34bdd7e3cd903646168608d9c287617b4 else 0x35d146e69bdc607258ea44aee20881bcebd7715ddc6cddecb5f15f3d822dce9744189a1ac80725cfe20612fd73d618d8ae304e1d240cc88329e48c143350a1409dd4a619dd806c7d89c61a1fe97f9c6e07811dfe85f181b67018a73aed4745214f902e6d7f870f8bd1105c89f5c90643)) else (if page < 20 then 0x16bc43133dc27e110860a065065f10c8e5f1da0e53341dcf182518bb265c1ce0758e5427f49ff4a5dcc9629189582c02cf16b9ab203a0e4e79409f879706b34741a776619ec23d7a20c83217fa82f59dd72817c84d25cff777cb035131d8e62f9ef51a39eb97b5dac31a0c1b969d0d6f else (if page < 21 then 0x73b1d8f816e03d2708806198db17523604b7344ab5472d8e4238cab2474dd1e68c0c1d86841d3795d5e075603cb215c2f919106041739d9e4614c103039d837321c164d709de4a917d184dd7ac07850ce1fb59f76aa0864627916862f17cb5fd81b01d8df008d4620d45a448f41e042f else 0x23603de460871ddd4c3de909662657cc3dec65c184cc1c14e5f566115aa76ac584e51a974c7b6856a7e5220567d98ba1989bad76d8e931835d40)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x256a3918e463918e463916315ba543f23918e463918e46391779c6a18e463918e445c613000002a6498e272607118709d32eedef800041f92589da24fd05e3162c61978353f821f09c82021d151631dab2870ee072e0a953b74a044fe4c6e1890f0e2010d57746ca034fedcf04fdc5d3 else 0x8e445ac8e463918e44c5e8e44c388e448038e463918e46391264a3918e463918e463912a963918e4458a8e463918e463918e463918e463918e463918e463918e4457a8e463918e463917c4639131963918e463918e463918e463918e456af1dea3918e463918e463918e463918e46391) else (if page < 3 then 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391762e3918e463918e463918e463918e463918e463918e463918e463918e45d148e463918e463918e463918e463918e463918e463910efe3918e463918e4639116b63918e463918e44e708e46391 else (if page < 4 then 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e441d23b863918e463918e463918e463918e463918e463918e463918e463918e463918e463918e4639139ee3918e44e6f8e46391 else 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391))) else (if page < 8 then (if page < 6 then 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391 else (if page < 7 then 0x8e463918e463918e4639118823918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391 else 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e453f38e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391)) else (if page < 9 then 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391 else (if page < 10 then 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391 else 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x8e463918e463918e463918e463918e463918e45d1c8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e4461e8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391 else 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391) else (if page < 14 then 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391 else (if page < 15 then 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391 else 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391))) else (if page < 19 then (if page < 17 then 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391 else (if page < 18 then 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391 else 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391)) else (if page < 20 then 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391 else (if page < 21 then 0x8e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391 else 0x23918e4639118763918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e463918e46391)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x292129bb03d80f40777603d01d806eec07a03b015dd80fc07a03b9b84be6e1299b847e6c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02fc4062029008f101880bc023c406202f014e202f01480465e12997847e5e1199784465211f94846652111e206901880a7480a404e009ce037017809f7017809c00fb80bc052027c202100c80470808403e011c202100f8066100f80640231f08cc7c223840be02100fdf00f805c01f0807c02e00f8c844708164042019ae03700f805f700f805c00fb807c032017e205101880461008803c0130804401e00dbc03e00f003de01f007802e780bc02200f9e01f008803ef00f804401f7804401e007f804401e007bc02200f005fc02200f005cd0088034017a4092029004e20290088026100c804401324052011004d201900880269008802400b9008802400b48044012007c8044012007,0xa520a3c0a0d09de09af0980096a0954093e08da08ab087c084d081f07f107c307960780076a0754073e0728071206fc06ce06a006720645061805ea05bc058e0561054b0535050704d904ac04960468043a040d03e003b203850358032b02fe02d002a202750248021c01ef01c301950167013a010d00df00b200850059002c0000) else (0xb88586e212fb884a6e211fb88466e21118103881a40a3c40da069018c081c40de051e206f03480c6040fe071037f1037813c05ffc0e206f017ff03881bc09fc40da065026f103681ac09b0207903881a7881a4092029f207103480a7c81c40d2049f206903280a7881a40ca029f20710348197c81a40ce029e206903380a7c81c40d2067b084bec2129b0847ec2119b08447081740b2021c205f02880870817c0b202181030817c0b3840be05d010c081840be05dfe05f027807ff817c0b601ffe06102f807f0817c09e01ffe06102f813f0817c0b601fc205d02a8137081740b604df206102c806708164092019f206102c8127c81640aa019c205902a8067c81840b2055f206102c815f881840a2011e206102881278814409a011c20510268047881840a204de20510278047881840a204fa784be9c0ce03701780a004f025003b5813c09600bd604d025802f5816c09a04b,0xa9c0a860a700a5a0a440a2e0a1809e909bb098c095e092f090108d308a508770849081a07ec07be079007620734070606d806aa067c06660650063a0624060e05e005b205840555052704f804ca049c046e0440041203e403b60388035a032c02fe02d002a202740246021801ea01bc018e01600132010400ee008a005c002e0000)) else (if page < 3 then (0x1d60bb05682aeec15a0ab045dd82bc15a0abe905882a414b620a90528226c41520a7052f382dc15e0a7b7057829c10fce0b7054829edc1520a7043db82bc1520a7e10608284123820a104c8247841820a104ee0828413a091c10508274133820a104f82670414209f04ed0827412a08ddd05082741374209d04d82376c17609f04ded82ec13a09bbb04e826c1177609f04e826f5c16e09f04beb82dc132097b704c825c10f6e09f04c825f041620a1048e782bc13e08fcd056827411b5a09d0468216b413a08d045f48324152089d90648264113920a904c8226a4132089042e482641120878103c81c40c30207f0388186040fe079030c081fc0f2071bf85e6fe171bf8586fe12fbf84a6fe11fbf8466fe1118103f81dc0bf7d08fde42e3790b0de425f79094de423f7908cde42230207903b8167c81dc0ae037f207703380dff81e40ee037,0xa2d09fe09cf09a009710942091308e408b508860857082807f907ca079b076c073d070e06df06b006810652062305f405c5059605670538050904da04ab047c044d041e03ef03c0039103620333030402d502a6027702480232021c020601f001da01c401ae019801690153013d0127011100fb00e500cf00b9008a005c002e0000) else (if page < 4 then (0x23c01f1a00d89004c28016020f10708306020f90708306020f90788306020fd0708306020fd0788306020fd07c8306020ff07c8306020ff07e8306020fd07a8376020fd07a83b6020fd07d83d7fc1f60eb05dfe83ec1b60bbfd07d83ac177fe0fd07d82ee020f907a83a7dc1ce0d705bff83dc1ae0b7ff07b839c16ff20f706b82dffc1de0cf057f883bc19e0affd076833415bda0e506682b7f41da0e5056fc83a41920a9ff06f833c13ffa0dd0668277f41ba0d504efe83741b609df906c8324133b20d50648267641ae0c904cfc83641ae0c9f1068833c193d60db067832f6c19e0cd065e082f81780b805802800810006082f81780b80580102020c10588287e817c0bc05d82c815409afb05d826c077f60bb05580eeec15609b01dfb02f81700b7059029812dee0b704b80dfdc16e0a701bf88304162091f106082c4153e20c105882b7041620ad048e082c415a0a9f106082c415f820b10578247c41620af054e082c415e0a9c105882bc15b620af05682a7b41620ad052f582ec15e0ab,0xc020bed0bd80bc30bae0b7e0b4e0b1e0aee0abe0a8e0a5e0a2e09fe09ce099e096f0940091108e208b208830854082507f607c707980769073a070b06dc06ad067e064f062005f105c2059305640535050604d70481042a03fa03a403750346031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x6402b01200480160043f815009003f00a0021f80a804801f0050010f805402400f00280087802a012007001400438015009003000a0021900a80480120050010ae054024005c0280085602a012002c0140043f812007e0118043f012007c0118043e01200780118043c01200700118042b012002c0118043f013c09003e00780215809e04800b003c010a804f024005001e0087f027012007e00e0043f013809003e0070021f009c04801e0038010f004e02400e001c00870027012006000e0042b813809001700700215809c04800b0038010a804e024005001c0084f027012001e00e0043f813009003f0060021f809804801f0030010f804c02400f001800878026012007000c00438013009003000600215c09804800b8030010ac04c024005801800854026012002800c00426012002300c00427013009000e0060021fc09003f004c021f809003e004c021e0090038004c02158090016004c02101040ff81ffe40f3ee077f1038f781bfb40dbd2069e5032f081877c0bfba05ddb02dec8166f407b62031af017d480a69c04f420219f00fcc80665c02f22011,0xcdf0c960c4d0c040bbb0b720b290ae00a970a4e0a1209d6099a095e092208d90890084707fe07b5076c072306da0691064805ff05b6056d052404db04920449040003b7036e033202e902ad0271023501f901e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 8 then (if page < 6 then (0x38015c09803000b80319c0ae04c013805c018fe05602600fc02c00c7e02b013007c0160063e015809803c00b00315809803980b0031e00ac04c01c0058018e005602600c002c00c5702b013002e0160063f815009803f00a0031f80a804c01f0050018f805402600f002800c5402600e602800c7802a013007001400638015009803000a0031980a804c0130050018ae054026005c02800c5602a013002c0140063f013007c0118062b013002c0118062b813c0980170078031fc09c04c01f8038018fc04e02600f801c00c7c027013007800e0063c013809803800700315c09c04c00b8038018ac04e026005801c00c54027013002800e0063e0180078020004f00158040016004fe0150078014004fc0150070014004ff013807c00e004eb813802e00e004eb013802c00e004ff013007c00c004eb013002c00c004ff81f809003f01f0021fc0f804801f80f0010fc07c02400f80780087c02400f00730087f03c012007e0380043f01e009003e01c0021f00f004801e00e0010fe07002400fc0600087e038012007c0300043e01c009003c0180021e00e004801c00c0010fc06702400f804e0087c03301200780260043f819009003f0120021f80c804801f0090010f806402400f00480087803201200700240043f815c09003f00b8021f80ae04801f005c010f805702400f002e0087802b812007001700438015c09003000b8021fc0ac04801f8058010fc05602400f802c0087c02b01200780160043c015809003800b0021c00ac0480180058010,0x118a114110f810af1066101d0fe10f980f4f0f060ebd0e740e2b0def0da60d5d0d140ccb0c820c460c0a0bc10b780b2f0ae60a9d0a540a0b09c20986094a090e08d20896085a081e07e207a6075d071406cb068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 7 then (0x3e019009c03c0120039fc0c004e01f808001cfc06002700f804000e7c03001380780200073001380730200073c018009c0380100039900c004e012008001cfe05702700fc02e00e7e02b813807c0170073e015c09c03c00b8039e00ae04e01c005c01ce005702700c002e00e6702b813804e01700732015c09c02400b8039800ae04e010005c01cfe05602700fc02c00e7e02b013807c0160073e015809c03c00b00395809c03980b0039e00ac04e01c005801ce005602700c002c00e6702b013804e01600733015809c02600b0039900ac04e012005801cae056027005c02c00e7f02a013807e0140073f015009c03e00a0039f00a804e01e005001ca804e01cc05001cf005402700e002800e7002a013806001400733815009c02700a0039900a804e012005001cc0054027008002800e5702a013802e0140072b015009c01600a0039c009c030008c0395c09c017008c0395809c016008c039fc09e04e01f803c01cfc04f02700f801e00e7c027813807800f0073c013c09c0380078039c009e04e018003c01cc004f027008001e00e57027813802e00f0072b013c09c01600780395009e04e00a003c01cfe07e02600fc07c00c7f03e013007e03c0063f01f009803e01e0031f80f004c01f00e0018fe07002600fc06000c7e038013007c0300063e01c009803c0180031e00e004c01c00c0018fc06702600f804e00c7c03381300780270063f819809803f0130031c00cc04c0180098018fe05702600fc02e00c7e02b813007c0170063e015c09803c00b8031e00ae04c01c005c018,0x11f211a91160111710ce1092104910000fb70f6e0f250edc0e930e4a0e010db80d6f0d260cdd0ca10c580c0f0bc60b7d0b340aeb0aa20a590a1009d4098b094208f908b00867081e07d50799075d072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xfc05702a00f802e0147c02b815007801700a3c015c0a803800b8051c00ae054018005c028c005702a008002e0147f02b015007e01600a3f01580a803e00b0051f00ac05401e0058028f005602a00e002c0147002b015006001600a3f818007e020008fe0180078020008ff015807c016008f00158040016008fe0150078014008ff81f809e03f01f003dfc0f804f01f80f001efc07c02780f807800f7e02780f807300f7e03c013c07c038007bf01c009e03e018003df00e004f01e00c001ef007002780e006000f7e033013c07c026007bf019009e03e012003dfc0c004f01f808001efc06002780f804000f7c030013c078020007b0013c073020007bc018009e038010003dc00c004f018008001ece060027809c04000f66030013c04c020007b2018009e024010003df80ae04f01f005c01ec0057027808002e00f7f02b013c07e016007bf015809e03e00b003de00ac04f01c005801ee005602780c002c00f5702b013c02e016007bf815009e03f00a003df80a804f01f005001ef805402780f002800f7802a013c070014007b8015009e03000a003d980a804f013005001ec0054027808002800f5702a013c02e014007ab015009e01600a003dfc0fc04e01f80f801cfe07c02700fc07800e7e03e013807c03c0073f81e009c03f01c0039f80f004e01f00e001cf807802700f007000e7802700e607000e7f038013807e0300073f01c009c03e0180039f00e004e01e00c001cf007002700e006000e78033813807002700738019c09c0300138039c00cc04e018009801c,0x11d8118f114610fd10b4106b10220fd90f900f470efe0ec20e860e4a0e0e0dd20d890d400cf70cbb0c720c290be00b970b4e0b050abc0a730a2a09ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01ff01b6016d012400db009200490000))) else (if page < 9 then (0x3e019c0ae03c013805de00ce05701c009c02efe06602b80fc04c01770033015c06002600bbf01900ae03e012005dfc0c005701f808002efc06002b80f80400177c030015c07802000bbc01800ae038010005dc00c0057018008002ece06002b809c04001766030015c04c02000bbf81f80ac03f01f0059fc0f805601f80f002cfc07c02b00f80780167f03c015807e03800b3f01e00ac03e01c0059f00f005601e00e002cfe07002b00fc0600167e038015807c03000b3e01c00ac03c0180059c00ac0398180059e00e005601c00c002cf806702b00f004e01678033815807002700b38019c0ac0300138059f80cc05601f009802cfe06402b00fc04801678032015807002400b3801900ac0300120059fc0c005601f808002cfc06002b00f80400167c030015807802000b30015807302000b3c01800ac0380100059c00c0056018008002cce06002b009c0400167f02b815807e01700b3f015c0ac03e00b8059f00ae05601e005c02cf005702b00e002e0167002b815806001700b30015c0ac02000b8059fc0fc05401f80f8028fe07c02a00fc0780147e03e015007c03c00a3f81e00a803f01c0051f80f005401f00e0028f807802a00f00700147f038015007e03000a3f01c00a803e0180051f00e005401e00c0028f007002a00e00600147f033015007e02600a3e01980a803c0130051e00cc05401c0098028e006602a00c004c0147f030015007e02000a3f01800a803e0100051f00c005401e0080028f006002a00e004001470030015006002000a3301800a80260100051fc0ae05401f805c028,0x122611dd1194114b110210b9107010270fde0f950f4c0f030eba0e710e280ddf0d960d4d0d040cbb0c720c290bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 10 then (0x4e826412b4e089043d2823410b4a089042c6822410bdc0e7b40d604bda065022ed0348196e816c097f407a03bf407601df407602d8203d01df501efa015f404be80e7b01b80ce7011dc0271401a005e8072de2c703d846affe07e03e00fc07c03c7f03f01e007e03e01c3f81f00f003f01e00e1f80f807801f00f0070fe07e03800fc07c0307f03e01c007e03c0183f01f00e003e01e00c1f80e003e01cc0c1fc0f007001f80e0060fc07803800f80700307c03c01c00780380183f01f00ce03e01e009df80f006701f00e004efc07003380f80600277f03e019807e03c0133f81e00cc03f01c0099f00e006601e00c004cfe07c03000fc0780207e03e018007c03c0103f818007e0398103f018007c0398103f81c00c003f0180081f80e006001f00c0040f807003000f00600207803801800700300103e019c0c003c0138081fc0cc06001f8098040f806603000f004c0207803301800700260103801980c00300130081fc0fc05701f80f802efe07c02b80fc0780177e03e015c07c03c00bbf81e00ae03f01c005df80f005701f00e002efe07002b80fc0600177e038015c07c03000bbe01c00ae03c018005de00e005701c00c002e,0xdb70d950d730d510d2f0d0d0cf90cd80cb70c960c750c540c340c140bf30bdf0bcc0bb90ba60b860b730b610b400b280b100af80aaf0a660a1d09d4098b094208f908bd0874082b07e207990750070706be0675062c05e3059a055e052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1da8e820f203976839f83c80e5d5c1e4072e202eb8803ae202db88036ed60fe03f76b07e01f38a1bb7581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315feaa02181080060025f810007f03d01d809e03eb882dc0f207403881b80b003e01b80c005e02a8801c40c2029010004401c00880030417c0bc05b82800811e02780f804001f00d005a020c104f01f80f806000f4041820a803e01e00c00288f017807c02000f806802d0106082a013c07e03e00a003d6004001840bc05c0280082020c105401f80f80600144041820ae03e01e00c002e80830415c07e03e018005d2e03700f806002f015009afc07f03d01d80e206e03080fa000fe07a03b01840bc05802800f8041820b104f01c005802800f5e00f207603a01c40b0038fc06082c415a07c01700a2fc08003f81e80ec05e01f6f02f814009f04d025bf41ea0d5fd07a8397f41f20f5e7072ee836c137ba0db065ef835c12fee0df06bfb83641afba0d906adc82dc133820b905bfa02f01700b20520253d412bea0a5e50568296b414a085e50548296b41520a5d504e825754132095,0xcf50cc30c910c6c0c560c400c2a0c140bef0bca0bb20b9a0b820b6a0b520b3a0b220b0a0af20ada0ac20aaa0a6b0a14097c091808c1086a081307bc0765070106aa065305fc05a5054e04ea046d041703c0036a031302ca02a802860264024f022d020b01e901c701a501830161013f00f600e100cc00aa00880066004400220000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x7602f015a0aa05202336018209d04c8223b01820ad0548232000fd07d03b01b955003e0110078012fc08003f81d80c205b01f00eef008003c81d00e206701bcb807c03701800bc054011003f101fa0f106082be3c03e01b808003e01a008801f0417c0b8058027c13a040d805c028013209604a74037681c40de064017d54017807c01e004e202cfd41b80a004e82325c03e01b80c005e02a014803ba01bb40d4066032702358cb80dc03e01b80c005e02a014d8010006102c013c09202000fda604e0072d30260031da0e505c02c01520a6ee05f02bc1540a604766027012008d0450212aa002800c004dc05e028013a09a0466782f81600af055029aaa0214014006ed610106081f00f1c406082fff41aa0bc05c02c8148099eac70303881bc0c802feac71707281c40de02feac71707281fc0e206feac71707503980e206f017e082741340990466a83341780a004e8233761abe000fe07a03b01b807c03801b80c804c0168003f81e80ec05e01f008003e01a00b5c02c01520a4047821ff81f00f7073035a1207203501980c8022e405a02b015004401200500180098d8bf20ae0175fa2e882b00597e8ba20a801465e31a8300081c08dda0e00306da35883580adb60d860d602b6b0343833809d6a0afe09c00e5a82bf8260031cb0e2e0e603371637683900c9ac0d0e0cc0267563a083c00e1550114086005001b441974190048ed20fc07c01f00f1dac1f0078,0x107f10360ffa0fbe0f810f420ede0e870e230de60d820d2c0ce30c970c580c420c060ba20b630b4b0ae70a830a5e0a3909f009a7095e092c08e3089a08680829080607b00764071806cc0673063705ee05d6054c04cf0486044a04000391035f032d02fb02c9029702650233020101cf019d016b0139010700d50096006400250000) else (0x4001e40ec07403081780b005001c00823c05e01f00dc04001f00d00663c07f02780f804001f00d0046f008003c81d80e206501c5e010007903a017c0ae038ff07603ac19e0ca05d82ab841820be05c02bc15a0408003841820be05d82640817e03f81e80ec07102f00fa9006802c01400920440045e010007903b01d00b0038bf02000fe07a03b01b807d0802400a00300090030012c008003081780b005001058010006102f01700b0020b002000c205c02c01400412803400e005202601200225006801c00c00520260124a00d003801800a40480089400e006002901300900117804001e40e806802c00e2f008003c81d80e806801c4400a00300088038018008bf02000fe07a037017807d1e02f00f803e01a00b003a3c05e01f008003e01a0075c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c03e01800bc0540260074b80dc03e01800bc05400e88014006002000880380111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111002800c00400110060023b81820bb05782b411d0007c83d81e80c905c70830417c0ad0548103601820b704f82641110007e83d01d80dc05dee02f013a09a04a02333815c090047822810d0107f03f01f00f00707802c415c0ac0540243a01700a90530290111e00c005882b01500908003e41ec0f406c02e3e41ec0f40740360171fe0fa07b03b81bc0befd07d03d01d80dc05e4001fe0fa07b03b817d0007e83e81e80ec05e7c03801b20d606a0322f81600af055029811ddc0be05802bc1540a6d805c026412c0940444001fe0fa07b037817dbc0be050027c12c08ebe050027c1340960476402a01200890430213e01e00e90730390191f80f007683a81c80cc,0x148b140e13aa134612ef1298124211ec1195113e10e7109010390fe20f8b0f340edd0e860e2f0dd80d810d2a0cd30c7c0c250bce0b770b200ac90a720a1b09c4096d091608bf0868081107ba0771072706de0695064b060205b9056f052604dd0494044a040103b8036f032502db02920249020001b7016d012400db009200490000)) else (if page < 14 then (0x10007903b01840bc05502800e0041c4080030413a0999401c40ca03801800a4011c408f01fc0b602000f8067880c105c0204063bb00b405602a74007001a80cc0640305d305600b2e982a00517ec15c02ec6e0c002065f064012344833809da2419804cbf00ac0165f805400a357033809db6c1b405acb80c002063405700bb430320091ac41ac0d402b0152e882b015002c0145fa05602a0058028db20e006d01800b5a1c19c0cc02701338803001780a404001f00c802e000fd07a036c17609dff07e83e41b80bb8f01840ae03e01b808003e01ae046c306a81680adfc0fd07d03e01e80e006e0300179fc0f807b83981b355023c03e01b807c03401900880123c03e01b807c034019008803a5007103380dc0600290124b809e03e01800bc0540269401c40ca03801800a404df00e003c01a80cc0640304a408802400a0030010005bc81d00b805802a81100297f03d01b80d806b02500aafe07a02f01700b604a00d4640e805c02c015408801488812805401a007003001711022009002800c0040016000f907a03601920a9e203fc1e20c105c02b7880fd07883041700b0d8064830415209d04cf382e01600a90520222000fd07d03e419a0bbe706482dc1520a40445b82c01520a404c821fb817c0af05502a411dfe0fd07703781820bbde06082dc13e0990474001820bb04f8264081820a10300078038018fd07c83a01b00c1fd06a828013a09ac104e826412c088ea05702b015608ae405602a014a084,0x11091099105c10050fae0f710f3f0ef30ece0ea90e840e5f0e3a0e150df00dcb0da60d810d5c0d370d120ced0cae0c6f0c300bf10bb20b4e0b040ac80a640a2509b50979090608a2084b07f4079d074706f00699064205eb0594053d04e6049c0452040803bf0376032c02e3029a0251020801bf0175012c00f000b40078003c0000) else (if page < 15 then (0xe203e4123c404001fc0e206701780a4049c404001fc0dc05e01800bc05401f00774037681fc0de064017f5638187102fc08003f81c40c805efd07a03ac1b80cd05deb107801c3880ff07e83e41c009c9701c40d603e01d80c005e026d6206a03301935881fc0be05400ff1010007f03d01c40ce03e014805bab9ac758808f58871023c06102a008003e01a00b5001c00c004001900b005002200e0047f03c015c0ac03f00c4023f20e705b82c01520a4f806002f015009804001f00d005801d9783880c004e0100039c407c83c41820ad9701c40dc03e01b80bc054029c680ae05400dc04f8d8ba20ae05400dc04f5f8120010c680c105880b80598d43880b00398180081c407c830413a099043eb10700182aa00a402200a004e6832415a099042f0235781fc0c205f02a75638181fc0e206f0327101f20d705f0298133b60cd05d827412808ce203e41920a904e8266000f907283601920b8d806482e0132096042ef02ec16e09f04d026411d55022005002680c0040019008803ac008003081540a004d0100066e008003f81c40d604d0180046aa013402200d00373e376dd82b414009d04a022eaa04400a004d01780a4040011ed46af03501980c90006102f01600a0038010006402c014d506682ec14009f04eeaf07901c80d40660320088014006002554017804401e004cd05d828013e09d04a7c835419a0c904ef6a357808e20050018008002200e002f02357804f811abc0e7da8e07da8d5e07203501980c9ac40b405602a6b103f81840be054e046af03c81840b40598f01840b603e01d808003e00e8f01fc0c203e010007c03400e,0x12a41281121d119f115310e01097107210280fc40f920f530ee20eca0eb20e3f0dc30d6d0d240ca90c5d0c200bbc0b7d0b310b0c0acd0a810a370a1209d30997094b08ff08b5086c082207d8078f073906c6066205fe05bf05a7055e04f804b9043c03f30373033402eb02af028a0233020e01e901d101850153011400c800640000) else (0x7a02f01640a904c8216e807101e409d00f0043601920b7050026410f760b0056829013a08bbf45a707802a00e0028e046af030817c0a801fff07e830416e0b00207102000f106082e015b820be0568264122040e7e0fe07e01f80f9fa0e50668324153c406082bc132091e7e0fe07801f80e1c406082b4132091ba409c0480070021c4079027c13a091ba409e048007802174813009000c0042d3832013c04800f5d204f026003c018aaa0e004c0180031f20e505802a414d5fc1f809c03e0072e9027813801e00e5d204e0260038018b4e0a804f00a003df20d5050026412d69c1f80c803e0122aa83f015c07c01755507f02b80fc02ee7e0fc07801f00e15541fc0a803f00a3880ff07e8304123c407e8384182099e203c41c20c104ff101f20e10608267a01820ad054829a000fd072833413bc407083041610006082ec12203b97047816e06e01b80c005e02000f806801dd80d003e01b80c8060029013009002de40dc06701f00dc06403001780a802dc00c0052026012008002200e0060022000f207403401840bc05802800e004100071032814009a03801800a404dc00cd05f02e015c09c030010003f7e05b82000fe07a01b807c02e00f8801c40c2030010004401c008b002000fe06102c012403e011bf02000fe07603701ac07c03b9700f8076030017809802200b8801c40c203000f804401c00c8003f81e80ae037010007c035c407002000e206001800bc03f2e03881ac07c03b01800bc01dfc0ec071030816009e03e0104a00700300148098022005bc02000fe07903a01a006fb80c104e8264119f20f4073832416e099e203f41e40e605802b4119e80bc05c02c815a099042c6007002000c8058022005,0x1393134a12fe12b5126c122011d4118b114110f810b9107d104010010fc40f850f480f090eca0e8b0e4c0e0d0dd10d920d530d140cd50c990c5a0c1b0bdc0b9d0b5e0b210ae40aa70a6a0a2e09f109c1098408f9087d0801078607090699062905b8055404f0048c042803c4036102fd0299023701e00189014d010400ad00570000)))) else (if page < 19 then (if page < 17 then (0x35819742e00cc06402000f207103700c3601820a004c82581292e03f81ac07603701800bc0537004001c40dc06502800c2000f207603881b80ca05001c00c2000fd07c83d81b00b8ff07e83041700a004f8103fc1fa0c105b82800817807c038010007c03201600a00380110007e83d019a0ad04ec780c204f01f008003e01a00758010006102f01700a00198f00f804001f009803b341760a004f827410bc40800304141d58e0617007202000f20710370134060011ff07e83d01b80c105df402e01600ad0548222000c105f02b4152040d6207902d0164033e80bc05b82c815a0a904a7101fe0e10608282fd029410a02c0146b103f81bc0c802fd003e01b80c005e02a014809001d6e0a004f8264110085ec06082b41540a9b802000e206502801140617e8ba20ec06082a8058028b002000c20550280114041c08d5e16004001840b0050022808003fbb00c205f02a007fb51abc0fe07103781935783f80e206f03200bf8a83f81f807c03881bc05fd58e060e607201980c9c08d5e5540e2018406002f014807c033c08d5e16004001840bc05002680800330007903b01d00d003e01b80c804c016a003701800bc03e01900a0044011c08d5e118030816806e01f00c8053c819e0be05d82c015e0ad052823bb51abc2e008003f81c409a029008d5409700f806e02f01500a4022004e046af08c01840b4037014806402355025003801800a404c024008802a000f207603a01a00600290130092aa04a006002901300640140069701b809e03e01b80bc0520119701c40ce03e01b80c005e02abb03f81e40e203b01b80bc0532803881240700290120046e0080038819c0a002f014f101f20f2066830413a099e203c819e0c1056827c13b2803400dc06002f01480925004901b80c005e0290127f83c41820bc05b82c00817804001fc0f207402c00de3c07f02b80dc04001f00d5e00f207403881840920388f018409e03e00f80580231802c00dc04001f00c8052000e206e02480a404c011,0x16d61656160d15a9155214e21498144213f9137d133312cf1278122e11e511b5112810df1096104c100d0fb70f7a0f3b0efc0e8d0e440e080db10d580d010c810c420bf60baa0b510b050a850a050988091908a6083607c3075006dd066a05fa0594053004cc0469041203bb0364030d02b6025f020901b2015b010400ad00560000) else (if page < 18 then (0xdb05e028013a0940466f02f814009f04d021ff41f20bb05c02c8148094f006402b00c20510160046fc07f03d01e40c205e01f00defc08003f81e80f204f01f00de5003701780a40480110047e83b81d80eb06502ec155c407f03f01f00e00608283f41b60c105d8274133c406082b81580a80500243880c10580283880c105482641235541f80c003e0102000e206e03401400700300148098049c407c83001380810308100039c0c1e0070e204001fe0fd06f035ff41e20ee07403401610007f03d01e40e805e02c00f806fea0e80548298132085fd07a03601aa0cd06482535885801f008003081780b40500106082e015a0a90530223880f106082835887101fe0fd070f0303901a80cc064fd070830417c0b80500103c81a80cf05f028013e09904273f080838418207e03e460092037010007c032014f207303341820ad0548277dc1ae0c10500264129c405f82bf8817903400c005202000c8023880de04f826812c08ee202fc13fac41f006102d01640a9c407f82ff5813c09804b8226e902dc13809700f0070031fa0f2076839815b5541fc09c03f0072e802400217481820a100f00700315541f80ac03e00b2aa832018004802055507002a00c0028aaa0c00540100051740130018aaa0ae04c00b8031da8b4e05a02b0152aa83f813007e00c5d004f007ae8027003955418009e020007bfc1e40ef07202bee8169c045748b52022ff07903bc1c80cfbb04f826c10c084f207502f816e0b205802a414c0960447903a81cc0e4d600ce05701fc0e206f,0x11a4115b111210bc106610020f9e0f470ef10e9a0e510dfa0dca0d8d0d4e0cd10c6d0c480bfe0bb50b450afc0aa60a3309ea09ba097b093c08e60883083707e0078a0741071e06ba0670064d060105de05a20549050d04ce04a9045d041e03df03a00361033c02fd02be027f025a023501f601ba01950170013400f8007b004c0000) else (0xba009e04c0240043e20c105d82e014009f0206e03341780a004f8274117b00c90548280132094d806a82dc14009904b5d107e83b01ca0cd06482ec16002e01600a3b585f02f00ff06682ec10007a03b01c40ca03b01c7101fe0fd07903c7f41f40e506e03341797e8ba21c407e83c81c80cd05800b0051fa0e006c035419a0c9060028413dc407b03b019a0c105682a413fc407f03c019c0b005782b413e08ee203c81d80e405802b4153ac438807c03c01c3880f207882bc15bfe0fa07b03c81c80d406782fb880f204f8274133c4079038413e099de06782f81760a004f8264109c407c83c81c20c0008f802b812007000f803c0095541f80e003e0183880fd07c83c81e37403880f200f0070021bb43880fe07c83c80fc07c0307101dc0b00578238109e40e406782f815e0aa0530212aa83f013c07c00f7101fa0f90790386aa83f815807e0165d00608284038018ba00c105080780395541500980140062aa838015c06001755506002b808002eaaa0e00560180059f20f206d03641335e09f0478213880f206682bc14009f04efb83801a80be050027c12c08ef206a033c17c0a004f82741099e09f0478212000ff07e83d419e0be05bc001fe0e406a033c17c0b7afc5550097f83c81be0d404ff9037c1a80cf04ff903681ac0d48a04302136014009904b0223c81a80cf05f02ec14009f0425fa2e883c81de0e406683041700b005700b0051820be05c02bc15a0a00204001820be05e02bc152040e806ed03881a80d2029e203f81820b003f018405201ed5e1c407f030416007e03c7101820b0048d6027813803d01d807a5c07101f00bc0540260077101fc0fc07002600c002000c6af07001a80cc0640304b80dc03e01780a804c011,0x13d81399134312ed12a4125b11ce112710ea10a110210fb10f4d0edc0e850e460e090da60d690d2c0cc90c7f0c290bea0bad0b610afb0ab10a4e0a0f09d209930954091508d608970858081907dd07ae075706f406910662060b05b4058f0553051704e804c6048a0427038d033702e00294023001d701a7015e010700a300570000))) else (if page < 20 then (0x1550388111038814006002900f8064023d58e0612e038819007603701800bc01dac42c008003c81c40c205e0280134041550230030014809804001900b0050015c40bf04b810007f038817805e00eaa81c40b0814006002f010007c0231901f00c004001f00b00440160088003c81d00e206e02c0140052011f2067027812407c03701800bc01dc408f82000fe06e02f00c005e0268003c81d80e8058010006402c014bc04a010007903b01c40600290135800f2071030816c0b00500107101e40dc06d030415209d04cc001fe0fd07703901bc0d405f79039019e0c105f02bc15a084d625540e205fc0fe06100f80670813c07c03000f8058022008e204f01f00bc0540200088022fe08003c81d80e2030014809af008003c81d80e806100cf101dc0cf06082bc15a019bc02000fe079030815406fc406082e016009e04e02637819e0bb05b828013e084e2035418209d04d0264109fa0f907603a01a80c9060f1023c02f010007c03200be201d805e02900f8064023c407e83b01b80ad04d82330014809804001900b0016000f207603280c0052026ef07382e01600ab05482935783800f205a02c8067b01760b005782b4149c407c83c81e20c0008f8030015c0a804800c7341760b00568290117c407b02e015209f043f101f80b805782b4153c409701c40d602f014f101fe0fd07c83cb880ff07c83c8183cfc1fc0f803f01e3f41f20eb06e0307a01820ad0548223880f605782a412dcfc1f00f003c01c30015809c01e80ef880f20708274133c407e836c15409faaa0f004e01c00395541e00c00380103880f2070827c13bc4078833c1820af0427101fa0f106082a71a02b8150031008e682f01600ad05502a7880f105682a6ec1600af05682901197004001c40d806803080c00234007c03701780a80520200088038011c407d02f015e09d045dd004f02400c2021,0x156514e5146513e5136512f41281121011a0113110c010500fdf0f7b0f170eb30e500dea0d880d260cc20c6b0c140bbd0b660b100ab90a630a0c09b5095e090a08b4085e081207c9077f073606ed06a30659060f05d205950556051a04de04a10462042603e903ac036d032e02f102a7026a022b01e201b2016901050089003f0000) else (if page < 21 then (0xe203341920a004e82675819a0bb056828013b0007f83f41ca0dc05dff83f41e80ec06e02f01777403880610108067b51abc0f207103200f807603801b80c005e029012005a5c06e02780f806002f0150047fc1bc0bb04f826812c08eff07c830417c0bc0580103fc1fa0f40760304177c4073037819e0cd06082f81600ad0520263c015c0a804e024006201cfc07802b815009003e00c7941780b805902c01520a40468217c015c0a804c0240062018c0057027012007102000c4039c407803941800ae0568274132031e506482e01600ad0548267941920b805802b415208ae203fc1ca0c005e02b00f2071030812408003e016008003f0007c83d81d00d8fc078033813c07c01f00bc05402000f0044011ee0e705c02c01520a4f00700338198090028813bfc1f40ee06f03701a80ca05f02dc13500071036013c07c030017809802200eba009e04c00dc02f4007c03001780a804c0200088038019da8d5e11f05401fc0ee07103780dc050011e2030415c0a8050027805c01e008f1010007f03c81c40c20300148064023c408083f419a0c10568277ab1c0c2e008003f81e40e206c02800c3880fc07003301820ae05002780f001ee821c406082780fc07800f7101980c1050027c13bc4070030414209e04e0263880c10548246fc08003f81d80e206b01f00eef008003f81e40aa03700ceb10bc03e010007403881a80c8037ed46af07801c3f01e00ef0768390199d58e061c40b883900fe07903a01c40dd1801c00dc04001f00c8050011c407e03041600ae03e018405d0006102f01540a0038010006402dd20e705f02dc1300950480227f419a0bc04e826813208ccbc57f050810004401c00c7403041760ad054829013a084b801e40e206e0308124061c80cf05f02dc1600af0426b10e201f80f8070ed61c407881f00f14007c030010007c0340160088038011780b003e01c008003e01a00c8058029f20f607a03a01b00a9ed4741357f9dc00f207103701b00a004f02680c2d4155412001200874037698d02e00bb04001c40dc05002680c005dd58e0612e038819007c03b01b80c005e00e,0x182417da1791174716f116b215fe159a154414ee14a5141a13c4136e12fe12a8124511d4117e11281069102c0f950f4c0ef60e790dfc0dbd0d410cb40c430bc50b6e0aee0a700a1709cd0976094608e2088b081807e6079d071d06b9065505e50582052c04d30470041903c30384034502c9024d020401df01d701660127008d0000) else (0x70235785e023c0b704001e40e8068030816407c03b01c00dc04001fe203f01f20c005682640e203d014d540e202000e206e034014007a029010007c023f20e505e02e01640ad04a7102000ff07c83b8133c406002b413208101e80a7880fd06002b413a09904081c407a02eed61c407e83001780af0568274132084d621c407002040f8070e2030015a09c04c80f4053ac4c6c5d10e205e015a08003f81e40c203d014804758955038808003c81a00c203d01800a403e011d621c404001e40ee06803080f4060029010007f880c004c80f4021c407f83f41ea0d406782b7880fd07a03001780ad04e826c13208c0427101fa0e405e02bc15a09d04d0264119c407e83b015a0a104e826c119c407e83001780af056829413a0990468213880ff07e830415e09a02076b0e203fc102071030f101600af054ff03e012007803881bc0c8010e204001820be05e02e0161ac43880fe07e03e01e1c407d03d017c0bc05c029011e089e406783041760af05682125c06e02780dc06002f01500478809d04c82478810007f83f41f40ee06682772e02e015c0ad044010006e027d606872fc155038811006683240e206101e80bc04001f008ed0364192099,0xdd30cf80c870bed0b970b4d0af60a7809f809ac095508ae0814077a073d06e6065b05dd057904ee0497044b041b03b80361031502a4024e01ea01ba015600f0002f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1377 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9056 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x40000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000400000000000000000000000008000000000000102100102020000004980000180000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9057 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9057 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9057 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9057 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9057 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9057 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9057 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9057 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9057 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9057 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9057 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9057 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9057 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9057 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9057 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9057 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9057 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9057 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9057 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9057 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9057 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 33, refAt (1344+i.val)<9057 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1377) : refAt i<9057 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9057, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1377) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9057, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1377
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf582bc803d600f200f5826f803d609ba00f582c0803d6079200f58163803d607d200f5824f803d60e1a00f58505803d6012e00f58022803d60bb600f582b5803d60ace00f582ce803d60aba00f582ac803d6111a00f582ab803d6124a00f5828c803d60b7a00f58107803d602f600f5824b803d6010600f580ff803d6003200f5800a803d60e5600f583a2803d60c6e00f58029803d601ea05cf84128173e140605cf81058173e044a05ce8041c0114010700970041c019c010705790041c15dc010700770041c01ec010704df0041c1374010705750041c15cc010706a70041c1cac010707970041c020c0f53003d03d4c014c0f53064703d4c01a40cb9008382b98020e0aee008382bc8020e00f60083803b8020e00ce0083804b8020e008a008383538020e00f20083826f8020e09ba008382ba8020e12220083804181ea600d207a98027828420d4f002f0353c000c142105e980a0817a6038205e9850f817a6039609c48041c0114010700670041c1cac010707970041c1ea4010707450041c020c0d4d05bd82ae816f60ad605bd8022816f6012e05bd8033816f6041a05bd82b2816f60af205bd82bb816f600ee05bd803c816f609be05bd82b9816f60db205bd83a9816f6003a05bd8524816f6130a05bd8427816f60bbe05bd8001816f6002205bd802c816f60e5605bd82c2816f61506058a828cc22cc0a3308bd028cc26a40a3306d9028cc02c40a3300e7028cc00740ef503bd850480ef6155e03bd84ae80ef60aee03bd827280ef60af203bd82b980ef6158a03bd844a80ef60ab203bd82ae80ef60b3a03bd82b380ef60ad603bd82ed80ef60e1a03bd81de814660b7a0519845981466117a051982b881466103603b881dec2824077b057701dec1394077b0aaf01dec2574077b0ac501dec2254077b055901dec1574077b059d01dec159c077b056b01dec176c077b070d01dec036c077b0abf01dec2a9c077b006701dec2adc077b020d01dec1bac077b057501dec1454077b04e301dec137c077b04dd01dec084c077b057301dec08a4077b019d01dec1954077b082301dec043c077b075101dec2064077b0ab301dec2b1c077b03bd028cc14640e6905bd8504816f60aee05bd8272816f6155e05bd84ae816f6158a05bd844a816f60ab205bd82ae816f60b3a05bd82b3816f60ad605bd82ed816f60e1a05bd8268816f6154e05bd84ce816f6078605bd804b816f6078e05bd82bd816f6112205bd806d816f6157e05bd8033816f6156e05bd8106816f60dd605bd82bc816f600ee05bd803c816f609c605bd826f816f609ba05bd82ba816f60ae605bd82f4816f6034605bd80bd816f602fa05bd81dc816f60ea205bd8408816f6109e05bd8010816f6003605bd840d816f611c605bd8087816f6002e05bd81e0816f60ae205bd82de82a7e0b760a9f832b82a7e100e0a9f82c382a7e0f4a0a9f84af82a7e042a0a9f81de82a7e0ff60a9f84b581b920bd30a0902f4c15dc0bd304e502f4c2abc0bd3095d02f4c2b140bd3089502f4c15640bd3055d02f4c16740bd3056702f4c15ac0bd305db02f4c1c340bd3099d02f4c0f0c0bd300db02f4c2afc0bd30aa702f4c019c0bd30ab702f4c13fc0bd3057502f4c14540bd304e302f4c137c0bd304dd02f4c084c0bd305e302f4c15e40bd3057302f4c2b240bd3019f02f4c082c0bd3082302f4c19740bd3010102f4c03ec0bd3010f02f4c15c40bd3098702f4c195c0bd301db02f4c088c0bd3021502f4c069c0bd305e900abc055c153d0ac9850482b260aee0ac9827282b26155e0ac984ae82b26158a0ac9844a82b260ab20ac982ae82b260b3a0ac982b382b260ad60ac982ed82b260e1a0ac9844882b2601b60ac9855f82b26154e0ac9803382b260af20ac9803b82b2600f20ac9826f82b2604260ac982f182b260aea0ac982b982b2602920ac980a582b26158e0ac981dc82b26109e0ac9800d82b2610360ac9800b82b260ae20ac982c382b2603b60ac980a88069a158f0a090563c15d4158f05150563c178c158f05790563c2acc158f05090563c1e0c158f013f0563c16fc158f05270563c2a84158f0153048f42b1614120ac5855f82b16154e0ac5803382b16156e0ac5855782b16133a0ac582bb82b1609ca0ac5836d82b160aca0ac582b482b160b620ac582ba82b160a2a0ac5810982b160bc60ac582bc82b1615860ac582cd82b160f260ac5823682b160e1a0ac5845e82b1602f60ac5855982b160a120ac583c182b16027e0ac582df82b160a4e0ac5855082b160bfe0ac580a982b16115a0ac5848f82b1602e60ac580a582b1603ae019e8561c036c158700670561c15dc158704e50561c1b6c158705650561c15a4158704df0561c1374158700970561c011415870ac50561c196c15870007056142b160af20ac582bb82b1600ee0ac5803d82b1609c60ac5826e82b160aea0ac582b982b1600ae0ac5807d82b16021e0ac5856082b160c960ac583c582b160caa0ac5838682b16044a0ac5811482b1600da0ac582b882b160a8a0ac5845982b1603b60ac5810d8186a158700450561c025c158700db0561c019c158705790561c15dc158700770561c01ec158704e50561c138c158704df0561c1374158705750561c15cc1587065d0561c20441587020b0561c01a41587006b0561c19541587010d0561c0454158706470561c192c158701ff0561c17dc158702250561c24e4158708bd0561c05ec0b9d0abf850482afe154e0abf803382afe156e0abf855782afe133a0abf84ae82afe0aee0abf827282afe0db60abf82b282afe0ad20abf82bc82afe00ee0abf803d82afe09d60abf827182afe09be0abf826e82afe0aea0abf82b982afe11ca0abf82b782afe09420abf81e582afe0e1a0abf802282afe157e0ac3825482b0e01b60ac3856082b0e0cb60ac3832e82b0e000e0ac3803482b0e00d60ac382fb82b0e0c8e0ac3808681952158305790560c15dc158300770560c138c158304dd0560c15d4158305730560c015c1583010f0560c2b040cad) (ReplayFast.packedGroup 3 0x3e9802280fa60d4e03e982d880fa6010603e9839580fa6141603e983cb80fa60ae203e9801e81c0202370045008dc15dc023704e5008dc1b6c02370565008dc15a402370579008dc01f402370077008dc01ec023704e1008dc137c02370575008dc15cc0237001d008dc006402370015008dc24e402370475008dc1cac02370745008dc030c02370637008dc046c0f4102c782ba80b1e0a2a02c782f180b1e0f0602c7854e80b1e15460aa08061c0054018700190061c0114018705f70061c1cac018707450061c18dc0187003d0061c030c058f06a50163c1514058f08450163c02c4058f07f50163c15c40e1900f58033803d60aee00f58272803d60db600f582b2803d60ad200f582d8803d60e52))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e50008c1b6c002305650008c15a4002305750008c1454002305790008c01dc002300790008c01ec002304df0008c15cc002300450008c046c002303e90008c24e4002300490008c26140023084f0008c1d6c002301fb0008c0044092f0203024bc228c092f01bb030640fa60ae603e982bb80fa60af203e9803d80fa600ee03e9803380fa60126) (ReplayFast.packedGroup 0 0x230aa70008c024c002300670008c15dc0023))))
def a0 : List (Nat × Nat) := [(8,0x3880fe07c830015c09904a02000e206102680f405201f), (65,0x3a01bb4aa81c4038818409a03d014807c02200e), (97,0x6af2aa03f8100061028013407c030014809003e01a00b005002200f), (122,0x1c407c03801980c0056827810007803880f4052011), (141,0x3880fe06002b8100061028013407a030014807c02200f), (171,0x7101fa0ec056828413a09b), (355,0x7101fa0f407203001780af056829413a099), (478,0xe2030015a09903c81c407a029), (500,0x35795503880fe038818409a03d014807c02200e), (734,0x3581974c685540e202b80e206101e80a403e011), (756,0x7101fa0cd05e02b413a099), (851,0x14007c03701800a404001f00d004401c007), (1375,0xe203f01800ad04c81c407a029), (1376,0x1c08d5e1c409482000f206803080f404001f), (1377,0xe203f41800ad04001e40e206101e80a403e011), (1379,0xed61c407e83581800bc05782b413a099)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c782b280b1e0ad202c782d880b1e0e5202c782ba80b1e0a2a02c782bc80b1e00ee02c7803c80b1e00f602c7827180b1e09ba02c782b980b1e003a02c7838080b1e0c8e02c7843580b1e040602c7803480b1e00da02c7848380b1e00b202c7808880b1e0f3e02c780fd80b1e0c1a02c7810a80b1e0a6202c784d480b1e154a049a8009c2824002700030009c2a9c002705770009c1394002706db0009c1594002705690009c16c4002707290009c15d4002705150009c15e4002700770009c01e40027007b0009c13a4002702130009c178c002705730009c0044002700130163c0dd4058f07730163c237c058f09970163c11bc058f04070163c2574058f099d0163c13fc058f05e90163c166c058f05050163c0f14058f08570163c162c058f00450163c16fc058f001d0163c149c058f00910163c04d4058f02110163c046c058f07010163c21ac058f07e70163c2a940b2901358504804d60a0a013582ba804d60a2a013582bc804d612ca0135834a804d60ff201358456804d6123a0135809a81a6a0237005d008dc00f40237063f008dc17c40e5500f58058823da00270a090009c000c00270aa70009c15e4002705770009c01f4002700770009c01ec002704e90009c1394002705730009c262c002709b90009c25c40027033d0009c0fdc002704090009c10340027095d0009c2674002703a10009c10140027001d0009c02c4002700450009c1c040027011f047b400460aee00118272800460db6001182b2800460ad2001182d8800460e5200118275800460816001184c581f0a00070a090001c2a9c000705770001c1394000706db0001c1594000705690001c16c4000707290001c15e4000700770001c01e40007007b0001c13ac000704e30001c1374000705750001c15cc00070aaf0001c25740007099d0001c2adc000700110001c03d4000700030009c15bc002707c30009c1284002703cb0009c12a40027070d0009c2584002700450009c11cc002700610009c01240027001d0009c177c0027075b0009c0174002701110009c01b4002707030009c1c140cd5000385048000e0022000385578000e0aee000382728000e0db6000382b28000e0ad2000382ba8000e0a2a000381098000e0bc6000382bc8000e00060013845e8004e12c2001380bd8004e145a001385598004e158e001382848004e027e001380a58004e0bfe001384568004e02e6001380eb8067a00070a090001c084c00070aaf0001c17a4000700f50001c004400070ab70001c13fc0007099d0001c257400070aa70001c15dc000704e50001c1b6c000705650001c15e4000700770001c01e40007007b0001c13ac000705730001c004c00070003008dc124c02370469008dc162c02370045008dc01840237001d008dc2854023705df008dc01740e01001385048004e041a001382bb8004e09ca001383758004e09c60013826f8004e0ae60013844a8004e0786001381e28004e0792001381dc8004e0ab2001383a88004e12e2001380308004e0aba001381e68004e0b3a001380808004e0ace001384118004e1382001382b58004e01a2001383b68004e155a00138088821ea00070a090001c083400070aa70001c0804000705790001c15dc0007007d0001c01dc0007007b0001c1394000704dd0001c15cc000700030009c0184002709b70009c263c002704710009c11b4002709710009c1674002700450009c0244002704750009c159c002707950009c0404002700b10009c15ac002708f70009c1bfc002701250009c1c24002700a702a04000e1412000385538000e0af2000382bb8000e00ee0003803c8000e09ca000382b98000e0006001384b88004e132e0013824e8004e08de001380228004e01220013800e8004e0e4a0013802c8177a00070aa70001c15e4000705770001c01f4000700770001c01ec000704e50001c15cc000700030009c11c4002704750009c11b4002700b10009c0114002700910009c23dc0027011b0009c047c0e01000385538000e0aea0003828a8000e0af2000382bb8000e00ee0003803c8000e09ca000382718000e09be0003826e8000e0ae60003826d8000e00920003800e8000e0bbe0003802e8000e00be0003803a8000e0222000383c68000e0cb2000380fd8000e00060013800980b1e093e02c7825180b1e101602c7808080b1e042a02c7803780b1e0406060c8009c0074002705790009c15dc002700770009c01e40027007b0009c1394002704e30009c1374002705750009c15cc002700450009c0244002706c50009c29240027075b0009c1c04002708670009c1c0c002700130163c01b4058f04ab0163c129c058f03eb0163c1694058f009b0335403d6141200f58008803d6156e00f58557803d609fe00f584ce803d612ba00f58106803d6154e00f58100803d60aee00f58272803d60db600f582b2803d60ad200f582d8803d60e5200f582ba803d60a2a00f582bc803d600ee00f5803c803d609d600f58109803d60bc600f582b9803d6137200f5855d803d60f8600f584cb803d6078a00f5824e803d60bd200f584d6803d60a4a00f5847d803d6008a00f5824a803d6058e00f58048803d6136e00f58237803d6023600f58392803d600b205de8008c282400230ab70008c2abc002304ff0008c26740023095d0008c2a9c002305750008c1454002305770008c15e4002300790008c1394002302130008c178c002300670008c2afc002303bd0008c17a4002300f50008c26b4002305250008c23ec00230abb0008c0b1c00230011024bc124c092f03bf024bc11a4092f0499024bc0074092f00b1024bc039c0ef5001185538004600ce001182bc800460aee0011803b8004600f2001182728004609be0011826e800460ae600118049800460022049781dc8125e112a049781e68125e0092049782ac8125e0efa049780738125e0f4a049782ae8125e0eaa049782ce8125e01fa049782b38125e0e5a049783b6815aa00230aa70008c019c002305770008c139400230011024bc1e4c08d9) (ReplayFast.packedGroup 3 0x21301bac17a406eb057901bac15dc06eb007d01bac01dc06eb04e501bac15cc06eb0ab501bac11c406eb06d901bac11a406eb00f501bac167406eb047501bac159c06eb0aa501bac15ac06eb06e701bac02bc13f502c7855380b1e008a02c7800980b1e012e02c7810980b1e0bd202c7827f80b1e0af202c782bb80b1e00fa02c7803b80b1e09ca02c782b980b1e058e0375855a80dd608e20375836c80dd608d2037582ce80dd60ace037582b580dd606ea03bd800f80ef608d603bd855280ef608ea03bd805880ef601ea03bd8092827ea06eb057901bac15dc06eb007701bac01ec06eb04e501bac1c0406eb086b01bac11d406eb0aa5023540b1e154e02c7802280b1e0aee02c7827280b1e0db6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x790163c15cc058f00450163c0b1c06eb003d01bac017406eb00c701bac043406eb011f01bac0dd4078b001d01e2c241c078b079f01e2c190c078b020b01e2c01ac078b01fb01e2c039c078b00e901e2c188c078b022101e2c0ef4078b09a901e2c2a94093503bd827180ef609ba03bd80988195206eb0aa701bac011406eb001301bac025c06eb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5150163c13fc058f08fb0163c084c058f08570163c16fc058f00130163c2a9c058f05770163c1394058f06db0163c1594058f05690163c16c4058f07290163c01dc058f) (ReplayFast.packedGroup 0 0x58f05050163c15e4058f05e30163c15d4058f))))))
def a1 : List (Nat × Nat) := [(1,0x3880c0056826407a029), (8,0x7101f80c005681c007a028), (9,0x7101800ae05682640e003d), (122,0xbf01fc0f407903080f806e01f), (141,0x2aa047c0a004d01f00dc06002f015008002200e), (154,0xe203f41c80b005682a413a099), (355,0xe203f41800ae05682a413a09903080f406001f), (478,0x5e00f207603881a00c203d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59d00aac159c02ab056b00aac176c02ab070d00aac2acc02ab0ac700aac142402ab013f00aac052c02ab05ff00aac22b402ab017300aac075c033d00e380098038e000600e382bb8038e09d200e382758038e09ca00e381098038e0af200e3854b8038e0dc200e3819e8038e081600e382ae8038e0b3a00e382b38038e0ad600e382ed8038e0e1a00e385598038e0a1200e3809f8262200270aa70009c0804002705770009c13a4002704eb0009c1394002700130071c089c01c700e300aac084402ab006500aac26dc02ab0a6100aac11cc02ab0a5f009a4038e141200e380098038e000600e385538038e0aee00e382728038e0db600e382b28038e0ad200e382d88038e0e5200e382b68038e0aea00e3828a8038e0af200e3803b8038e00f200e3803d8038e09d200e382758038e042600e382f18038e0ae600e380718055606f60155820580556094a015582398055612ba015584ce8055609fe01558282805560afa015581e58055609420155842b80556003a0155802280556012e015580aa806de041601b78034806de00d601b78508806de0c8e01b780fd806de00ba01b78086806de0c4601b78321806de044201b78112806de107601b781de806de0b0601b780ec82ae202ab0a0900aac2a9c02ab057700aac13ac02ab04e500aac13a402ab037b00aac267402ab04a100aac025c02ab095d00aac0f2c02ab004500aac007402ab056f00aac1c3402ab05db00aac13fc02ab08e500aac1b6c02ab056500aac15d402ab051500aac15e402ab007700aac01e402ab007b00aac138c02ab04dd00aac15cc02ab090700aac1d6c02ab0a4900aac016402ab011100aac080c02ab002f00aac01b402ab01fd00aac1e7c02ab072b00aac07ec02ab058b00aac183402ab073b00aac085402ab093500aac14c4095100e385048038e002600e380018038e154e00e382bc8038e0aee00e3803b8038e00f200e3803d8038e09d200e382728038e042600e382ba8038e0ae600e3807180556067a0155844f8055607ee015584ae80556133a015582f4805560742015582028055608060155800e80556008a0155804b80556023601558323805560bda01558034805560e560a488071c282401c700130071c2a9c01c705770071c139401c706eb0071c157c01c7055b0071c15e401c7007d0071c01dc01c700790071c13a401c705730071c038c02ab075900aac0d8c02ab056700aac15ac02ab015500dbc1d1c036f095b00dbc255c036f08cd00dbc1f44036f037900dbc0df4036f001d00dbc04ac036f010100dbc039c036f064300dbc048c0cd101558504805560aee015582748055609ca015583ac805560ace015582b5805560bb6015581bb805560af60155828280556154e015582bc8055600ee0155803c80556043a0155804b8055602aa01b78373806de01d201b78539806de058e01b78091806de01fa01b781bc806de11c201b783b8806de10f201b781be806de015a077680aac282402ab021d00aac15d402ab051500aac084c02ab05e300aac141402ab05bf00aac2a9c02ab057700aac15e402ab007900aac13a402ab04e500aac06dc02ab037900aac238402ab077100aac149402ab037d00aac1e0c02ab00e700aac0dcc02ab032700aac22dc02ab092100aac24ac02ab073300aac221c02ab016d00aac055406eb073d048f40dce003a0373805881dea036f0a0900dbc15dc036f04e900dbc1394036f075900dbc159c036f056b00dbc176c036f04d100dbc0ddc036f057b00dbc15d4036f051500dbc084c036f05e300dbc1414036f05bf00dbc15e4036f01b701b9c0b1c06e700e701b9c16ec06e7037d01b9c22cc06e701db01b9c257c06e701d301b9c075406e708ad01b9c16dc06e7091f01b9c29e406e7017f01b9c147c0ce902c7855380b1e012e02c782bb80b1e09d202c7827280b1e0eb202c782b380b1e0aea02c7828a80b1e0af202c7803b80b1e00f202c7827180b1e09ba02c782b980b1e058e0373807e80dce022a0373829c80dce100e0373810580dce00d6037381b980dd6077a0375809b80dd6044206228163c2824058f01310163c15ac058f05db0163c0ddc058f057b0163c192c058f08790163c2864058f06490163c0334058f03730163c232c058f01370163c1a5c058f00e10163c20e4058f07eb0372406de141201b78098806de154e01b7804b806de0aee01b78274806de09ca01b783ac806de0ace01b782b5806de0bb601b781bb806de0af601b782ba806de0a2a01b78109806de0bc601b78282806de0b7e01b782bc806de00fa01b7803b806de00f201b78271806de09ba01b782b9806de0a4e01b78552806de06fa01b78080806de01ce01b7829b806de145201b7843b806de024601b7850c806de103a01b781b9806de107201b7809b81a5a01c70a090071c15d401c705150071c084c01c705e30071c141401c705bf0071c004c01c70aa70071c15e401c705770071c01dc01c700790071c139401c704e30071c257401c7099d0071c13fc01c705e90071c215c01c708fb0071c149c01c700e300dbc2254036f03c700dbc0f0c036f03c900dbc0efc036f03b900dbc1564036f057b00dbc04c4036f055d00dbc1674036f056700dbc15ac036f05db00dbc06dc058f03c10163c2a94058f03cd0163c039c058f0a290430406de01d201b78010806de10c201b7807e8190a01c70a090071c141401c705790071c178c01c705750071c145401c704ff0071c23ec01c702130071c215c01c705e90071c267401c705bf0071c004c01c70aa70071c15dc01c704e50071c1b6c01c705650071c15a401c700770071c01e401c705730071c136c01c702c70071c1d1c01c7049f0071c11b401c704930071c15ac01c707930071c007401c700930071c08bc01c7012b0071c128c01c701db0071c2a9401c705950071c03a401c706430071c03f401c70a070071c088c01c700e10071c038c036f05f900dbc240c036f01bd00dbc27bc036f07ab00dbc247c036f058500dbc080c036f01b701bac04dc0c19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1382738004e0da2001383718004e0aba001382ce8004e0ace001382b58004e0bb6001383868004e0872001380228004e058a001381f28004e0b42001384468004e0aae001384928004e0402001382bc8004e00fa0013803b8004e00f6001382758004e09ba001382ba8004e0ae6001381088004e0c42001381138004e14260013850a8004e1562001380808004e01620013807a8004e0b5a0013808f8004e0242001380178004e00d2001383808004e0f1a0013800a8172a00070a090001c15d4000705150001c15dc000704e90001c13ac000704e50001c084c000705e30001c15e4000700030009c004c01c708bd0071c05ec01c700e300aac061402ab06e100aac0cf402ab040b00aac157402ab) (ReplayFast.packedGroup 2 0x1c700450071c15e401c705770071c01f401c700770071c01ec01c704eb0071c137401c705750071c15cc01c709630071c285401c70ab10071c040401c700b10071c03d401c705ad0071c047c01c701210071c00bc01c700690071c1c0401c7078d0071c00540b95001382bb8004e09ca001383758004e0abe))))
def a2 : List (Nat × Nat) := [(1,0x1c406002b413203d), (9,0x1c407003001620ac05400f403e011), (113,0x1ac4aa81c407001c00c203d01800a403e011), (441,0x38808003f81b80c203001780a803e011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e3000fc1ce4003f09ad000fc1494003f08fb000fc1ba4003f0571000fc05e4003f012f000fc02c4003f05ad000fc1514003f0229000fc031c003f0a0d000fc08540f39001385048004e0aee001382728004e0006001382738004e133e001384ce8004e0872001385538004e001e0013854b8004e03160013821d8004e012e001383718004e0aba001382ce8004e0ace001382b58004e0bb6001383868004e0dd6001382af8004e0b42001384ae8004e112a001380228004e09fe001382758004e0882001382ba8004e0a2a001382bc8004e00fa0013803b8004e0bc6001382b98004e0406001380368004e0026001f821f8007e135a001f847d8007e0ae2001f80bb8007e025e001f80588007e0c1a001f810a814d200270a090009c003c002702030009c268c002705730009c15d40027006d0009c15dc002704e50009c1bac0027055f0009c139c002700030009c16840027099f0009c2574002708950009c00c40027099d0009c10e400270aa70009c2a5c0027018b0009c10ec002700970009c08440027016b0009c1b8c0027055d0009c1674002705670009c15ac002700450009c10f40027057b0009c13ac002704410009c15e40027007d0009c01dc002704e30009c1374002702130009c04c400270013000fc1954003f0129000fc0454003f0113000fc03d4003f064b000fc261c003f0443000fc0894003f0223000fc074c003f01d5000fc1664003f001f0027c1ba4009f00a10027c2964009f05d70027c279c009f08830027c10dc009f06dd0027c0604009f01b104784007e1412001f80078007e0406001f84d18007e0aea001f80018007e0aee001f82738007e09ca001f82b98007e0af2001f803b8007e00fa001f84cf8007e133a001f821c8007e0dd6001f82af8007e0b42001f84ae8007e112a001f80368007e09c6001f854b8007e0316001f821d8007e0262001f826e8007e0426001f82758007e0882001f821e8007e0af6001f83718007e0aba001f82ce8007e02d6001f80098007e0caa001f80948007e01ea001f82218007e03aa001f80ed8007e154e001f804b8007e0422001f808a8007e0c96001f81128007e0226001f80188007e117a001f82b38007e0ad6001f80228007e09fe001f828a8007e026e001f83068007e042a001f80dc8007e1502001f83d38007e0cc2001f836a8007e02a6001f80de8007e0436001f80578007e0152001f85278007e086e001f80d781b9200270a090009c08ac002705670009c15ac002705db0009c13fc0027099d0009c15d4002705150009c15e4002702210009c0364002700d30009c0334002706e90009c04dc0027060d0009c188c00270a810009c1434002705070009c077c002701bd0009c20e4002701d303604003e1412000f82bb8003e09ca000f82738003e0006000f83718003e0aba000f82ce8003e0ace000f82b58003e133e000f84ce8003e0872000f85538003e0dd6000f82af8003e0b42000f84ae8003e112a000f80228003e09d6000f82208003e0af2000f803e8003e00ee000f803d8003e09c6000f826f8003e09ba000f82ba8003e0ae6000f83688003e0026000f800f8003e00ce000f80078013e0876004f84b18013e142a004f85588013e0202004f80588013e01ea004f82d68013e11b2004f808f8013e0242004f80348013e0142004f833d8013e0cbe004f83748013e086e004f81108013e0366004f80e68236a003f0a09000fc2a9c003f0003000fc15dc003f099f000fc2674003f04e5000fc1bac003f055f000fc139c003f05a1000fc2574003f0895000fc004c003f06d1000fc22f4003f06e3000fc1574003f059d000fc159c003f056b000fc176c003f070d000fc10e4003f0045000fc0b14003f03e5000fc2234003f0557000fc2494003f04ff000fc13ac003f0441000fc15d4003f0515000fc15e4003f0077000fc01ec003f04df000fc1374003f00e3000fc007c009f004f0038c01c402ab020300aac0554030b070100c2c110c030b09ad00c2c2a64030b043f00c2c036c155501558371805560aba015582ce80556007a0155802b805560a9e0155840c805560cba015580fd805560dd20155806d805560c1a015580dd810fa00e30a090038c15dc00e304e50038c000c00e304e70038c267c00e3099d0038c10e400e30aa70038c1bac00e3055f0038c168400e3095d0038c225400e302c50038c0f9400e3088d0038c155c00e309250038c1b8c00e3055d0038c167400e305670038c15ac00e300e30038c025c00e300450038c13ac00e304410038c15d400e305150038c15e400e300770038c01ec00e304df0038c137400e305730038c136c00e30a110038c191c00e3000b0038c015c00e3007100aac1ba402ab065d00aac01bc02ab022100aac036c02ab022900aac10fc02ab052500aac06ec0c39004f85048013e0ae6004f82bb8013e0af2004f803d8013e00ee004f85538013e09ca004f80018013e09ce004f84cf8013e133a004f821c8013e0dd6004f82af8013e0b42004f84ae8013e112a004f81628013e07ca004f84468013e0aae004f84928013e0dc6004f82ae8013e0b3a004f82b38013e0ad6004f80718013e012e004f80228013e0d4e004f827f8013e0aea004f81058013e00d2004f80358013e1422004f83238013e0016004f802780556007a01558086805560dd2015583cb80556077a015580fe805560e560155821f805560dca0155838b805560e7a0155839d8247a003f0a09000fc22f4003f0577000fc1394003f04e7000fc1b8c003f055d000fc1674003f0567000fc15ac003f05db000fc1c34003f0045000fc0b14003f03e5000fc1bac003f055f000fc1684003f088d000fc155c003f0925000fc10f4003f057b000fc15e4003f0077000fc01ec003f04dd000fc15d4003f0573000fc07fc003f001f00aac006402ab001500aac17dc02ab043700aac171402ab0a1700aac252c02ab021f00aac073c02ab057100aac04bc02ab00b100aac1ddc02ab011f00aac048402ab054500aac01a40f19) (ReplayFast.packedGroup 3 0x3e50038c223400e305570038c249400e305150038c138c00e304dd0038c178c00e302290038c041400e309a30038c052400e3014b0038c247400e301f90038c214c00e307ff0038c17dc00e305bf0038c235c00e306470038c1b5400e302210038c043400e3009b032b4013e0162004f8080816b2003f0a09000fc004c003f0577000fc1394003f0003000fc139c003f000f000fc2a5c003f018b000fc10ec003f06e3000fc1574003f059d000fc159c003f056b000fc176c003f070d000fc267c003f099d000fc10e4003f0aa7000fc1bac003f055f000fc1684003f095d000fc2254003f0045000fc13fc003f04eb000fc1104003f0575000fc1454003f0579000fc01f4003f0077000fc01ec003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x770038c01f400e306eb0038c157c00e305a10038c257400e308950038c267400e304390038c2a9c00e300450038c004c00e3001f0038c10fc00e3000f0038c2a5c00e3018b0038c10ec00e301310038c013c00e304430038c076c00e309830038c15d400e3016b0038c083400e306e30038c157400e3059d0038c159c00e3056b0038c0b1400e3) (ReplayFast.packedGroup 1 0xe30a090038c15dc00e300030038c267c00e302130038c15e400e304e50038c13ac00e304e70038c110400e305730038c01ec00e3))))
def a3 : List (Nat × Nat) := [(7,0x3880c005782a013203d), (9,0x3880c0057826407a017), (15,0x3880f906002bc13203d), (39,0x2000fe07a03c818407c037010007c034016), (56,0x3880c005782640ee03d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x155809c805560422015580c8805560cfe0155832c80556012a027280a9c096c02a7025d00a9c1fcc02a7021100a9c064402a7024f00a9c036c0cb901058098804160ae6010582ba8041600da0105803480416040601058001804160b82010582bb8041609ce010582748041609ca010582718041609ba010581de804160cf2010582988041604420105806d80416042a0105800f8041611260105807180416020a015382b18054e0abe015382ad8054e0b42015383f781f8a020b04e30082c1374020b08070082c04c4020b022b0082c000c020b05750082c1454020b05770082c139c020b04e90082c15cc020b05670082c1ba4020b056b0082c176c020b0a2f0082c1c34020b010500a9c242c02a7025100a9c093c02a70137042e404160aee01058275804160ade010582bc8041600fa0105803b8041609ce01058274804160ae601058108804160ede010580918041601ea010582b8804160f7e01058128804160322024e8071c000c01c705770071c139c01c704e90071c094c01c707e501a74003e0ae6000f82ba8003e00da000f80348003e0006000f82bc8003e0aee000f803e8003e00ee000f803c8003e09ce000f82758003e09ca000f806c8003e019a000f82b18003e0ace000f82b58003e0bb6000f83b38003e001e00e383868038e021a00e3808f8038e002600e382b78038e077a00e3807a8038e0dda00e3806d8038e0ae200e382d08038e0b3e00e380c881fca01b30097006cc04c401b30573006cc15d401b3006d006cc080c01b30003006cc081401b30577006cc13a401b304e3006cc137401b30893006cc250401b30685006cc007c01b308e9006cc07ec01b30215006cc084401b30531006cc19fc01b30109006cc00e40f3d00cd82af80336026200cd82ac803360b4200cd82d180336003a00cd803280336120e00cd802c8033600be00cd8088803360f3e00cd84f480336077a00cd80fd803360b3e00cd811082692001f00970007c04c4001f05730007c00c4001f05750007c01b4001f00030007c15e4001f05770007c01dc001f007b0007c13a4001f04eb0007c1394001f04e30007c1374001f05db0007c1c34001f056f0007c003c019b00cd006cc1c0401b3064d006cc1c0c01b30571006cc086c01b30709006cc1fcc01b301e9006cc1a4401b3009b006cc084401b30191006cc1bf401b30225006cc14c401b309f1006cc044401b307af019d40336141200cd82bb8033609d600cd82ed803360e1a00cd82b7803360eca00cd804b80336026200cd82b9803360aea00cd803680336040600cd826b80336000600cd828a8033609d200cd82718033609ba00cd800e80336007200cd8376803360cfe00cd82ad80336042a00cd805080336111600cd800f803360b2600cd81b280336124a00cd803880336032200cd828280336026e00cd852e803360d3600cd84568259200e305770038c13a400e308930038c080400e301310038c089c00e3059f0038c29a400e300db05554007e02c2001f827f821f2001f00970007c04c4001f05730007c00c4001f05750007c01b4001f02030007c000c001f05770007c139c001f04e90007c138c001f04dd0007c003c003f001d000fc00e4003f034f000fc19fc003f0161000fc13fc003f0215043e4003e0aee000f82758003e0bb6000f83868003e0ade000f80018003e0af2000f803b8003e00f2000f803d8003e09ce000f82748003e09ca000f82718003e09ba000f82ba8003e0e02000f83268003e0e06000f82b88003e0436000f83848003e0fe6000f80f48003e0d22000f804d8003e0422000f837e8003e044a000f82988003e069e000f80888190a00070a090001c15e4000705770001c01dc000700790001c01ec000704e70001c13ac000704e50001c138c000704dd0001c15d4000705730001c1bac0007055f0001c2a9c000700030007c1684001f06e30007c267c001f04410007c1574001f095d0007c2674001f059d0007c2254001f04390007c159c001f00450007c15ac001f000f000fc10ac003f001d000fc007c00e306470038c1b1400e307010038c1c0c00e300690038c01b400e30a150038c110c00e307090038c241c00e309ad0038c044400e3043f0038c026c0a61001f85048007e003a001f82bb8007e09ca001f82738007e0dc6001f82ae8007e0b3a001f82b38007e0ad6001f82ed8007e0e1a001f821e8007e0af6001f82758007e0882001f82bc8007e00ee001f803c8007e00ba001f80098007e12c6001f821f8007e00ca001f84d68007e0c86001f8073815c20027011f0009c04340027005d0009c0074002705db0009c15e4002705770009c01f4002700770009c01e4002704eb0009c1374002705750009c15cc002700f50009c2854002700650009c27f4002709070009c04c40027006b033c4003e1412000f82bb8003e09ca000f82738003e0006000f83718003e0aba000f82ce8003e0ace000f82b58003e133e000f84ce8003e0872000f85538003e0dd6000f82af8003e0b42000f84ae8003e112a000f80228003e09fe000f82758003e0882000f82ba8003e0a2a000f82bc8003e00f6000f80078004e152e001380c58004e08760013804b8004e0026001f800f801c6087e00718098801c600e200cd806680366042a00d9805080366013600d98374803660ec600d9845a80366026e00d984bc80366018e00d9810b80366015600d983068036613f600d980a5803660dca00d984b58247a019b0a090066c15e4019b05770066c1394019b04eb0066c139c019b04410066c15cc019b007b0066c01dc019b007d0066c2a5c019b018b0066c10ec019b01310066c013c019b04430066c076c019b08bd0066c1b8c019b055d0066c1674019b05670066c15ac019b04e30066c1374019b02130066c15d4019b05310066c19fc019b010d0066c044c019b021b0066c02bc019b06470066c1d8c019b06610066c10dc019b01ff0066c0864019b00a90066c073c019b06930066c1b94019b061b0066c0604019b096f0066c074c1105) (ReplayFast.packedGroup 3 0x770007c01e4001f04e90007c13ac001f04e50007c137c001f04dd0007c003c02a7010500a9c04a402a7010f00a9c044402a700f500a9c05ac02a707ef00a9c055402a7015300bbc00e402ef016100bbc241c02ef029100bbc21c40525016b8001805ae0aee016b8273805ae09d2016b8275805ae0de2016b80b5805de0fc6017781af805de0f7e036080b5c000c02d7057700b5c139c02d704eb00b5c1bf402d70a8900b5c0a2402d701e90143405560262015582b9805560aea015580368055600d201558101805560006015582e0805560aee015582748055609d6015582728055609c60155826f8055609ba015583f78055602a6015583428055602c20155800f8055603f60155847480556042a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15382b98054e0aea015380368054e0406015382718054e09be0153826e8054e0d0a015380b08054e0dfa0153800f8054e119e015384748054e045e0153810a8054e0272015381468054e0422015380c88054e0cd60153814a8054e04ee015380878203a001f05730007c15d4001f00690007c000c001f05c10007c15e4001f05770007c01f4001f) (ReplayFast.packedGroup 0 0x54e0006015382bb8054e09ca015382e08054e0fde))))
def a4 : List (Nat × Nat) := [(1,0xe2030013203d), (7,0x3880ae04c81e40e206101e808003e017), (9,0xeac6b10e2047c0f206101e80bc03e011), (15,0xd80608274132096), (56,0x6b12fd15503880ae05402700f207103080f403e011), (102,0x31b17441820ae03c81d80e206101f00f405802a013008003e011), (108,0x174038809903c81c40c203d010007c02e011), (113,0x71015c09c04c80f405c010), (130,0x7102f00ae04c81e40e206101e807c02e010), (169,0x3880ae056827413207903800f402e010), (181,0x3880ac04c81f807a010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10982e0804260aea010981028042609d201098345804260a9a010984748042609ce010982758042601ae010984ad8042603e2032e806bc0d0c01af019101ab40346141200d1800180346040a00d182bb8034609d200d1834580346119e00d180cc80346070e00d184ad806ba001f0a090007c15cc001f05750007c01b4001f00690007c000c001f05150007c15e4001f05770007c01f4001f00770007c139c001f04e90007c1394001f04e30007c137c001f000f0068c042401a301850068c066401a308930068c156401a3055d0068c158401a305650068c15a401a305b10068c06bc01a3068d0068c057c01a3097d0068c08bc01a308e90068c0e5401a303590068c0dac01a3038f0068c084401a301910068c15ec01a303450068c162401a308230068c035c01a300d100d8c17740363077900d8c21ec036301230334406be000601af82ba806be0a2a01af82bb806be09d201af8275806be065601af8484806be065e01af80ca81a7a03330a0900ccc15cc0333057500ccc01b40333006900ccc080c0333000300ccc15dc033304e700ccc138c033304df00ccc13740333095d00ccc1a140333016100ccc1bf40333001f00ccc07ec033308e900ccc08bc0333021500ccc08440333053300ccc19ac0333010f032c4061614120185800180616040a018582bb8061609d2018582758061609ca018582ba80616045a0185850a806160ad6018582b3806160ac6018582af806160ab60185845380616119e01858438806160726018584ae80f620213000f0084c15cc021305750084c01b4021300690084c000c021305c10084c15e4021305770084c01f4021300770084c01e4021304e90084c13ac021304e50084c04c40213010900c2c057c030b016700c2c0584030b024d00c2c0c94030b05d500c2c2424030b032f00c2c0194030b018b00c2c0414030b033100c2c1f34030b01e9042d40426141201098007804260ae6010982ba8042600da01098034804260006010982bc804260aee0109803e8042600ee0109803c8042609ce010982748042609ca01098474804260422010980848061602ee0185843880616030a019980c580666069e019984ae80eba031700e700c5c14e403170123029b406161412018582bb8061609ce018582748061606c2018584ae80eda02ef0a0900bbc15dc02ef04e700bbc13a402ef04eb00bbc0d7c02ef095d01da404261412010982b9804260aea010980348042600da010980988042600060109847480426042201098082804260aee01098272804260426010982e0804260a9a01098007804260a2a010982748042609d6010983f7804260322010980bb804260a86010980848061612ba0185843980d2a02ef0a0900bbc1bbc02ef000f00bbc15cc02ef057500bbc01b402ef006900bbc080c02ef000300bbc15e402ef057700bbc01f402ef007700bbc01e402ef04e900bbc138c02ef04dd00bbc054c02ef095d00bbc007c02ef07df00bbc0e7c02ef021500bbc039c02ef053100bbc04441201015383778054e0fc60153819d8054e01ce015384808054e024605368084c2824021300030084c15dc021304e90084c13ac0213034d0084c25740a85010582718041609be0105806d8208a001f05730007c15d4001f00690007c000c001f05c10007c15e4001f05770007c01f4001f00770007c01e4001f04eb0007c1394001f000f0082c0824020b00370082c0114020b01530082c0414021301290084c0444021300f50084c241c0213016b0084c1fbc021302910084c21c40525000f82b98003e0062000f82ba8003e00d2000f80018003e0a2a000f82bc8003e0aee000f803e8003e00ee000f803c8003e09d2000f82758003e001e010980a9804260212017780bb806161126018582ac806160aba018582b0806160aca018582b4806160b620185839480616030a018b83508062e1316018b83f88062e032a018b80f78062e144a018b81a58062e0fda018b800e8062e00c2018b82ef8062e024600f480c2c15dc030b04e900c2c224c030b055900c2c1574030b056100c2c1594030b056900c2c16c4030b072900c2c15e4030b007d00c2c01dc030b007900c2c13ac030b04e500c2c15d4030b057300c2c0dac030b039300c2c0074030b017900c2c0174030b011f00c2c1914030b00f500c2c0844030b07f303f3405e611be017983b9805e60ad2017982d8805e60e5201798267805e60b82017982bc805e60aee0179803b805e600f601798109805e60aea01798380805e60e0601798435805e60fce01798361805e60b2a017980ed805e603d201798552805e6124e017980e38185202ef057300bbc15d402ef006d00bbc01a402ef020300bbc000c02ef057900bbc15dc02ef007d00bbc01dc02ef04eb00bbc138c02ef04df00bbc137402ef068500bbc058402ef06fd00bbc007c02ef01fb00bbc233c02ef08e900bbc08bc02ef021500bbc084402ef019100bbc19ac02ef012900bbc043c02ef00f500bbc196402ef042300bbc07a40841010980078042602a6010982b9804260aea0109803680426040601098001804260aee010982738042609c60109826e8042602aa010983428042602c20109837e80426003e010980fd80426119e0109847480426045e0109810a80426027201098217804260422010983358042611f20109800e804260212064080aac282402ab057900aac15dc02ab007d00aac01dc02ab007b00aac139c02ab04e900aac13ac02ab057300aac0d6402ab035f00aac0d3c02ab097100aac007402ab036100aac1c0402ab011f007a4054e0406015380018054e0aea0153828a8054e0af2015382bb8054e00fa0153803b8054e09ce015382748054e09d6015382718054e0ae6015380a9805560de2015580b5805560162015580968055611b20155810a80556003e015581ac805560fc6015581af805560332069e80a9c000c02a705c100a9c15d402a7051500a9c15dc02a704e900a9c13ac02a704e500a9c1fbc02a7015300aac095c02ab025b00aac06540d3d) (ReplayFast.packedGroup 3 0x36900ccc0d5c033307ef00ccc09540333001d00ccc01940333090700ccc1e4c0333005f00ccc08bc033300df00ccc06ac03330811006b406161412018580078061601a2018582b9806160aea018580368061600d201858001806160aee018582738061602c2018584ce806160dfa0185847480616045e0185810880616020a018583c980616085a018580c880fe201a30a090068c15cc01a305750068c01b401a300690068c000c01a305c10068c081401a305770068c139c01a304e90068c139401a302130068c1a2c01a308e90068c153401a302110068c08bc01a300d100c2c0414030b010900c2c2574030b099d00c2c0ec4030b019101d2404261412010982bb8042609ca01098001804260426))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18582e0806160aee018582738061609d2018582758061609ca018582bc80616030a019980cc806c60f6601b18338806c60f7a01b18108806c6045e01b181af806c6020a01b1831880d2a0333000300ccc17040333057500ccc14540333057900ccc15dc0333007700ccc01e4033304e700ccc13a4033304e500ccc137c0333021300ccc15cc0333) (ReplayFast.packedGroup 0 0x616001e01858068806160ae6018582ba8061600da01858034806160006))))
def a5 : List (Nat × Nat) := [(7,0x71015c09903c818407a017), (104,0x71013207903000f403c017), (107,0x70030416209c03000b005001c), (130,0x4001e40ec07101e80c0052026), (132,0x71013809903000f405001e), (169,0x15c0a804e02400fe07a03b01c40c203e01500a004c01c), (170,0x71015c0ac04e01e40e006101e808003e011), (187,0x3880fc056026407a01e), (188,0xd0e1c408f03f41e00c105681c00c205601e808003e00e), (194,0x71015c09903c81c407a017), (197,0xfe07a03b01c40c203e01800bc054026), (215,0x71013c09c04c81c007a01e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b382b3806ce0ac601b38108806ce045e01b3836c806ce0b4601b3829e806ce0ac201b382ac806ce0dc601b384c0806ce0aca01b382c2806ce112a01b380c8806ce0ad201b3804a806ce0dc201b3832c806ce01ba01b3803f806ce019201b38421819b20333018500ccc003c0333057300ccc15d40333006d00ccc01a4033304d700ccc000c033305c100ccc14540333057900ccc15dc0333007d00ccc01dc0333007b00ccc139c033304e900ccc13ac033304e500ccc137c033304dd00ccc084c0333019900d9c06ac0367068d00d9c218c0367067100d9c08440367020900d9c06cc036f06ed00dbc0d3c036f00e300dbc0c94036f033500dbc0dbc036f036900dbc0db4036f055b00dbc216c036f077100dbc222c036f033b00dbc0dc4036f059300dbc02c4036f092500dbc19bc036f011f00dbc0484036f070100dbc0054104901b38504806ce042601b38001806ce0b8201b382bb806ce09ca01b382ba806ce0a2a01b380cc806ce035601b38108806ce0af201b38338806ce09d201b38449806ce0ab201b382ae806ce0ac201b382b2806ce0ad201b382d8806ce0e5201b380c2806ce001e01b382b9806ce00da01b38034806ce00fa01b3803b806ce00f201b38275806ce036601b781cb806de071601b784d5806de031607ec80d9c28240367000300d9c06640367086300d9c08240367021300d9c17040367057700d9c13940367057500d9c1454036701ab00d9c08440367057900d9c19c4036707b100d9c1a34036704e900d9c224c0367055900d9c15740367056100d9c15940367056900d9c16c40367018500d9c003c036704d700d9c08140367007700d9c01e4036704e700d9c13ac036704df00d9c15cc036701b300dbc1dc4036f01b700dcc09540373094d00dcc035c0373032900dcc1d1c0373033700dcc039c037307a300dcc00740373079300dcc15ac037305d900dcc0e040373084f00dcc03cc0373056700dcc016403730a1d00dcc24940e4901b78431806de041201b782bb806de0af201b783d8806de09d201b78449806de0ab201b782ae806de0ac201b782b2806de0ad201b78267806de0ae601b782ba806de00da01b78034806de0b8201b7803e806de00ee01b7803c806de09ce01b78272806de09be01b780c5806de066201b781b0806de0ae201b7812e806de115601b78018806de003a01b7842d806de0e1a01b7804b806de120e01b781a6806de0bb601b784c2806de00ba01b78427806de07d201b782b5806de001601b78381806de044201b782c5806de0b0a01b78361806de039609ca80d9c218c0367020900d9c15dc0367057900d9c1ec4036704e900d9c224c0367055900d9c15740367056100d9c15940367056900d9c133c0367057300d9c15d40367006d00d9c01a4036705c100d9c01f40367007700d9c01e40367007b00d9c139c0367035d00d9c09640367058100d9c0e240367032d00d9c1c340367018b00d9c00c40367001d00d9c176c0367039900d9c241c0367005d00d9c1c0c0367086b00d9c1b0c0367059500d9c2a940367092700d9c071c14d9019982bb8066609d201998449806660ab2019982ae806660ac2019982b2806660ad2019982d8806660e52019980c280666001e019982b9806660aea019980368066600d201998001806660b82019982bc8066600fa0199803b8066600f2019982738066609d601998272806660b8601998386806660bb6019982b5806660ace019982b1806660abe019982d1806660ab6019982d0806660fde019983f18066600ca019980cc806ce0f7a01b380f6806ce03d201b382cd806ce031609a880ccc06140333057700ccc13a40333089300ccc15640333000300ccc13ac0333000f00ccc170c0333070d00ccc176c0333056b00ccc159c0333056300ccc168c0333055f00ccc156c033304e500ccc1704033304e700ccc1684033307ef00ccc1f8c0333006500ccc15740333056100ccc15940333056900ccc16c40333072900ccc15cc0333057500ccc01b40333006900ccc15e40333007d00ccc01dc0333007900ccc0e5c033307b900ccc07ac0333038b00ccc062c0fd901858007806160ae6018582ba8061600d201858001806160a2a018582bb8061609ce018582748061609d6018584b1806160ad6018582b3806160ac6018582af8061601a201858449806160ab2018582d0806160b46018580c2806660fe2019983ab8066603de039680c2c15dc030b04e900c2c13ac030b096300c2c15ac030b056700c2c158c030b055f00c2c156c030b000300c2c1394030b05c100c2c139c030b089300c2c1684030b07ef00c2c1f8c030b01b100c2c0664030b057500c2c1454030b057900c2c01dc030b007900c2c01ec030b021300c2c0e4c030b039100c2c07b4030b077100c2c06ac030b068d00c2c218c030b039500c2c0844030b01af00c2c0824030b001d00c2c1c04030b005d032240346141200d182b9803460aea00d1803480346040600d18001803460af200d182bb8034600ee00d1803c8034609ce00d182758034609be00d1826e8034612ba00d183428034602c200d1837e80346151200d180fd80346119e00d18474803460b8600d1810880346145a00d182b4803460aca00d182b0803460aba00d183a6803460ab200d1837180346115200d1844a80346032200d1800e803460dc200d183228034600be06588007c2824001f05730007c15d4001f006d0007c01a4001f02030007c000c001f05790007c15dc001f00770007c01e4001f04e30007c1374001f000f0068c0344030b018500d9c06c40367016100d9c2674036706fd00d9c2a240367001f00d9c233c036708e900d9c12040367022f00d9c0a840367021500d9c08440367001d00d9c19ac036701110322406c6000601b182ba806c60a2a01b182bb806c609ce01b18274806c609d601b180cc806c6071601b181ab806c6070e01b180ca81a7a0333000300ccc17040333057700ccc13a4033304eb00ccc13940333057900ccc19c4033307bd00ccc07dc0725) (ReplayFast.packedGroup 4 0xde1412003782bb800de0af20037803c800de00ee0037803e800de0ae6003782ba800de00d200378036800de0006003780cc800de02c200378474800de0422003780c2800de09ba0037826f800de09d600378273800de001e003784ae800de0dfa00378544800de040600378342800de03f60037800f800de042a0037809c800de0366003780c5800de0b8600378386800de0bb6003782b5800de0ace003782b1800de0abe0037801c800de006e01bd8022806f6130201bd8483806f602d601bd802f806f6032201bd832c8167a00730a09001cc15dc007304eb001cc000c0073000f001cc061400730199001cc1bf400730a89001cc080c00730685001cc007c00730139001cc025400730579001cc01e400730077001cc01f400730573001cc15d400730069001cc01b400730161001cc23a400730211001cc1374007304df001cc139c0073095d001cc07ec00730215001cc06cc0073018b001cc170c0073070d001cc176c0073056b001cc159c00730563001cc157c0073022f001cc00e4037b065900dec06e4037b08a900dec05ac037b019102cf406e6003a01b98483806e600b2064080dbc1b8c036f0191037040256012a01b7804b806de052e01b780f680a620073005f001cc032400730907001cc00740073003900dbc1d3c036f066500dbc198c036f055700dbc0254036f021900dbc0a5c036f029b00dbc1b1c0f9101b382e1806ce0e1a01b382ed806ce0ad6))
def a6 : List (Nat × Nat) := [(7,0x3880ae04c81e407a017), (27,0x71015c09903080f403e017), (74,0x101064030412007c03c01c40c2051), (104,0x71013a09903c01c007a017), (194,0x3880ae04c81c007a017), (204,0x3880ae04e026407a017), (216,0x38809c04c81c00c003d), (217,0x10106403041620ae04f02400f8078038816007002e0160098048008), (219,0x5f806082c4058028), (220,0x1c40a003e01800bc054026010007c022008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4dd001bc084c006f0037001cc2a5c007301ad001cc2a4c00730209001cc057c00730941001cc058400730559001cc157400730561001cc159400730569001cc16c400730729001cc00e400ff0961003fc01fc01a303450068c28b401a307c30068c06c401a301af0068c266401a302570068c170c01a307f30068c00c401a303950068c03d401a3011f0068c048401a301790068c00541049007f8001801fe040a007f82bb801fe09d2007f82e0801fe09ca007f82ba801fe0a2a007f8109801fe006e007f80d6801fe1282007f82ac801fe0aba007f82b0801fe0aca007f82b4801fe0b62007f80b0801fe0412007f8549801fe0f66007f8007801fe152e007f83f4801fe0ae6007f8036801fe00d2007f826b801fe0af2007f803e801fe00ee007f803d801fe09d6007f826f801fe09ba007f803f803460b8600d18386803460e2a00d182ed803460b3600d182b5803460ace00d182b180346143a00d182af803460e9e00d18492803460ab600d182cf80346114e00d1806480346121a00d185378034603d203968064c02c40193066f0064c047c019301210064c1c04019300150412401fe1412007f801c801fe0006007f82e0801fe0aea007f828a801fe0426007f801b801fe1526007f8117801fe0aee007f8272801fe035a007f80b0801fe040a007f8274801fe1282007f80af801fe0412007f83d9801fe001e007f854b801fe0fd2007f8107801fe0ae6007f8036801fe00d2007f8101801fe0af2007f803e801fe00ee007f803d801fe09ce007f8275801fe09c6007f8082801fe0642007f81a1801fe068e007f82cf801fe049e007f81a5801fe0af6007f82af801fe012e007f83f9801fe0ac6007f81a6801fe0ace007f8058801fe01ea007f82b5801fe11b2007f808f801fe024a007f8093801fe0bb6007f810a801fe0142007f833d801fe13f6007f851f801fe067e007f81a0801fe0dca007f8111801fe0e6a007f84ba8278200730003001cc170400730575001cc145400730213001cc00dc00730a93001cc08bc00730577001cc1394007301ad001cc058400730205001cc13a400730941001cc003c00730a97001cc15cc0073006d001cc01a4007304e7001cc13ac007306d3001cc0d7c0073069f001cc07b400730359001cc041406b900378504800de000600378007800de0fd2003782b9800de0aea00378036800de00d200378101800de0b820037828a800de0aee00378273800de09d200378275800de0426003782f1800de0af2003780c4800de030e003780c7800de00720037801b801fe03f6007f8342801fe06b2007f819c801fe06be007f81ab801fe04a2007f80c2801fe0016007f81ae801fe06a2007f80f6801fe0a4a007f80dd801fe0f0e007f8319801fe0e6e007f8306801fe03a2007f8441801fe0a02007f80ee801fe134e007f80c0801fe123e007f82908069a006f0003001bc003c006f018f001bc061c006f0189001bc15cc006f0575001bc01b4006f0069001bc080c006f0577001bc139c006f04e9001bc138c006f04df001bc1374006f0037003fc0fbc00ff0359003fc196400ff06fd003fc007c00ff00d1003fc043c00ff022f003fc08540cd500378504800de001e00378001800de030e0037801c800de041e003782bb800de09ce003783a6800de0ac2003780c4800de0fd2003782b9800de0aea00378036800de00d200378101800de09d60037826f800de09ba0037801b801fe0332007f84ae801fe0d0a007f837e801fe003e007f8117801fe042a007f809c801fe00fe00c98082803260da600c9813780326073a00c984c08036200ff022f003fc159400ff0569003fc170c00ff0095003fc1c3400ff05db003fc15ac00ff0567003fc161400ff0563003fc157c00ff05a1003fc1b4400ff0895003fc260400ff0659003fc037400ff007f0064c032403670843033640666001e0199800180666030e0199801c80666006e019982bb8066609ce01998378806660312019982b9806660aea019980368066600d2019982bc8066600fa0199803b8066609d2019982758066609ca0199826f8066609ba01998449806660672019981af806660b420199832c806660abe01998090806660ac6019982b3806660ad6019982ed806660e1a019980c28066606ba019982e1806660ee2019983468066606c2019983e8806660162066e80c2c04c4020900398504800e60006003982bb800e609ce00398274800e609d6003984ce800e60f7a035e801bc003c006f0003001bc061c006f0037001cc062400730573001cc15d40073006d001cc01a400730577001cc139c007304e9001cc0fb400730357001cc04140073022f037e400de0006003782bb800de09ce00378274800de09d60037801b800e608b2003981ab800e608ae003980f681bf2006f0a09001bc000c006f0577001bc139c006f04e9001bc1ee4006f099d01ae4003e1412000f82b98003e0aea000f80348003e0406000f80018003e0aee000f82738003e09d6000f826f8003e09ba000f8007800de030a003780cc800de12ba00378342800de02c2003784ce800de0dfa00378544800de003e003780fd800de11d200378117800de042a0037809c800de0422003780d9800de006e003983c9800e607aa003980f680f5a006f0a09001bc1374006f04df001bc15dc006f04eb001bc139c006f0003001bc15cc006f0575001bc01a4006f000f001bc0614006f0199001bc2574006f06fd001bc2a24006f0203001bc1a14006f01fb001bc0584006f08e9001bc007c006f0215001bc04e4006f01b3001bc170c006f070d001bc176c006f056b001bc159c006f0563001bc157c006f055b001bc0844006f022f001bc01b4006f0579001bc01f4006f0077001bc01e4006f018b001bc0254006f0037001cc28ec00730895001cc1f7c00730559001cc16840073055d001cc064400730561001cc167c00730565001cc161400730659001cc15a4007300dd001cc2004007300fb001cc01fc007305b1001cc261c0073066d001cc13c40bcd) (ReplayFast.packedGroup 3 0x3980d7800e6005e003980d8800e60412003982bc800e600fa0039803b800e600f60039807a800e6023e00398380800e60cf6003980ff800e6002a003982e2800e200ff0a09003fc15dc00ff04e7003fc13a400ff04eb003fc0e4c00ff096101af400e6141200398001800e60b82003982bb800e609ca003982ba800e60a2a00398109800e6006e00398108800e6035a003980b0800e6001e00398273800e609d2003982bc800e60d3e003981ac800e6070a003984f0800e6105a003980e3826ea006f0a09001bc000c006f000f001bc1fa4006f0573001bc15d4006f0069001bc1704006f0515001bc0814006f0579001bc15dc006f007d001bc01dc006f04e9001bc13ac006f04e5001bc137c006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3982d8800e60e52003980b0800e6152600398007800e60fd200398275800e600fe0039834f800e6145a003983f9800e60fce0039812b800e60b86003982bb800e609d200398001800e60b8200398272800e60aea0039828a800e604260039801b800e60422003980d6800e602c200398007800e600fe0039834f800e61332003982b9800e602be) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3982bb800e609d2003982e0800e609ca003982ba800e60a2a00398109800e6006e00398108800e6035a003984a0800e60ab2003982ae800e60ac2003982b2800e60ad2) (ReplayFast.packedGroup 0 0x398001800e6040a))))))
def a7 : List (Nat × Nat) := [(7,0x1c4057026407a017), (27,0x1c404c80f4060017), (28,0x1c404c81c007a017), (63,0x3880fc05782700e003d), (100,0x2aa01fc0f4076038818407c03801800a404c024010007c034011), (194,0x3c81d80e206101e80c0052026)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27803b8009e00f2002782728009e09be002782b98009e02ee0027844a8009e07b60027848a8009e0322002782ac8009e0b46002782cf8009e0aba002782b08009e0aca002782b48009e0b62002783948009e0afa00278013800a6109e0029806d800a60b060029840a828f2004f0a090013c00dc004f095d0013c2254004f05590013c1574004f05610013c1594004f05690013c15dc004f04eb0013c15bc004f070d0013c176c004f056b0013c159c004f05630013c157c004f00030013c0584004f08e90013c05dc004f01910013c167c004f05730013c1704004f05750013c1454004f04e50013c2454004f07510013c168c004f099d0013c0f5c004f00970013c13fc004f05790013c1c9c004f09470013c0844004f06fd0013c08bc004f000f0013c01dc004f04e10013c137c004f04dd0013c005c004f001b0013c00a4004f071b0013c009c01b30825006cc161c01b306b1006cc03ec01b30749006cc212401b30a7501ee400de1412003782bb800de09d6003782b7800de0e1a003782ed800de0ad6003782b3800de0ac6003782af800de0ab600378001800de0b8200378102800de0af20037803b800de00f200378273800de09d20037826f800de09ba003782ba800de0ae600378449800de057e003781af800de0fa6003782ac800de124a003782ae800de0ac2003782b2800de006e00d981b78036600ca00d9806c80376041200dd847480376032200dd81a5803760ea200dd807680376115e00dd83e88037612b600dd806e803c603fe00f1800b803c6003600f18010803c60c1200f182e2803c60b2a00f18463803c6038600f183e5823ba01bb0893006ec156401bb055d006ec158401bb056f006ec1c3401bb05db006ec15ac01bb0907006ec213c01bb005f006ec036c01bb00dd0078c196401e303970078c161401e301fb0078c06ec123500ed82bb803b609d600ed8274803b6000600ed8273803b606be00ed806c803b6041200ed8474803b6032200ed81a5803b6006e00ed81b7803b600ca00ed8449803b60ab200ed82ae803b60ac200ed82b2803b60ad200ed82d8803b60ade00ed8386803b60af200ed803b803b600f200ed826f803b60ae600ed8022803b6003a00ed82cd803b6109e00ed83dc803b601b60396806cc15dc01b304e9006cc13ac01b30037006cc0dbc01b30065006cc224c01b30559006cc157401b30561006cc159401b30569006cc16c401b304e7006cc0d7c01b3056f006cc1c3401b305db006cc15ac01b30567006cc158c01b3000f006cc000c01b305c1006cc15d401b30515006cc15e401b30077006cc01e401b3007b006cc139401b30573006cc036401db001d0076c034401db06470076c082c01db07510076c00f401db08d10076c18c401db01fb0076c1e7c0b3500d98504803660aee00d982748036609d600d9801b8036606de00d98449803660ab200d982ae803660ac200d982b2803660ad200d982d880366057e00d983e980366124a00d982738036606be00d982b7803660e1a00d982ed803660ad600d982b3803660ac600d982af803660ab600d98001803660b8200d98102803660af200d9803b8036600f200d9826f803660aea00d982b980366115e00d98453803660fa200d984748036612b600d980c8803660b3600d981a580366012e00d9806c803b603fe00ed800b803b6003600ed8010803b60c1200ed82e2803b60b2a00ed8463803b6038600ed83e5823ba01b30065006cc224c01b30559006cc157401b30561006cc15bc01b3070d006cc176c01b3056b006cc261401b3084f006cc07ec01b3000b006cc036c01b3091b006cc161401b301bb01cb40346003a075a801bc15dc006f04e9001bc224c006f0559001bc1574006f0561001bc1594006f0569001bc16c4006f0729001bc139c006f04eb001bc0d7c006f056f001bc1c34006f05db001bc15ac006f0567001bc158c006f055f001bc156c006f000f001bc000c006f05c1001bc15d4006f0515001bc0814006f0579001bc01f4006f0077001bc01ec006f04e5001bc1374006f0213001bc15cc006f09b1001bc061c006f0915001bc19cc006f034b001bc2a4c006f0209001bc229c006f059b001bc019c006f022f001bc00dc01a3006b0068c00e401a303970068c07ac01a307ed0068c02c401a305450068c015c01a3011f0068c1ad401a3083f0328400e609be0039826e800e601b60039856081972006f0577001bc13ac006f056f001bc1c34006f04e9001bc224c006f0559001bc1574006f0561001bc1594006f0569001bc16c4006f04e5001bc000c006f05c1001bc15d4006f0515001bc139c006f035f001bc19cc006f059b001bc025c006f0213001bc061c006f0a93001bc08bc006f09b1001bc0d2c006f0067001bc176c006f056b001bc159c006f0563001bc157c006f055b001bc0814006f0915001bc229c006f0209001bc15e4006f017b001bc0afc006f07d3001bc2494006f000f001bc01f4006f0077001bc01ec006f002b001bc0e6c006f0a6f001bc0e5c006f0105001bc036c006f020b001bc2af4006f02250307400ae016205ac8007c000c001f05c10007c15d4001f05150007c0814001f05770007c13a4001f04eb0007c1394001f02130007c15cc001f006d0007c003c005707e90015c00dc005702110015c1bdc00570a970015c06b400570a930015c08240057015f0015c2504005701610015c00e40057002b0068c096c01a3006701a5400ae0422002b83d9800ae0af2002b82bb800ae00fa002b803b800ae00f2002b8274800ae09ca002b8271800ae09ba002b82ba800ae0ae6002b83f9800ae03da002b801580346049a00d1812e80346049e00d1812a8034604b200d1807a8034600a200d1809481952005700670015c00ac01a303210068c0d0c01a303490068c167c01a3034d0068c157c01a300b10068c03d401a305630068c049401a301290068c159c01a305410068c195401a306790068c17cc01a3056b0068c03b401a300f10068c1db401a308d30068c13b40d59) (ReplayFast.packedGroup 3 0x2984ce800a60e9a002982b0800a60aca002982b4800a60b62002982cd800a6012e00298505800a6004e00298108800a60bb600298007800a60af20029803b800a600f600298508800a6010600298005800a60b160029853f811da004f0a090013c000c004f00370013c0584004f08e90013c0844004f06fd0013c08bc004f099d0013c1704004f05750013c1454004f05770013c139c004f04eb0013c1394004f00270014c0114005304590014c1e4c0053091502424009e1412002780018009e006e002780b08009e11d2002781088009e133a002784ae8009e0aee002782758009e0ade002783868009e0bb6002782b58009e0ace002782b18009e0abe002782e08009e0aea0027828a8009e0af2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6fd0014c08bc005304ff0014c137c005304dd0014c15e4005304330014c1f1c005307270014c14bc00530029006cc006401b30015006cc1d1401b30587006cc1d2401b3048d006cc036c01b30ac1032d400a6141200298001800a6006e002980b0800a611d2002982bb800a609d600298273800a6086600298297800a60f8e002982b7800a60e1a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x56f0014c1c34005300370014c2674005300030014c0584005308e90014c139c0053074d0014c1584005305650014c15a4005305b10014c166c005300270014c08440053) (ReplayFast.packedGroup 0 0x14c2824005305770014c13ac0053))))))
def a8 : List (Nat × Nat) := [(7,0xe2026407a017), (19,0x7101f809903880f4042011), (20,0x1c407e02b813207101e80b803e011), (21,0x10007f03d01d80c203e010007c034016), (27,0x7101f809c04c81c407a011), (28,0x7023578710100079038818407a030014809804001f), (104,0x7c03001780a804c02000f806802c011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2982ba800a60a2a002982bc800a600fa0029803b800a609c6002982b9800a610360029806d800a60dda002983c5800a6122a00298094800a602be0029807a80932004f05770013c13a4004f00230013c224c004f00030013c139c004f05790013c15cc004f02510013c05ac004f08e70013c1fa4004f077f0013c1b4c004f034f0013c206c06b9002385048008e0006002380038008e0f7a002382bc8008e0aee0023803e8008e00ee002382738008e09c6002381098008e0ae6002384ae8008e0dfa002385448008e045e002380f68008e0016002380b58008e0502002381308008e050a002380588008e01ea0023846c8008e02520023810a8008e0142002383c58008e04fe0023806d8008e0d3a026e8005c1bf4001701ed0005c0584001708e90005c13fc001707bd0005c1704001705750005c1454001705e30005c15e4001705770005c1c9c0017000b0011c2474004701490011c1a140047001f0011c04cc004704fd0011c067c004708bf0011c184c004709cd0011c14a4004701bf0011c16fc004701a50011c060c0c31000b83c18002e027e000b80f381782000f0a090003c003c000f00030003c1704000f05750003c1454000f05790003c15dc000f00770003c01e4000f007b0003c139c000f04e90003c13ac000f04e50003c15cc000f056f0003c1c34000f05db0003c15ac000f05670003c158c000f055f0003c156c000f00070005c002c004700270011c05840047099d0011c13fc00470a890011c008c005308e90014c0a94005308a90014c0a1c005302350014c09ac0053003b0014c1564005309150014c0644005307270014c222c005305a30014c1d4400530a050014c00a4006f091d001bc07e4006f05e5001bc241c006f005d0327400a6000e002982bb800a609ca00298275800a609d200298273800a60006002982e0800a6004e00298544800a61152002982b9800a60ade00298386800a60bb6002982b5800a60ace002982b1800a60aea0029828a800a602c200298143800a6122a00298474800a60322002983a8800a604f600298108800a60dfa00298117800a60bc6002980a4800a60e9200298342800a605620029827e800a6020a002981148067a004f035f0013c1fbc04b5002385048008e000e002380058008e0aee002382758008e0ade002383868008e0bb6002382b58008e0ace002382b18008e0abe002382ad8008e001e002380018008e0b82002382ba8008e0a2a002382bc8008e00ee0023803c8008e00f6002382738008e09ca002382b98008e02c2002384ce8008e0dfa0023827f8008e1512002384748008e054a002381178008e1152002381438008e046a002381358008e0422002382ac8008e122a002380c88008e0e4e002384458008e0aba002382d18008e04f6002383a88008e140a002382b08008e0eb6002382b28008e004a002380118009e0ad2002782c38009e0072002783a480ac200170a090005c15dc001704eb0005c15bc0017070d0005c176c0017056b0005c159c001705630005c157c0017055b0005c000c001705c10005c13a4001704e50005c05dc001707ef0005c1f8c0017095d03ef4001e1412000782bb8001e09d6000782b78001e0e1a000782ed8001e0ad6000782b38001e0ac6000782af8001e044e000780078001e0006000782e08001e0aea0007828a8001e0af20007803b8001e00f2000782728001e09be0007826e8001e0426000782b98001e09b60007801b8001e12ba000780b08001e133a0007837e8001e11d2000781178001e0422000780138001e0052000780bb8001e112a000781ed8001e128e000781eb8001e122a000780c88001e0ab20007804b8001e0776000783a88001e0b3e000782ae8001e0ac2000782b28001e0ad2000782d88001e0ada000780038002e11e6000b852a8002e00a6000b807d8002e00be000b80398002e0e4a000b831b8002e102e000b84d78002e0bb2000b80378002e0b16000b80fe8002e0e16000b841d8002e0452000b82d98002e0b6a000b810f8002e034a095e8003c2824000f05770003c13ac000f056f0003c1c34000f05db0003c15ac000f05670003c158c000f055f0003c2574000f08950003c000c000f01610003c23a4000f01770003c0644000f059f0003c1704000f05750003c1454000f04e50003c2454000f03bb0003c251c000f05790003c01dc000f00790003c15cc000f000b0003c001c010703cf0041c20a401070a7f0041c01640107072501e8400a6141200298013800a600060029801b800a602c200298474800a604220029837e800a6045e0029827f800a6133a00298007800a60af2002982bb800a600ee0029803d800a60426002982ba800a600520083800e8020e0f26008383238020e012e0083801e8020e1422008383cb8020e03f6008380fe8020e0d0a008382fe8020e0f120083847f8020e0296008385408020e0a2e0083849a8184a00530a090014c009c005300030014c00dc005301610014c23a4005302110014c2674005305770014c13ac0053056f0014c1c34005305db0014c15ac005305670014c158c0053055f0014c003c005305790014c01dc0053007b0014c139c0053074d0014c1584005305650014c15a4005305b10014c282c0053059b0014c025c005300290041c061c010701890041c1b44010708a50041c036401070a110041c020c01bb000b006ec162c01bb0a7f02c240366141200d982bb8036609d600d9827380366000600d9801b8036602c200d9847480366005200d980c380366114a00d980c4803660ade00d98386803660bb600d982b5803660ace00d982b1803660abe00d9836880366133a00d983a6803660ac200d982b2803660ad200d982d8803660b3600d9804b803660e1e00d98394803660afa00d9801380366042200d9837e80366045e00d98007803660af200d9803b8036600f600d982708036609be00d9800a803660e8a00d9806c803760b0600dd840a8037603d600dd80618112a01b304df006cc137401b300db006cc2b040cb5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5790011c15dc004700770011c01ec004704e90011c13ac004704e50011c084c004705730011c008c004f00270014c1fbc005307e30014c09540053055b0014c157c005305630014c159c0053056b0014c176c0053070d0014c00a4006f05c3001bc1604006f01ab001bc1a34006f0863001bc216c006f0771001bc0844006f0187001bc0934006f0209001bc093c006f025d001bc038c006f00b1001bc04bc006f00e7001bc0124006f09ed02a2400a60aee00298274800a6004600298001800a609ca002982e0800a6004e002983f7800a60fc6002982ad800a60abe002982b1800a60ace002982b5800a60bb600298386800a6000e002983de800a604aa00298007800a60af20029803b800a609c6002982b9800a609b6002982ba800a6026200298014800de0ae200378438800de03d2003783f9800de0412003780af800de10b600378108800de030e00378126800de049e00378071800de01b600378024800de155208328014c15dc005304e90014c008c005300030014c001c005307bd0014c1394005305c10014c009c005307ef0014c0954005301310014c1f8c0053000f0014c15d4005305150014c15e40053007d0014c01dc0053007b0014c084c005305730014c00a4006f06ef001bc0644006f01ad001bc0824006f015f001bc013c0499002982bb800a609d200298011800a6000600298003800a60f7a00298272800a60b8200298013800a60fde0029812a800a60262002983f1800a60ab6) (ReplayFast.packedGroup 0 0x11c000c004700070011c1ef40047000f0011c1704004705750011c14540047))))
def a9 : List (Nat × Nat) := [(3,0x1c407e02640e203d), (5,0x7101fa0c105e02b413a099), (17,0x1c404c81c407a010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x738117801ce00ce00738449801ce0ab2007382ae801ce0ac2007382b2801ce0ad200738003801ce0f7a007382bc801ce00fa0073803b801ce00f200738275801ce0ae600738073801ce103600738024801ce0bb200738400801ce0b86007381c4801ce02460073807e801ce06fe00738386801ce105600738328801ce0bb6007382c5801ce043600738056801ce0e86007384ac8165200e3020d0038c15e400e305770038c15cc00e3032d0038c206c14890053800d8014e002e005380148014e001e005380018014e0b82005381028014e0af2005382bb8014e00fa0053803b8014e09d2005382718014e0ae60053826d8014e02be005384538014e0d16005381968014e0ab6005380978014e10360053806d8014e0202005383768014e0f16005384198014e030e005380bd8014e0252005381058014e0c1e00538112814da00370017000dc00a400370577000dc13a4003705d5000dc008c00370003000dc081400370579000dc01f400370077000dc01e400370573000dc042400370097000dc04bc0037001b0029c057c00a708a70029c0cb400a707cd0029c156c00a701010029c064400a70a970029c1bb400a700650029c039c00a7018b0029c14dc00a7020b0029c049c00a707b70029c08840c95001b80848006e002e001b80148006e0aee001b82748006e0baa001b80018006e000e001b83de8006e0b82001b82ba8006e0a2a001b82bc8006e00fa001b803b8006e00f2001b82728006e09c6001b826e8006e0bc6001b82b98006e11d2001b848a8006e0422001b80c88006e0676001b83e68006e0692001b80738006e028e001b80808006e0a6e001b80c58006e0246001b80948006e0416001b83218006e0a62001b80cf8006e03fe001b810a8006e12ee092e800bc001c002f0003000bc1704002f0575000bc1454002f0577000bc13a4002f04e5000bc014c002f0017000dc006c00e3015f0038c21cc00e308e90038c06440699001b82ea8006e0662001b83e68006e03d2085a800bc014c002f0007000bc000c002f05c1000bc15d4002f0515000bc0814002f0577000bc13a4002f04e5000bc084c002f0017000dc06b4003707f3000dc243c0d15001780298005e0052001780038005e0006001782ba8005e0a2a001782bb8005e09d2001782728005e030e0017800b8006e064a001b81b88006e02be0872800bc008c002f0067000bc001c002f0003000bc1704002f0205000bc15dc002f04e9000bc137c002f04dd000bc15e4002f0573000bc0124002f0017000dc057c0037068b000dc06a400370331000dc0cb400370097000dc076c00370131000dc036c00370185000dc238c00370229000dc08940c2d001780118005e00ce001782bb8005e09d2001784498005e0ab2001782ae8005e0ac2001780018005e000e001783de8005e0b82001782bc8005e00ee0017803c8005e09ca001782718005e09be0017826e8005e0426001782ba8005e0ae6001782a68005e10e2001781178005e0732001781c68005e0ae2001784558005e06620017806d8005e0e1a001780a38005e109e001784088005e0bb6001780ff8005e002e001b800d801c6021e007182b5801c60c0e007182e2801c6100e0071832b801c6110e007182c2801c6042a07fa8029c00a400a700230029c000c00a700070029c1ef400a7000f0029c170400a705750029c145400a705790029c15dc00a700770029c01e400a7007b0029c13a400a704e50029c15cc00a700530038c23a400e308710038c245400e302110038c064400e3038d0038c00ec00e3034d0038c0114006d005382bb8014e09d2005384498014e0ab2005382ae8014e0ac2005382b28014e0ad2005380118014e0006005380038014e0f7a005380078014e0b82005382bc8014e00ee0053803c8014e00f6005382b98014e0412005380258014e045e005380d48014e03d2005384868014e071a005382b88014e11560053804b8014e0e1a005382ed8014e0ad6005382b38014e0ac600538029801c6069a00718033801c6006e0071806d801c60072007182d1801c6157a00718105801c602f6007181128183a00a700230029c000c00a700070029c1ef400a705770029c13a400a702090029c012c00a701e90029c0e3400a700970029c06a400a7000f0029c15d400a705150029c15e400a700770029c01e400a7007b0029c2a5c00a703710029c019400a7001d0029c034400a70a110029c082c00a701fb04684012e0052004b80118012e0006004b80038012e0f7a004b80078012e0b82004b82ba8012e0a2a004b81028012e0af2004b82bb8012e00ee004b803c8012e00f6004b82738012e09d2004b82728012e09c6004b826e8012e0426004b82b98012e0356004b842d8012e0422004b80c38012e0076004b800e8012e01a2004b801b8012e0c8e004b826c8012e00d6004b80258014e009a0053806b8014e0692005381a38014e007a0053802e8014e021a0053804b8014e0262005383208014e0e26005383c88014e100e0053833c8014e0b4e0666801dc15dc007704e9001dc224c00770559001dc1bb400770369001dc168c0077036d001dc0cd4007702bd001dc156c00770563001dc222c00770567001dc164c0077056b001dc249400e10037802480342005300230014c000c005300070014c1ef40053000f0014c1704005305750014c1454005305790014c15dc0053007d0014c01dc005300790014c01ec005304e70014c13a4005304e50014c084c005305730014c07b4005307710014c1494005301ab0014c1a34005308630014c216c005302110014c061c005302090014c00a4006f0371001bc0d34006f0331001bc012401a100298108800a60baa00298014800de0f9a003780138035a005305d50014c00a4006f0329001bc0c94006f012f001bc039c006f0049001bc2004006f018b001bc1f6c006f02290319400a6004e002981b4800a6009200d08013c025c004f012f0013c02c4004f002b0013c1514004f02290013c031c004f061f0013c08540cc9) (ReplayFast.packedGroup 3 0x5382728014e0426005382a68014e122a005381178014e0076005380738014e06e60792800dc005c00370029000dc008c00370003000dc170400370575000dc145400370579000dc15dc0037007d000dc01dc003704e9000dc1394003704e3000dc137c003704dd000dc084c00370573000dc006c00a700670029c014c00e3054d0038c245400e3022f0038c01c400e700730041c0db4010700db0041c04040107078b0041c04a40107010f0041c19bc010705530041c196c0107021b0041c0d9c010701fb0041c213412b1007382bb801ce09d200738001801ce004600738014801ce002e0073800d801ce00a6007382e0801ce0aea0073828a801ce09ca0073848a801ce00e200738109801ce0a9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d0038c01dc00e3007b0038c13ac00e304dd0038c15d400e305730038c02c400e3002b0038c013c00e305450038c01ac00e305c30038c015c00e3011f0038c1ad400e3083f03284014e0046005380338014e041a0053800d8014e002e005380148014e0006005380038014e0f7a005382e08014e0aea0053828a8014e0aee005382bc8014e00f2) (ReplayFast.packedGroup 0 0x38c08bc00e300230038c019c00e3000f0038c000c00e305790038c15dc00e3))))
def a10 : List (Nat × Nat) := [(11,0x71015a09c04c81f80e203d), (13,0x71015a09c04c81c407a01e), (19,0x2000f907a02e00fe07a038818407c02000f806802c011), (20,0x7101f20ad04e02640e203d), (27,0xf806e03001780a805202000f806802c011), (29,0x7101f00e005702a013807101e80b803e011), (37,0x1c408002b413809903880f404001f), (41,0xe202b414009c04c81c407a029), (56,0x1abc38810104c81fc0e206101e80a404001f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2381a28008e0b12002380808008e0092002382d78008e13820778800bc2824002f0007000bc003c002f0003000bc1704002f0575000bc1454002f0579000bc15dc002f0077000bc01e4002f007b000bc139c002f04eb000bc1394002f0573000bc2574002f0161000bc2674002f0a89000bc233c002f08e9000bc0844002f00170011c117c004703d90011c0aac004704bb0011c2454004701910011c0114004704890011c00dc0841001785048005e00060017837e8005e045e001780b08005e119e001785448005e133a001784ae8005e000e001780078005e0af2001782bb8005e00fa0017803b8005e00f6001782738005e09ca001781098005e0aea001782b98005e0016001784388005e03da001781418005e08a6001781d98005e08c20017822e8005e008a004e8003c2824000f00030003c1704000f05750003c1454000f05770003c1394000f02130003c178c000f05790003c001c002f0023000bc0804002f00170039c058400e706fd0039c13fc00e708ed0039c002c00e708710039c00a400e708eb0039c01c400e705bf0039c144400e7091f0039c078c00e701e70039c052c00e708bf0039c260c00e707890039c1a1400e7019f0039c13dc00e70171048e401c602c200718475801c60dfa007180f6801c60b82007182ba801c60a2a007182f1801c600e200738342801ce003e0073809c801ce09f200738302801ce0d0200738291801ce02e20073835f8067a00e30a090038c15e400e308ed0038c058400e305750038c052400e3014b0038c247c00e301bf0038c1a1c00e307890038c054400e304fb048e400a61412002980b0800a611d2002982bc800a611da0029827f800a60dfa002982e0800a60aea0029828a800a60bc6002984f2800a603ce002980df800a60a220029848f800a602ea002980a5800a6117e019e800bc000c002f0007000bc1ef4002f0575000bc1454002f0205000bc15e4002f0577000bc01f4002f0077000bc139c002f04e9000bc13ac002f04e5000bc138c002f04dd000bc15cc002f0893000bc005c005306f10014c1684005303570014c157c005305630014c159c0053056b0014c176c0053070d0014c00a400e303230038c229c00e3068d0038c21cc00e308e90038c170c00e303610038c084400e301010038c01c400e701890039c0d3c00e700e70039c14dc00e701270039c04a400e70a190039c14c400e703510039c085400e701370317401c6002e007182bb801c609d200718273801c60aea0071828a801c6000e00718272801c60de200718001801c6040a00718014801c6114e00718191801c610e6007181b0801c60ae600718275801c61126007182d0801c60abe007182b1801c60ace007182b5801c60bb600718386801c60af200718346801c60b8600718080801c60f7a007181ab801c6007600718011801c604020071803e801c600ee00718271801c611d600718369801c601b6007183c5801c6025200718337801c60aa60071810d801c606aa007180a181a3a005300170014c000c005300070014c1ef4005305770014c13a4005304e70014c0d5c0053003b0014c224c005305a10014c157c005305630014c159c0053056b0014c0aec005303330014c1bc40053088b0014c164c005309250014c008c0053000f0014c1704005305750014c1454005305790014c01f4005300770014c01ec005304eb0014c1394005302130014c15cc005300450014c006c005300290038c06ac00e306d30038c084400e3004b0038c0d7400e307710038c149400e3002701b04012e01b60aaa801dc15dc007704e9001dc224c007704e7001dc16840077055f001dc158c00770567001dc15ac007705db001dc1c340077012f001dc2a6406c100298504800a6000600298003800a60f7a002982bb800a609d200298273800a6002e002981ab800a6004600298022800a61126002982d0800a60abe002982b1800a60ace002982b5800a60bb600298386800a6057600298199800a60de200298445800a60b2600298492800a6012e002981ad800a60af600298007800a60b82002982ba800a60a2a002982bc800a600fa0029803b800a600f20029803d800a609d600298272800a609ba00298109800a60ae60029800d800a6035600298489800a60422002981a7800a6003a00298068800a60c8e00298035800a600ba00298086800a6022e0029808d800a6005600298500800a606a6002984b980d8200370893000dc16840037055f000dc158c00370567000dc15ac003705db000dc1c34003701e9000dc170c0037004f01b04005e0046001780018005e000e001783de8005e001e001782e08005e0af2001782bb8005e00fa0017803b8005e00f6001782738005e09d2001782728005e0426001782ba8005e0ae6001780148005e002e001b800d800ee0076004b8025801c611d2007182a6801c603220071806b801c6045e007181a4801c6008a004e8025c00ec0097001b0025c005c009700290025c008c009700030025c001c009707bd0025c003c009705790025c15dc0097007d0025c01dc0097007b0025c13a4009705730025c08240097004b0038c08bc00e301a90038c01c400e700650039c01cc0107004f0041c0d0c01070a9701b4401ce06920073854b80db200e305790038c15dc00e3007d0038c01dc00e300790038c01ec00e304e90038c15d400e305730038c014c00e3002b0038c013c00e3006b0038c0d2400e300d10038c2a5c06d9005381a18014e0f260053854b80da20077001b001dc005c00770029001dc15dc007704e9001dc224c00770559001dc157400770561001dc159400770569001dc008c00770003001dc001c007707bd001dc003c007705c1001dc15e40077007d001dc01dc00770079001dc01ec007704e3001dc15cc007704db001dc083400770067001dc014c00770209001dc012c00770037001dc08bc007701a9001dc00ec00e3017b0038c01c400e703890039c036c00e701010039c20cc00e705ad0039c082c00e700b50039c171c0705) (ReplayFast.packedGroup 3 0x8382e08020e0aea0083828a8020e0af20083803e8020e00ee0083803d8020e09d6008382728020e0426008382b98020e1526008383f98020e045e008382e18020e009e03948039c0d1400e702570039c29a400e7003701b54008e1412002382bb8008e09d20023800b8008e1126002382ac8008e0aba002382b08008e0aca002382b48008e0b62002380038008e001e002380018008e0b82002382ba8008e0a2a002382bc8008e00fa0023803b8008e09ce002382758008e09ca0023826e8008e0426002382b98008e09b6002384678008e11d2002382a68008e06b2002381c78008e0726002385168008e0422002381178008e122a002380c88008e0af6002384388008e0b86002382b88008e06d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1af0041c059c010702090041c003c010705790041c15dc010700770041c01e40107007b0041c13a4010705730041c020c014301870050c064400e5008380038020e0aee008382748020e002e008384498020e0ab2008382ae8020e0ac2008382b28020e0ad2008385168020e0006008380118020e02be008380d78020e0412008380d88020e001e) (ReplayFast.packedGroup 0 0x41c001c010700170041c000c010700230041c057c0107))))
def a11 : List (Nat × Nat) := [(3,0xe202640e203d), (11,0xe2027413203d), (13,0x10107e830415809c04001f00f406101f00dc05802000f8070034016), (17,0xe2028013203d), (20,0x7101fa0c105e02a413a099), (29,0x71015809c04081c40c203d), (37,0x358955038808003c81c40c203d01800a403e011), (41,0x7101c00b004e02000e206001800a003e01c), (56,0x3880fe07e83041580a80528274132090), (57,0x1e00ae054027012007001f00dc05402000f8070034016), (65,0x3880fd07802b413203d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f82ae801fe0ac2007f82b2801fe0ad2007f82d8801fe0e52007f8179801fe0fce007f84d0801fe08a6007f80168003a00c3023f0030c0a1400c302890030c0a0400c3002d00074013e0006004f82bb8013e09ce004f82718013e0ae6004f80338013e009e006181788018608b60061822b8018600120061806d801861176078a8027c019c009f00030027c15e4009f05770027c01f4009f00770027c01ec009f04e70027c1384009f04df0027c1374009f05750027c15cc009f004f0030c0bec00c302f70030c003c00c300f50030c040400c3006904ec4013e00ce004f80168013e0012004f85138013e007e004f802a8013e0a8a004f832d8013e0162004f806d81192000f0a090003c15d4000f05130003c000c000f05790003c15dc000f007d0003c01dc000f00790003c01ec000f04e70003c13a4000f05730003c233c000f02090003c001c009f05ef0027c25c4009f069f0027c2644009f09510027c0844009f01450027c0654009f00230027c013c00c30061003fc01fc010701650041c0bc4010702810041c10b40107002d001b401fe0de2007f83e7801fe0fc6007f81a7801fe005a00368030c013c00c305770030c139c00c305750030c144c00c300070030c1a7c00c301950030c1bc400c308cf0030c13a400c3093f0030c168400c3055f0030c158c00c305670030c15ac00c307470030c059400c307bb03e84013e1412004f82b98013e0aee004f82748013e09ce004f82bc8013e00f6004f803b8013e00fa004f80018013e119e004f80038013e12e2004f84c88013e12a2004f82ba8013e0a26004f834f8013e032a004f80118013e0de2004f80a28013e0422004f82f78013e0412004f81138013e00f2004f82758013e09c6004f810e8013e009e0061845380186127e006182d0801860abe00618376801860ac600618024801860ace006182b580186142a006185588018612c600618080801861382006184eb8018610a20061808881762009f05770027c139c009f06f10027c000c009f05790027c01f4009f00770027c01e4009f007b0027c15d4009f05730027c013c00c300690030c00b400c307dd0030c0bec00c302f70030c0bbc00c300f50030c007400c3012303224013e009e0061800780186050a0061801b810c2009f02890027c00dc0869002381048008e0672002383698008e07ea002381f88008e02ca002380ae8008e14960023849f8008e07da000f80968013a000f08cf0003c0824000f05750003c144c000f05c10003c000c000f05790003c15dc000f007d0003c01dc000f007b0003c139c000f04e90003c13ac000f04e50003c084c000f05730003c15bc000f070d0003c176c000f056b0003c159c000f05630003c157c000f00070007c0d7c001f05a10007c0594001f015d0007c292c001f093f0007c1164001f000f0011c1b44004701970011c2a4c0047080d0011c08bc004701f30011c119c0047004f02314003e0aee000f82738003e000e000f83718003e0aba000f82b08003e0aca000f82758003e119e000f82748003e06be000f80b28003e08b2000f82b78003e0e1a000f82ed8003e0ad6000f82b38003e0ac6000f82af8003e0b42000f849f8003e02c6000f84548003e0ae6000f80ae8003e0006000f85258003e05f2000f84528003e0412000f82bc8003e00ee000f803d8003e09c2000f826f8003e09ba000f80048003e144e000f801f8003e00aa000f835e8003e100a000f84798003e03f2000f82ca8003e132604328003c2824000f05770003c13ac000f056f0003c1c34000f05db0003c15ac000f05670003c158c000f055f0003c156c000f08cf0003c0824000f05750003c144c000f05c10003c000c000f05790003c01f4000f00770003c01ec000f04e90003c1394000f04e30003c1384000f04dd0003c15cc000f06a10003c262c000f07f10003c2584000f07570003c0654000f022f0003c07dc000f090b0003c001c001f05eb0007c005c001f000f0011c1f7c004707dd0011c0ad4004702b10011c0a940047002d00274005e0756001782128005e0836001782148005e05d6001780168013a001f02090007c000c001f05790007c15dc001f00770007c13ac001f04e10007c1374001f05730007c003c002f031b000bc0f74002f04c1000bc1234002f04cd000bc0024002f002d000bc0074002f00b104374003e0412000f80018003e0aee000f82758003e0ae6000f80078005e120a001781eb8005e090a001782628005e020209c68007c0824001f00030007c15e4001f05770007c01dc001f00790007c01ec001f04eb0007c15cc001f0a250007c0184001f000f000bc0c7c002f03e1000bc00b4006d000f82b98003e0092000f80308003e0aee000f82758003e0ade000f83868003e0bb6000f82b58003e0ace000f82b18003e0abe000f82ad8003e0af2000f803e8003e00ee000f803c8003e09d2000f82718003e0202000f80078005e13ae001784538005e01ea0017800e8005e024606448007c15cc001f00490007c0184001f05790007c15dc001f007d0007c01dc001f04eb0007c137c001f01290007c043c001f01110007c03d4001f08f30007c1e64001f094703a24001e0ade000783868001e0bb6000782b58001e0ace000782b18001e0abe000782ad8001e0f9e000781c58001e0fc6000781cd8001e0696000781cb8001e014a000780048001e0c7a000780858202a000705790001c15dc000700770001c01e40007007b0001c139c000704e90001c13ac000705730001c000c000f000f0003c001c002f00170011c008c00ff0209003fc057c00ff0167003fc06bc00ff0083003fc0e4c00ff007f0050c0d7c0143025b0050c262c0143036f0050c0d2c01430061001b4020e1412008380038020e002e008380018020e0046008380af8020e035e008380b38020e0412008380d88020e0aee008382738020e09d2008380418028604a200a181ac802860bde00a184a88028602aa035c8041c000c010705750041c1454010700830050c06540d3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x591006cc01a401b3006d006cc2494019100b58004802d60cfa00b5801f8289a01430a090050c019c014305770050c139c014306e30050c1574014305610050c1594014305690050c16c4014304cf0050c000c014305790050c01ec014304eb0050c1384014304df0050c1374014305730050c11640143094d0050c0bc4014301ed0050c1494014300090050c1b2401430a270050c00fc014300550050c1be4014308090050c20640143065b0050c1b3c014304450050c0884014305970050c06d40d11004f80018013e0af2004f82bb8013e00fa004f803b8013e00f6004f82738013e0ae6004f80308013e00fe004f802780286010600a1822d80286025604568041c04bc010701310232401fe0dc6) (ReplayFast.packedGroup 2 0x6cc019c01b30577006cc139c01b306f1006cc15d401b30513006cc000c01b30579006cc01f401b30077006cc01ec01b304eb006cc138401b304df006cc137401b30573006cc02c401b300b5006cc0be401b302d9006cc0adc01b301ed006cc149401b3088b006cc009c01b3))))
def a12 : List (Nat × Nat) := [(1,0x71013203d), (3,0xe203c418203d), (7,0xfe07a03c818407c037010007c034016), (11,0x3f81f80f807002a013c09804001f00f403e01b80a004001a), (17,0x1fc0f806082b01500a104c01e807c03701600a003801a), (39,0x7101fc0f8078038015809001e80a404001f), (48,0x1fc0f807002b013009003d00f806e02c010007c034010), (63,0x1fc0f8078038015809803d01c007c037016008003e01a), (65,0x3f81f00ac04081c40c202c), (80,0x3880fe07c83801820ac04e81c40c003d014808003e011), (90,0x17807c03801b80a404001f00d0064028011), (108,0xe203e41820ac03f81c40c203d014808003e011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8030050c283c0143003f0050c042c0143021b0050c191c0143001d0050c10cc014304310050c07a4014301db0050c04c4014309d70050c08a40c15008383718020e0aba008382b08020e0aca008382b48020e0b62008383948020e05e6008384d08020e085e008380168020e014a0083800e8020e10060083801f8191a00ff0209003fc000c00ff0207003fc28dc00ff0163003fc006400ff0577003fc139c00ff06e3003fc157400ff0561003fc159400ff0569003fc16c400ff0729003fc001c00ff0579003fc01f400ff0077003fc01ec00ff04eb003fc138400ff04dd003fc15cc00ff0083003fc0bcc00ff045f003fc1f9c00ff007f0050c0fbc0143002d0050c02c4014301ed0050c149401430a0f0050c0854014300a30050c1a8c088d008381048020e0006008381038020e146e008380b18020e0032008380278020e0aee008382bc8020e00f2008382738020e010600a1844e8028605f600a1816e802860b4200a1809780286015600a183768028600ca00a1807380dca010702090041c000c010702070041c28dc010701630041c00640107004f0041c001c010705790041c15dc0107007d0041c01dc010700790041c01ec010704e70041c13a4010704e30041c1384010705750041c15cc0107002d0041c0284010700230041c020c01b300ab006cc036401bb000f006ec029401bb0435006ec1d7c01bb09eb006ec01ac01a100d982bb8036609ce00d98041803660af200d9803c8036608ca00d982188036600ca00d9807380dca01570189054b402860ae600a18016802860aee00a18273802860dc600a182ae802860ac200a182b2802860ad200a182d8802860e5200a182bc8028600ee00a1803d8028609d600a182708028609ba00a1811580286015600a1850780286014200d9810a80366014600d9811780366025e00d982248036607ea00d983f6803660a4a06a28055c15cc0157002d0055c15dc015704e70055c1b8c0157055d0055c1584015705650055c15a4015705790055c01dc0157007b0055c1384015700b10055c02ac01b303f5006cc15c401b3090d006cc1c3401b30189006cc20bc01b30435006cc00fc01b3001d0323402860ae600a1801680286012e00a182ba802860a2600a182e0802860af200a182bb8028600ee00a1803d8028609ce00a182758028609ca00a182708028609ba00a18109802860cfa00a1850780286007e00a1802e80286018e00a1807c80286023e00a1810a802860f0200a182a080286043200a1803080286114a00a182338028607e600a182fb8028613ee00a182198028603120a968030c07b400c305250030c1a2400c301ab0030c18b400c302210030c084400c3022304c34013e0aee004f82738013e0de2004f80038013e0b82004f80018013e0af2004f803e8013e00ee004f803d8013e09d6004f82728013e0426004f82b98013e0506004f84548013e0462004f81438013e047e004f81378013e0502004f81328013e0b42004f84458013e0abe004f85028013e0ac6004f82b38013e0ad6004f80278018605120061803080286016200a180978028613be00a180f6802860ca200a184898028601ce06ec8027c2824009f05770027c139c009f08a90027c1684009f055f0027c158c009f05670027c15ac009f05db0027c1c34009f05730027c000c009f023f0027c00b4009f04eb0027c0a1c009f00070027c0a0c009f05c10027c15e4009f00770027c01ec009f04e30027c1384009f04dd0027c26ac009f01e90027c076c009f0a990027c0a14009f00a50027c283c009f09eb0027c086c009f0229030540066141200198003800660006001982bb8006609ce001982718006609c20019826e800660ae60019800c8013e1356004f802780286050600a1811f80286050a00a1814080286014a00a1806d80286026200a1840180286021606568027c2824009f09ab0027c001c009f00030027c15dc009f04e70027c1384009f04df0027c1374009f05730027c013c014304530050c0bc4014304570050c019c014300090050c036c01430a270050c01540cb5004f85048013e1356004f82bb8013e09ce004f83788013e000e004f80018013e009e00a1844e8028605b200a1817b80286056e00a18179802860b4200a1844580286026200a18033802860abe00a182c8802860ac600a18492802860ace00a18025815aa009f0a090027c26ac009f00070027c15e4009f05770027c01dc009f007b0027c139c009f04eb0027c1384009f04df0027c1374009f05730027c0024009f00b50027c289c009f021b0027c02bc009f00550027c23cc009f004f0050c019c0143065b0050c036c014304630050c10c4014304510050c073c0d21004f822f8013e089e004f82178013e039e0690800cc15dc003304e7000cc1b8c0033055d000cc158400330565000cc15a4003305b1000cc1ca400330007000cc000c00330579000cc01dc0033007b000cc1384003304dd000cc15cc003300190027c0bcc009f07e70027c114c009f02830027c02c401690019800380066009e001982ba800660a2600198001800660af2001982bb8006600fa0019803b8006600f6001982738006609d6001982708006609ba001982b980066003200a1814380286047e00a1814480286050200a180f6802860a4a00a1801680286016200a18097802860b5a00a1850780286045200a1810a8187a00330a09000cc001c0033004f000cc08ac0033020d000cc15dc003304e7000cc1b8c0033055d000cc158400330565000cc15a4003305b1000cc1ca4003305c1000cc000c00330579000cc01dc003304eb000cc1384003304dd000cc15cc00330067000cc028400330097000cc0364003307ed000cc250c00330571000cc2434003302fb000cc07b4003309ff000cc1c3400330625000cc00b400330009000cc153c00330637000cc176c00330a27000cc277400330019006ec005401bb072b006ec015401bb0595006ec208401bb05c5006ec162c01bb020b006ec1ed401bb0699006ec068c1291) (ReplayFast.packedGroup 3 0x111029840286141200a182b98028609c200a182bb8028609ce00a182bc8028600f600a1803b80286000600a1800380286135600a18041802860dc600a182ae802860ac200a182b2802860ad200a182d8802860b8200a1803c8028609d600a182ba80286005a00a180508028e014a00a382c08028e08c600a382188028e141600a380f48028e00ca00a3800e8028e01a200a383238028e009a00a3802e8028e0f2200a383218028e0bba00a380748028e043e00a382288028e124e00a384948028e037e085e8050c2824014305730050c00b4014304e10050c15dc014304e70050c15e40143007b0050c01dc014300030050c001c014309ab0050c020c014305c10050c13ac014304e30050c13740143))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5770041c01dc010700790041c01ec010704e70041c138c010704e10041c1374010705750041c15cc010700830050c02840147089d0051c0bd4014702f70051c0bbc014705a10051c15ec0147001d0051c157c014705630051c159c0147056b0051c004c014706470051c1c0c014706c50051c01a40147006d0051c1c24014709070051c026c0147) (ReplayFast.packedGroup 0 0x41c2824010709ab0041c001c010700030041c15e40107))))
def a13 : List (Nat × Nat) := [(12,0x3880e006082b013a09001e80a404001f), (39,0x3880e006082b012003d014008003e010), (48,0x5c01fa0f906e03601820be05e02ec1700800388184080011), (63,0x1c407f03801820ac050818407a01f), (65,0x7101fe0c105702b013a06101e808003e011), (85,0xe2030415e0a9)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc982ba803260ae600c98064803e601da00f9826b803e600da00f98492803e6030a00f982e1803e60e1a00f9838a803e60bb600f9850e803e60ad605668076c02c401db022f0076c003c01db05450076c170c01db00570076c047c01db06b50076c20fc0ca100c981178032601e200c98058803260af200c982bb8032600fa00c9803b8032600f600c982758032609be00c9826e803260aea00c982b98032601da00c982e180326019200f98036803e60a8a00f9802b803e6023e00f9835a803e6107e06508078c15e401e305770078c01f401e300770078c01ec01e305750078c15cc01e300690078c01ac005500ed82bc803b60aee00ed803e803b600ee00ed803d803b609be00ed826e803b60aea00ed82b9803b6020200ed8007803b600d200c88071c170401c705750071c144c01c702130071c2a4c01c7022f0071c000c01c7089d0071c156401c7055d0071c158401c705650071c15a401c705710071c0c5c01c702ed0071c092c01c708970071c243401c7070d0071c025c01c700db0071c00e401c70abd0071c082c01c7022503074028e000600a3844e8028e0ab200a382ae8028e0ac200a382b28028e0ad200a381038028e00e600a3851b8028e02c600a380278028e041200a380038028e0aea00a382898028e0af200a382bb8028e00ee00a3803c8028e00f600a382b98028e14c600a3806c8028e01ba00a380518038e03da00e385208038e013e00e3818b8038e05da00e381258038e112e00e381838038e061600e3800e80fa2013f00a1004f40376000600dd844e803760ab200dd82ae803760ac200dd82b2803760ad200dd82d8803760e5200dd82b6803760aee00dd82bc8037600f200dd8275803760fda00dd818280376120a00dd812480376107600dd809780dca01b30a63006cc227401b30559006cc157401b30561006cc159401b30569006cc16c401b30729006cc1f9c01b30311006cc0c0401b302e5006cc091401b300b1006cc012401b3001d006cc193401b3005d03224028e000600a3844e8028e0ab200a382ae8028e0ac200a382b28028e0ad200a382d88028e0e5200a382bc8028e0aee00a3803b8028e00f200a3803d8028e0aea00a382b98028e014600d982b880366062e00d9817680366049600d9844b80366060e00d9838680366009200d9801b80366003a00d982ed8036600da00d981f480366030a00d982c580366135200d98292821b2014700030051c15e4014705770051c01f4014700770051c01e40147007b0051c15cc014700a10051c027c014705250051c21b4014700a3006cc039c01b300d9006ec08f401bb0243006ec176401bb00b1006ec04bc01bb012303284036601ce00d9800e803660c8600d9802e8036600b200d983808036605c600d983eb80366061200d9804981c92014700a10051c027c014700030051c15e4014705770051c01f4014700770051c01ec014704df0051c1374014705750051c15cc0147089b0051c0bfc014702df0051c0904014700270051c01a40147006d006440286000600a182bc802860aee00a1803e8028600ee00a1803d8028609be00a1826e802860aea00a182b980286020200a180508028e113600a3817f8028e05be00a381208028e019200a380348003a0143012b0050c000c014305770050c15e4014300790050c15cc014307930050c206c014300e70050c0dcc0479009f80018027e0aee009f82bc8027e00f2009f81818027e0626009f81238027e01ce009f809780dca00e70a090039c013c00e702090039c001c00e705750039c144c00e705c10039c000c00e705770039c13a400e704eb0039c139400e705790039c15cc00e707b30039c059400e706730039c05a400e706310039c084400e70073004fc0b4c013f02d5004fc0b24013f02cd004fc0b3c013f0945004fc206c05a100738504801ce0af2007382bb801ce00fa0073803b801ce00f20073803d801ce09d200738275801ce09c600738270801ce0ae600738016801ce00e6009f80418027e0ac6009f82b38027e0ad6009f82ed8027e0e1a009f82b78027e0ae2009f84a28027e00fe009f82c08027e1006009f80958027e0216080a8041c224c010705590041c157c010705a30041c1d440107055b0041c03440fc5007f8016801fe0bb6007f8386801fe0b02007f82b8801fe013e007f8095801fe0202007f83b5816b2009f0a090027c0824009f00070027c000c009f05790027c15dc009f007d0027c01dc009f007b0027c139c009f04e90027c13ac009f04e30027c1384009f05730027c1bc4009f004f003fc059400ff0893003fc1f3c00ff035f003fc0d6400ff05a1003fc00b400ff0945003fc157c00ff035d003fc158c00ff0567003fc15ac00ff05db003fc233400ff070d003fc15c400ff012b003fc040400ff09eb003fc16b400ff00b3042c4013e1412004f82bb8013e09ce004f83718013e0aba004f82b08013e0aca004f82b48013e0b62004f81048013e040e004f80038013e0b82004f80018013e0af2004f803b8013e00f2004f803d8013e09d6004f82708013e0aea004f82b98013e146e004f80b18013e0032004f8027801fe00fe008382298020e08b2008381f68020e05e20083849b8020e0b36008383a38020e08aa008380558020e09a2008382bd8020e085a008380328020e0f260083800e8020e045e0083835d8020e007e0083802e8020e1186008384018020e0c86008382228020e042a008380738020e01d2008380778020e0b760083822d8020e089a0083808d8020e124e008384948020e0b16008382818235200ff0a09003fc082400ff0003003fc081c00ff0a37003fc058c00ff0019003fc013c00ff05c1003fc15e400ff0577003fc01dc00ff007b003fc139c00ff04eb003fc139400ff04e1003fc137400ff0573003fc01fc010709ab0041c020c014300ab0050c0fcc014306d30050c0b74014303f10050c07a401430a9b0050c292c014300a50050c056401430a0f0050c217c01430a7b0050c086c014305290050c223c13c5) (ReplayFast.packedGroup 3 0xc98275803260ae600c98064803e6062a00f98171803e60e8e00f983eb803e603da00f98520803e60b1600f98189803e6012600f98080803e601b600f98082803e6157a00f98105803e6044a060e8064c08bc019300030064c22740193004f0064c0824019305790064c15dc0193007d0064c01dc019304eb0064c15cc019300b10064c025c019300c9007cc167c01f302eb007cc157c01f301ed007cc290401f30563007cc0ba401f302e1007cc159c01f300f5007cc15ac01f3012504fd40326041200c981178032601e200c9800180326113a00c982ac803260aba00c982b0803260aca00c982b4803260af200c982bb8032600fa00c9803b8032600f600c982748032609d600c982728032609ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5770064c13ac019305730064c038c019300c9007cc092401f3023d007cc090c01f301ed007cc03c401f30247007cc0404020900c982e0803260aea00c9828980326042600c9802780326030e00c9854980326045e00c982bc8032602f600c9800180326113a00c982ac803260aba00c982b0803260aca00c9810380326146e00c98104803260aee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5750064c144c019302130064c013c019300a30064c061c01930a930064c08bc019305790064c05ec019300030064c081c019300730064c28dc019301630064c08240193) (ReplayFast.packedGroup 0 0x64c17040193))))))
def a14 : List (Nat × Nat) := [(39,0x3880c1056028407a01f), (57,0x7101fc0e1060828407a01f), (63,0x35883f81f007a038816407c037010007c034019), (65,0xc6c0ae054027012003e01b80c005402000f8070034016), (79,0x1c407c038015c0a804801fc0e203d018008003e018), (80,0x1c407002b815009003f81e40e203d018008003e018), (81,0x1c407f030415c0a805080f403e018), (100,0x3880fe06082a014207101e80c003e018), (108,0x3f81e00e005702a013009003800f806e02a010007c034018), (110,0xe203f81f80e005702400e203d018008003e018), (118,0xd5e10106081fc0f807a038818407c03801b80c0052026010007c034016), (120,0xe202000fe06101e809c04001f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe50087c2754053d010982e180426045e010982708042609ba0109807e804260a8e0109807d810a201fb04e1007ec137c01fb04dd007ec002401fb0067007ec289c01fb0055032d403ee005a00fb8058803ee005600fb805a803ee0cfa00fb8370803ee023e00fb82ae803ee0ca200fb82b0803ee148e00fb82b48159201f30421007cc0aac01f304cb007cc12ec01f300b1005a402a6141200a9800a802a6000600a98103802a600e600a9851b802a602c600a98027802a6041200a98003802a60aea00a98289802a60b8200a982bc802a60aee00a9803b802a600f600a98275802a609ca00a98270802a609ba00a982b9802a610b600a980c8802a60a0a00a98055802a60ff200a98054803e601f200fb82e1803ee145a00fb82b4803ee0aca00fb82b0803ee0aba00fb836c803ee0ab200fb8454803ee003a00fb835d803ee007e00fb8461803ee144e00fb836b803ee03f600fb834b803ee14b600fb84d2803ee12ca00fb80e2803ee115a0626807cc013c01f30073007cc000c01f30207007cc28dc01f30163007cc005401f300a9007cc03e401f70577007dc139401f705c1007dc216c01f7022f007dc082401f70007007dc15cc01f7022b007dc029401f70627007dc038c01f702210051403e60aee00f98272803e60b8200f9842d803e6045e00f98055803e6000e00f982bc803e600ee00f9803d803e609d600f98271803e60ae600f98240803e6097600f98150803e6097a00f980f6803e6014600f9800e803e6097200f98110803e60d7600f9808681e2a015305770054c1394015305c10054c013c0153085b0054c08bc015300ab0054c15cc015300150054c00b4015300030054c081c015300730054c28dc015301630054c0824015300070054c15d4015305130054c15e4015300770054c138c015304e10054c1374015304db0054c02a401f3022b007cc189c01f300a3007cc088401f300e3007cc029401f300f9007dc040401f7078b007dc20cc01f7010b007dc082c01f70a27007dc07ec11a100f98243803e6054e00f9803281e4a01c704e30071c138401c704dd0071c200c01c7010b032b402a6015600a98027802a6032200a982bb802a609ca00a982e0802a610b600a982b9802a6002a00a98016802a6000600a98103802a600e600a9851b802a602c600a98104802a60aea00a98289802a60af200a9803b802a600f200a9803d802a609d600a98270802a6019200a980548038e121a00e382b48038e0aca00e382b08038e0aba00e3836c8038e0ab200e384548038e012e00e380328038e106200e380688038e03f60a848064c08bc0193053d0064c1e4c019300650064c0a94019301ed0151402a6141200a98027802a60af200a98001802a6040e00a98039802a6146e00a980c8802a60a0a00a983fc802a60aee00a98272802a60b8200a9842d802a6045e00a98055802a6002a00a98104802a60aea00a98289802a600fa00a9803b802a600f600a98275802a609c200a9826e802a60ae600a98058802a60cfa00a9801f802a6023e00a98513802a60ca200a980fd802a601ce00a98468802a60d3600a98512802a602da00a983c2802a6027e091c800ac000c002b0207000ac01cc002b0a37000ac058c002b004f000ac1704002b0577000ac15e4002b0079000ac13a4002b04eb000ac1394002b089d000ac1564002b055d000ac1584002b0565000ac15a4002b05b1000ac00540153085b0054c0644015300ab0054c08bc015300e30054c02a4019305c30064c24340193070d0064c1c54019305db0064c166c0193056b0064c02c4019305670064c158c01930a1d0064c168c0193074f0064c039c0193001d0064c01940ef500a982bb802a609ca00a982e0802a6009e00a9800a802a610b600a98071802a6045e00a98055802a6000600a9844e802a60ab200a982ae802a60ac200a982b2802a60ad200a982e9802a6040e00a98039802a6146e00a980b1802a6041200a98003802a60af200a9803e802a600ee00a9803c802a600f600a98271802a60ae600a98115802a60c4e00a98520802a6014600a98110802a6019200a982b8802a6062e00a98125802a6112e00a98183802a6061600a98386802a600ca00a9804b802a6003a00a984fa802a6023600a98381802a60d8a00a98382802a6113200a9805481982019301010064c1e2c019301290064c03d4019306690064c039c05fd00a385048028e0a0a00a380c88028e0af200a382ba8028e0f6e00a3850d8028e02de00a3809f81e12002b0003000ac2274002b0207000ac01cc002b0a37000ac058c002b004f000ac15d4002b0513000ac1704002b0577000ac13a4002b04eb000ac1394002b0213000ac028c002b0187000ac2a4c002b00e3000ac0324002b002f000ac170c002b00f9000ac00540ae100f98121803e600ce02e28017c1564005f055d0017c1584005f05650017c15a4005f070d0017c1c54005f05db0017c15ac005f05670017c158c005f0a1d0017c157c005f074f0017c019c0b3d00158504800560b82001582ba800560a260015810980056009e0015805180056030e001585498005601c6001582bc8005602f60015800180056040e0015803980056146e001580b180056041200158003800560aee0015803e8005600ee0015803d800560ae600158115800560202001580078005601ea0015831380056005e0015808f8005602520015838080056077a001580ff8005601b60015830880056047a0015849e8005602e6001580b880056002a00f983c2803e6027a05868071c08bc01c700030071c227401c705590071c157401c705610071c159401c705690071c16c401c707290071c081c01c700730071c28dc01c701630071c013c01c702090071c001c01c705790071c15dc01c7007d0071c01dc01c704eb0071c138c01c705730071c0c6401c707730071c237c01c70a2d0071c1f9c01c703110071c091401c70a410071c162c01c705c30071c02c401c700910071c03d401c708d90071c049401c707050071c029c0a81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10f820f8043e0992010f825c8043e0552010f8058802d2018f05c30063c08bc018f04e10063c1374018f00a70063c03f4018f05470063c03ec084d00a780168029e0e9e00a781598029e054600a7814e8029e0aae00a783ca8029e016200a780478029e0cfa00a785118029e018e00a7844c8029e014e08688084c08bc021300a90084c0054021300030084c081c021300730084c28dc021301630084c013c021302090084c001c021305790084c15dc0213007d0084c01dc0213007b0084c13ac021304e10084c137c021304dd0084c15cc021300f90084c0424021f02b50087c0a94021f027b0087c02c4021f00f10087c19f4021f00570087c047c021f065d0087c1944021f0a670087c0894021f) (ReplayFast.packedGroup 2 0x213041f0084c1324021304b90084c0aa4021300b1005a4031e015200c7800a8031e000600c781038031e00e600c7851b8031e02c600c780278031e041200c780038031e0af200c782bb8031e00fa00c7803b8031e00f600c782758031e09c200c7826e8031e0ae600c780848031e03da00c785208031e018e))))
def a15 : List (Nat × Nat) := [(10,0x7101fc0c105080f403e018), (23,0xed45d1054028412007102000c4038018), (81,0x7101fa0e806082b415209d), (83,0xed40fe07c038019809004001e80f007101f00e006e02000f8068032010), (84,0x7101fc0c1054828407a01f), (99,0x1c408083f81820a103c01a007a01f), (100,0x7102020e006082b812007c03c01c40c001f), (113,0x8003c81a00b003d01b808003e019), (124,0x7f03f01e00e005402400f807001f00e006e02000f8068032014), (125,0x3b502a010007f03d01c40c203e01c00dc04001f00d0064028011), (126,0x7103400f406e029010007c032011), (132,0x7f03e01e00e005402400f007001f00e006e02000f8068032014)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7843a81602016702750059c09f4016702710059c02c40167012f0059c039c0167067d0059c047c0ca100358003800d6009e00358039800d6000600358103800d6146e003580b1800d6002a00358054800d600a200358109800d60b82003582bb800d609ca003582ba800d60a26003580d5800d60422003580c3800d6002e003582b9800d6005a00358104800d60af20035803b800d600f20035803d800d609ba0035826d800d6006a00b38059802de016e00bb8097802ee01d600bb8145802ee009200bb83aa802ee00ba00bb803a802ee0cfa00bb808c801ba016f00b3005bc02dc017707930145402de0ae600b78016802de0af200b782bb802de00fa00b7803b802de00f600b78270802de09be00b7826e802de01e200b78015802de016200b78114802de0cfa00b78507802de00ae00b7808f802de042a00b7835a802de0cba00b78328802de044200b7852b82a52016708a90059c15640167055d0059c1584016705650059c15a4016705710059c0a9c016702370059c09b4016702930059c1c34016708370059c176c01670a050059c15ac0167088b0059c159c0167055b0059c158c0abd00358003800d6009e00358039800d6000600358103800d6146e003580b1800d6002a00358054800d600a200358109800d60b82003582bb800d609ca003582ba800d60a26003580d5800d60422003580c3800d6002e003582b9800d6005a00358104800d60af20035803b800d600f20035803d800d609ce00358275800d609c600358270800d609be0035826e800d6006e00358004800d6016a0035807e800d60e9a00358513800d601aa00358067800d60ac20035801f800d600aa0035808e800d60aca00358323800d60cb2003582b4800d600d6003582d8800d60e520035801a802ce014e00b383f6802ce135200b38243802ce0f8a00b38292802ce012e00b38061802ce10da047a8053c02c4014f0a330481400d6007e003582f6800d6006a00a780798029e0c6e00a78053802ce016200b38241802ce090a00b3849d802ce0a4a00b38395802ce10da04788053c00fc014f05710053c121c014f07c50053c1c34014f00bb0053c02dc014f06bd0053c1fd4014f04d503544005e0412001782b98005e01660017800b8029e026200a780958029e01be00a781538029e01fa041c800bc08ac002f0209000bc081c002f0003000bc15e4002f0577000bc01f4002f0077000bc01ec002f04eb000bc084c002f0573000bc029c002f00c7000bc043c002f0141000bc005c018b01c10062c072c018b086d0062c055c018b050f0315402ce0ae600b38016802ce0af200b382bb802ce00fa00b3803b802ce00f200b3803d802ce022e00b3805980316091600c5801b80ab2016705730059c00b4016705790059c15dc0167007d0059c01dc0167007b0059c003c016701010059c1204016709c70150401460152005182b980146002a00518016801460006005181038014600e60051851b8014602c60051802780146041200518003801460af2005182bb8014600fa0051803b8014600f6005182718014609c20051826e80146045e00518028802ce045600b38313802ce148200b38063802ce022e00b3805980316054200c5800780ab2016708df0059c0024016700b50059c289c016700c50059c042c016706770059c02cc024b07e70092c12f4024b04af0092c1ca4024b00910092c1cbc108100b38016802ce001e00b38059804961462012582cd81bd2022f0417008bc003c084500c782718031e09c200c780538031e021e00c783708031e0aba00c782b08031e0aca00c782b48031e012600c68087c036c01f900c782b88031e0e1a00c780168031e09c200c7826e8031e0b6200c782cd8031e012e00c780528031e100600c785078031e01c600c780628031e0fea00c7806d8031e0e5e04148053c138c014f04e10053c22a4014f05590053c1574014f05610053c1594014f05690053c024c014f027d0053c0a9c014f00db0053c029401c5009380168024e0202009384f58024e0b5a00938059826f200a3022f0028c02a400a305730028c005400a3002d0028c000c00a302070028c01cc00a30a370028c058c00a302090028c001c00a305790028c15dc00a3007d0028c01dc00a3007b0028c13ac00a304e10028c137400a300c70028c024c00a300f90028c029c00a308a90028c0ad400a302a50028c09ec00a305590028c03c400a300510087c1574021f00ed0087c1584021f056902b24029e141200a782b98029e09ba00a782708029e0aee00a782758029e0af200a7803d8029e00ee00a780038029e041200a780398029e000600a781038029e146e00a780b18029e002a00a780548029e012600a7807c8029e018e00a782e18029e035200a781178029e005a00a780278029e0b8200a7803e8029e09be00a782ba8029e014e010f807d8043e0a8e010f84a98043e097e010f80048043e00ce010f83b48043e01aa010f82bf8043e144e010f84f98043e0de6010f802a8043e023a010f84128043e00d60a328053c15cc014f002d0053c15dc014f04eb0053c1384014f04df0053c1374014f05790053c1314014f04290053c025c014f00090053c019c014f0a270053c20c4014f07610053c0154014f04910053c07fc014f06590053c05ec014f020b03084024e018e009382bb8024e09d6009382e18024e045e009380548024e002a009380018024e040e009380398024e146e009380b18024e009e009381048024e000e009382bc8024e00fa0093803b8024e00f6009382708024e09ba009382b98024e03da009385208024e0212009380538024e01ee009382138024e0962009382618024e1352009380048024e016a009380498043e0e52010f85138043e1082010f806281cba01ef0577007bc13ac01ef05c3007bc08bc01ef0573007bc00b401ef0579007bc01f401ef0077007bc01ec01ef04e1007bc137401ef00fb007bc151c01ef04ad007bc002401ef0067007bc1da401ef00d5007bc289c01ef06b3007bc03dc0e59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x358103800d6146e003580b1800d6002a00358054800d600a200358109800d60b82003582bb800d609ca003582ba800d60a26003580d5800d60422003580c3800d6002e00358104800d60af20035803e800d600ee0035803c800d600f600358273800d609d600358270800d609ba003582b9800d6006a00b380db802ce0aba00b382b0802ce0aca00b38059802de016e00bb82b8802ee084e00bb8214802ee083a00bb83e0802ee080200bb8386802ee0a4a00bb804b802ee003a00bb82ed802ee10da00bb835d802ee0236058a805bc02dc017703f9005dc039c0177001d005dc1aec0177005d0321402de005a00b78058802de025e00b78507802de0b5a00b7807d802de042a00b78114802de0ade) (ReplayFast.packedGroup 2 0x2de005a00b7801b802de016a00b78240802de0162048a8059c1dcc0167056b0059c159c016705630059c157c016704170059c1044016704230059c1fdc016702c10059c09dc016703fb0059c02c4016700910059c155c0167001d0059c19f4016709250059c00f40e6100358003800d6009e00358039800d60006))))
def a16 : List (Nat × Nat) := [(11,0xe204001fc0f007002b815a0a8050827412007901e80c003e019), (26,0x7101fc0c105081c407a01f), (40,0x7102020fe060828407a01f), (73,0xd5e0e004001fc0f407903a00f806e02000f8068032014), (83,0x6af0bf038010007f03b01c40cc06402f80f807601f), (89,0x7f03c01c00cc05702a012007001f00dc060028010007c034019), (91,0xfe078038015c07001f00e006e03001500a404001f00d0064028011), (123,0xe204041f00e0066030415007f03c01c40d203d010007c032011), (135,0x7903880f406e029010007c032011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e3003ac138400eb04dd003ac029400eb0131003ac283c00eb09eb003ac018c00eb021b003ac08a400eb03ff003ac076c0c15003f813d800fe04ea003f80ed800fe014a003f8098800fe141e003f84f5800fe0436003f81148182a004b0a090012c015c004b05730012c1384004b05770012c1394004b04eb0012c15e4004b007b0012c01dc004b05c10012c001c004b02090012c013c004b00150012c26ac004b00030012c081c004b0a370012c058c004b00170012c00d4004b002d0012c08b4004b022f0012c06a4004b01e90012c15bc004b070d0012c176c004b056b0012c159c004b05630012c157c004b055b0012c01bc004b00630012c0a94004b02350012c09ac004b00a50012c222c004b08030012c038c004b0a050012c00fc004b02210012c191c004b09c90012c009400eb05c5003ac09ec00e70505050d401be144a053a8031c15e400c705770031c01dc00c7007b0031c138400c705730031c007400c700650031c1aec00c707930031c00fc00c700a504014015e1412005782b98015e09c2005782bb8015e09ca005782758015e0af20057803d8015e00ee005782e08015e000e005781048015e009e0057800a8015e1356005780018015e040e0057851b8015e02c60057800b8015e006a005780168015e0aea005782898015e00f20057802b8018e03d2006380648018e091a006381588018e084a0063804b8018e00ca006384188018e01a2006380fd8018e041608d0802bc282400af0015002bc26ac00af0581002bc1c3400af05db002bc15ac00af0567002bc158c00af055f002bc15cc00af04e1002bc15dc00af04e5002bc13ac00af0579002bc01ec00af0077002bc170400af0007002bc082400af004f002bc000c00af0207002bc28dc00af0163002bc005c00af0035002bc15d400af0513002bc01e400af0213002bc06ac00af085b002bc084400af02c3002bc0f8c00af059f002bc109400af0419002bc09e400af03fd002bc223400af01db002bc025c00af001d002bc155c00af06bb002bc249400af005d002bc046c00af0643002bc104c00af02250543400d6006a005782638015e083e005780f48216a006b0035002bc216c00af01e9002bc122400af02ab002bc12ec00af001d002bc029400af06bb002bc00fc10050035820b800d604ee003581fd800d6014a0035800e800d610060035801f81aea002f0a09000bc15cc002f002d000bc0054002f004f000bc0824002f0007000bc1704002f0579000bc15dc002f0077000bc01ec002f04eb000bc1384002f04df000bc1374002f0575000bc005c006b0009001ac02d4006b0a27001ac086c006b003f001ac0154006b054b001ac23cc006b0035002bc1b6400af0561002bc159400af0569002bc16c400af0729002bc015c00c7010f0031c1f0c00c7047d0031c07a400c706910031c24a400c708890031c071c14d9005785048015e1356005782e08015e0af2005782ba8015e091a0057823f8015e03d2005783488015e1252005784448015e038e0a6c801ac2824006b0577001ac15e4006b007b001ac15cc006b002d001ac01dc006b0209001ac1374006b04e1001ac005c006b0009001ac289c006b003f001ac191c006b01ff001ac152c006b0015001ac26ac006b004f001ac001c006b04eb001ac1394006b0575001ac061c006b0635001ac1fcc006b01cf001ac12cc006b04b5001ac0144096d001785048005e0006001781038005e146e001780b18005e002a001784d58005e009e001781048005e000e001782bb8005e09d6001782728005e0aea001782b98005e1152001782ac8005e0aba001782b08005e0aca001782b48005e0b62001783948005e002e003580c3800d60fe600358158800d60f860035802880a92002f0a09000bc000c002f0207000bc28dc002f0163000bc15cc002f002d000bc0054002f09ab000bc0824002f0579000bc15dc002f0077000bc1384002f04df000bc1374002f04db000bc005c006b0035002bc0a8c00af028b002bc036c00af0063002bc1e4c00af0049002bc197400af07ad002bc015400af01070401400d614120035800b800d6002a003584d5800d60412003582b9800d600a200358147800d600c600348028c036c00a300a50028c04c401c500358504800d60ae600358016800d6002a003584d5800d6041200358024800d600a20035810d800d600ae003580f4800d200af08a9002bc156400af055d002bc158400af0565002bc15a400af0577002bc13ac00af056f002bc0ac400af070d002bc04c4007100518504801460af2005182bb8014600ee005182b980146005a0051803c8014600f600518024801460eb60051801280146138600518365801461152005182ac801460aba005182b0801460aca005182b48014609c20051826f8014609ba0051833e80146141e0051802b8014600ba00518052801460d720051835a80146135e005181578014604d2071c801ac15e4006b01db001ac15cc006b0049001ac1704006b0577001ac01dc006b0079001ac1374006b04db001ac1a44006b060b001ac0894006b0229001ac1764006b007500374005e0ae6001780168005e002a001781048005e000e001782bc8005e0aee0017803b8005e00f20017803d8005e09d6001782728005e0aea001781558005e051a001783f98005e0092001781088005e1386001784aa81d6a002b004f000ac0824002b0207000ac001c002b0575000ac144c002b05c1000ac000c002b0579000ac15dc002b0077000ac01e4002b007b000ac13ac002b04e5000ac1384002b04dd000ac084c002b0573000ac01cc002b0a37000ac058c002b0015000bc00b4002f00a9000bc0144002f01ab000bc0844002f0187000bc005c006b00350059c1dcc016700f90059c04240167056b0059c1494016705670059c21b4016705630059c157c0167055b0059c02cc017700b7005dc099c017702a1005dc0ab401770233005dc22a40177028d005dc222c017700b1005dc1d44017706cb005dc28140177067d005dc00fc13f1) (ReplayFast.packedGroup 3 0x70d001ac1584006b0a0f001ac176c006b0565001ac02bc006b0595001ac073c13a90025850480096002e0025800180096040e0025851b8009602c6002582b980096005a0025800a8009613560025802780096041200258003800960aea00258289800960b82002582bc800960aee0025803b8009600f20025803d8009609d6002582728009609c6002582708009609ba0025810980096006a0025802b80096004a003f80d5800fe10b6003f8108800fe007e0063803a8018e11420063820d8018e07f2006380ed8018e00c600a9800e802a60d7600a9802e802a60c8600a98112802a601de00a98543802a60236040e803ac15cc00eb002d003ac15e400eb0577003ac01dc00eb007b003ac13ac00eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa09000bc15cc002f002d000bc0054002f09ab000bc08b4002f004f000bc0824002f0575000bc144c002f05c1000bc15e4002f0577000bc01dc002f007b000bc13ac002f04e5000bc1384002f04dd000bc084c002f00170012c0094006b0187001ac02ac006b0a93001ac1fcc006b06e1001ac14fc006b056f001ac1094006b055d001ac0294006b) (ReplayFast.packedGroup 0 0x2f))))
def a17 : List (Nat × Nat) := [(10,0x3880fe060828407a01f), (11,0x7101c00c105080f403e019), (40,0x79038818407a037014808003e019), (55,0x1c408083f01820b005701f80f802e), (57,0x3a01820bb05682a413a084)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4900824005e00060017844e8005e002a001784748005e0aee001782738005e09d20017800b80096030e002580c68009601560025811f80096059600258178800960da60025802280062002f0577000bc1394002f0213000bc1704002f0575000bc0054002f054d000bc005c004b01ed0012c21c4004b00030012c2274004b08e90012c001c004b04e70012c15e4004b05730012c0094007b0a35001ec064c007b06d3001ec0bec007b02f3001ec0bbc007b081b017b4009600060025800380096002a00258474800960422002582bb8009609ca00258109800960b82002582ba800960a9a0025811780096007a0025800b8009603da002584388009600620025802280092007b0311001ec1e4c05fd00318003800c60006003182bb800c609ce003182bc800c60ae60031811f800c60fba00318120800c6049600318122800c6048e003180c8800c6103606ee8012c15d4004b00150012c15dc004b04e50012c005c004b08710012c23a4004b00070012c000c004b05790012c01dc004b00790012c01ec004b04e70012c15cc004b00250018c0bcc00630191006c400960aee00258272800960426002582e0800960aea0025800a800960a9a0025800b8009603da002584388009611d2002581088009600060025827380096004a0031811f800c6049600318123800c6032200a08012c15dc004b04e50012c084c004b05c10012c15d4004b00150012c1534004b00170012c07b4004b08710012c08bc004b08e90012c0844004b00030012c15e4004b00790012c139c004b00250018c0644006302fb0018c0bbc006300e701b94009600060025804f80096063a0025801f80bb2002f0015000bc23a4002f0211000bc15dc002f04e5000bc084c002f05c1000bc15d4002f054d000bc001c002f0513000bc000c002f04e7000bc13ac002f0319000bc0be4002f0315000bc2454002f0191000bc064c002f02eb000bc0924002f003f000bc0114002f031b000bc07ac01b90015850480056040e00158003800560aea00158289800560b8200158001800560af2001582bb8005600ee0015803c8005600f6001582738005609d600158272800560ae60015810480056009e0015800a8005e13560017800b80096113a00258012800c6146e003180b1800c60062003d842d800f60156003d80f4800f60ade003d818c800f6060a003d8124800f6062a003d818d800f60e1a003d800e800f60bb6003d82b5800f60ace003d82b1800f6007a005783238015e00d20057803680332007b0065001ec00f400af005d002bc1e7c00af0907002bc07ec00af020b0468400e600ca0039800e800e601d200398435800e600ba0a8a8018c2824006300030018c081c006300250018c28dc006301630018c005c0063089d0018c15640063055d0018c1584006305650018c15a4006300150018c26ac0063004f0018c0824006300070018c15d4006305130018c1704006305790018c15dc006300770018c01ec006304e90018c13ac006304e50018c084c006305730018c00c400730187001cc05ec00730a93001cc1fcc0073022f001cc15bc00730319001cc0bac00730315001cc0c6c0073070d001cc00bc007300db001cc00e400af020b002bc01a400af006b002bc171c00af03bd002bc0c3c00af010d02a5400c6141200318001800c6040e00318012800c6146e003180b1800c6002e0031844e800c60ab2003182ae800c60ac2003182b2800c60ad200318267800c6002a003184d5800c6009e00318104800c6000e003182bc800c60aee0031803b800c600f20031803d800c609d6003182b9800c614c60031802b800c605d2003182c0800c6063600318181800c6062600318123800c60e1a0031801b800c600920031800e800c6006200758322801d600ba00758326801d60e0600758435801d6043600758361801d6061a00758552801d603d2006385048018e0af20063846e8018e0d92091e802bc282400af0003002bc005c00af0207002bc009400af0a37002bc058c00af0007002bc298c00af089d002bc082400af0579002bc15dc00af0077002bc01e400af007b002bc138c00af04dd002bc15d400af0573002bc015c00c702e30031c08f400c702e70031c0b9400c702df0031c167c00c701310031c15ec00c7001d0031c157c00c705630031c159c00c7056b0031c004c00c706470031c1b1400c707030031c01a400c7006d0031c1c2400c706450031c026c00c7011103354015e0006005781038015e004a0057851b8015e02c60057800b8015e113a005782ac8015e0aba005782b08015e0aca005780278015e0412005780038015e0af2005782bb8015e00ee0057803c8015e00f6005782758015e0ae60057802b8018e0632006381888018e0602006381228018e006e006380248018e003a006380188018e0c8a0063802e805e200af0209002bc000c00af0577002bc13a400af04e5002bc15cc00af00db002bc00fc00af074f002bc090400af0243002bc08ec00af0a1d002bc012400af0131002bc159c00af0185002bc2aa40ad5003f806d800fe0006003f844e800fe0ab2003f82bc800fe0aee003f803b800fe00f2003f826f800fe0ae6003f801a800fe1136003f817f800fe0b46003f8098800fe1556003f82b1800fe0ad60566801ac0074109d0025850480096002e0025800a8009613560025802780096000e002582ba800960a26002582e0800960006002582bc800960aee0025803b8009600f2002582748009609ca0025826f800960ae6002583d98009602ca002583398009602d200258318800960422002581688009605920025811c80096059a002581678009601b60025800e8213a002f0015000bc013c002f0209000bc15d4002f0513000bc1704002f0579000bc15dc002f0077000bc01e4002f007b000bc13a4002f04eb000bc1394002f0573000bc00b4002f00170012c1ecc004b01650012c19cc004b01690012c18c4004b02110012c020c004b05630012c159c004b056b0012c176c004b08cd0012c15bc0e19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4eb001ec0094007b0559001ec22a4007b097f001ec00dc007b048d001ec043c091100258504800960ade002583868009603ea002582bc800960aee002582b9800960aba002582d1800960ac2002582b2800960ad2002582d880096145a00258387800960e52002582be80096118a0025840d8160a002f0577000bc1394002f0213000bc1704002f0575000bc0054002f054d000bc08bc002f08e9000bc0844002f0007000bc144c002f0003000bc139c002f04eb000bc15cc002f089d000bc1564002f055d000bc1584002f0565000bc15a4002f05b1000bc1ca4002f00170012c2324004b08c50012c07d4004b03190012c0be4004b031b0012c2454004b01910012c0404004b03050012c0bac004b) (ReplayFast.packedGroup 2 0x1ec15dc007b04e5001ec084c007b05c1001ec15d4007b0015001ec1534007b01f5001ec001c007b0513001ec2324007b0855001ec2a44007b056b001ec159c007b0563001ec15cc007b0017001ec00b4007b08e9001ec0844007b0207001ec000c007b0579001ec01dc007b0079001ec01ec007b))))
def a18 : List (Nat × Nat) := [(10,0x1c4060828407a01f), (11,0x1c406080f403e018), (18,0x18d8bf21c408083f01e00e106082b80f8029), (24,0x3880fe07c03041620ae04800f4030010), (26,0xd003e01b80c005e02a014809003e011), (28,0x1c40c204f01f00dc05e02a010007c034011), (30,0xe203841820ae04800f405201f), (49,0xe204001fe0fd07a03781a809d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35f000bc26540769001582ba800560a26001582e0800560aee001582738005609d60015827280056002a001784748005e002e0019800e80066030e001980c6800660032001b80208006e0086001b81438006e11920280800cc0054003308e9000cc15dc003304e7000cc00740033020f000cc1d3400330561000cc159400330569000cc02ac00330187000cc005c003304e5000cc084c003305c1000cc15d40033054d000cc08bc00330513000cc15e40033007d000cc01dc0033007b000cc13ac003304e3000cc138400330573000cc0064003703f3000dc232400370871000dc07b4003703f5000dc024c07e10019800a8006611d20019800e80066031a001980c380066002e001982bb8006609ca00198109800660b82001982ba800660a9a00198003800660a26001982738006609d6001982b9800660032001b84648006e03ea001b822f8006e050e001b80878118a00330015000cc23a40033001d000cc063400330187000cc15cc00330017000cc00b400330577000cc139400330213000cc170400330575000cc15340033022f000cc15e40033007d000cc01dc0033007b000cc139c003304e9000cc13ac00330019000dc0d7c0037001b01ab400760ae6001d800b80076005a001d800a8007611d2001d8108800760aee001d8272800760426001d82e0800760aea001d82a680076040e001d8003800760006001d82bc8007600ee001d803c8007600f6001d82738007609d2001d82708007609ba001d800e800f6008a003d8106800f600ae003d82b0800f60aca003d82b4800f6009e003d801f800f610e2003d80f6800f60ad6003d801e801760ace005d82b1801760b46005d82ac801760dc6005d8449801760326005d8520801761152005d84bf80176016e005d807e80176021e005d807b8123a009f0a090027c15cc009f05770027c139c009f05790027c01ec009f00790027c01dc009f00030027c0054009f08e90027c005c009f002d0027c0114009f020d0027c015c009f05610027c1594009f05690027c16c4009f001d0027c001c009f04eb0027c15bc009f070d0027c013c00bb09ab002ec28b400bb003d002ec166c00bb048d002ec010c00a1005781088015e040e005782ae8015e0e9a005783a98015e0ab2005783718015e0326005784548015e12fe00d08027c0114009f020d0027c0074009f05730027c005c009f002d0027c0054009f08e90027c0844009f02070027c000c009f05790027c15dc009f00770027c01e4009f007b0027c139c009f08ef0027c1dfc009f004f002bc15a400af0565002bc158400af055d002bc1d3400af0753002bc156400af08a9002bc25fc01a1004f82bb8013e09d6004f82b78013e0e1a004f80228013e003a004f82b98013e002e004f80168013e09ca004f81098013e0b82004f82ba8013e002a004f82a68013e045e004f84748013e0422004f80038013e0af2004f803e8013e00ee004f803d8013e09ba004f82d88013e145a004f83948013e0b36004f83f68013e0086004f8078803b2008b001d0022c15dc008b04e50022c084c008b05c10022c15d4008b00150022c1534008b022f0022c23a4008b02110022c001c008b05790022c01e4008b04e70022c13ac008b01b70022c1574008b05610022c1594008b05690022c16c4008b056d0022c1ca4008b003f0022c15ac008b05670022c158c008b05a30022c00f4008b077f0022c07ac008b01ed0022c1f0c008b083b0022c1fb4008b07930022c0dcc008b02870022c064404f5003d82d8800f60e52003d800b800f60aee003d8272800f60426003d82e0800f60aea003d800a800f60a9a003d8117800f6000e003d82bc800f600fa003d803b800f600f6003d8275800f609c6003d8270800f60ae6003d801e8011611be00458516801161342004583e1801160b360045843880116008600458049815c2007f0017001fc15dc007f04e5001fc084c007f05c1001fc15d4007f0015001fc1534007f022f001fc15e4007f007d001fc01dc007f007b001fc13ac007f04e3001fc1384007f0573001fc176c007f0747001fc1c34007f0043001fc15bc007f05c3001fc21c4007f009302b8400f61412003d82d8800f60e52003d800b800f60aee003d8272800f60426003d82e0800f60aea003d800a800f60a9a003d8117800f611d2003d8108800f60af2003d803b800f600f6003d8275800f60ae6003d83c9800f60086003d801e800fe0b02003f8386800fe0e1e003f82be800fe0b06003f8438800fe1352003f8058800fe01ce003f8078800fe13da067c801ec005c007b0043001ec15cc007b002d001ec15dc007b04e5001ec084c007b05c1001ec15d4007b0015001ec1534007b022f001ec23a4007b0211001ec15e4007b0077001ec01e4007b007b001ec13ac007b04e3001ec1384007b04dd001ec0294007b0803001ec283c007b09eb001ec038c007b005b001ec086c007b04f5001ec01ac007b0103001ec034c007b076f001ec14e4007b070b001ec0894007b083d001ec1a440add001d82b980076002e001d8016800760aee001d8272800760426001d82e0800760aea001d800a800760a9a001d811780076040e001d8003800760a26001d8001800760af2001d803e8007600ee001d803d8007609ce001d82758007610aa001d84648007603ea001d8548800760ad6001d82b3800760ac6001d82af80076007a001d8371800760b42001d822f8007607ce001d82318007608ce001d821980076004a001d8446800760202001d80738007607e6001d82ab800760cd2001d851a800760e9e001d808f8007612fe001d800e8191a007b0577001ec1394007b0213001ec1704007b0575001ec0054007b054d001ec07d4007b0513001ec2324007b0855001ec005c007b022f001ec23a4007b0007001ec15e4007b007d001ec01dc007b007b001ec13ac007b0573001ec0644007b0193001ec00f4007f0429001fc14bc007f0425001fc09ec007f0421001fc039c007f001d001fc0404007f06bb001fc047c0cd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47000dc106c0037059b000dc0f5c00370485000dc23cc003705b1000dc204c00370049000dc017c003706b7036f400660ade00198386800660bb6001982b5800660ace001982b1800660abe001982ad8006607160019816980066008e07e2800bc2824002f0577000bc1394002f0213000bc1704002f0575000bc1534002f08e9000bc0054002f0007000bc144c002f04e9000bc13ac002f0579000bc15cc002f0855000bc2324002f01f5000bc2a44002f056b000bc159c002f0563000bc005c00330915000cc064400330019000dc265400370393000dc0dbc00370397000dc0d2c0037081b01cd4006607560019844a80066004a0558800bc2824002f0577000bc139c002f04e9000bc13ac002f) (ReplayFast.packedGroup 2 0x370a09000dc15dc003704eb000dc13a400370003000dc082400370017000dc23a400370193000dc006400370191000dc170400370575000dc144c003704e5000dc24540037056f000dc1c3400370211000dc005400370579000dc01dc00370079000dc137c00370573000dc00340037))))
def a19 : List (Nat × Nat) := [(10,0xe2030407a01f), (11,0x1c4070830414003d), (12,0x7e038013809804801f004201c), (13,0xe203f01820ad01e8084032011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1981018006600d20019837380066031600198082800660032001b83728006e011e072e800cc0054003305c1000cc15dc003304e7000cc13a400330579000cc15d400330019000dc006c003b001d0010c0ebc0043086504e7400761412001d8498800760156039c800dc1bc4003707d1000dc0d3c0037014303044006611d2001982ba800660a26001982e0800660aee001982748006609ca0019848a8006603220019852080cea001b00070006c1704001b05790006c15dc001b007d0006c01dc001b007b0006c13ac001b04e50006c138c001b04e10006c1374001b02130006c15d4001b05730006c0824001b08e90006c1534001b02110006c08bc001b00170006c0064001b08710006c07b4001b001d0006c003400370563000dc159c0037056b000dc176c00370767000dc1d1c00370773000dc1c3400370033000dc170c00370571000dc23640037080b000dc02fc003700b9000dc1c1c00370115000dc006c004306af0010c21240e7d000d800e800360412000d847480036001a002180c9800860322002182e0800860aea00218289800860aee0021827280086122a00218109800860a9a0021800c8008603da0021843880086002e002181178008604220021800a80086000e002182748008609d6002182b9800860abe002182ad800860042002d8012800b61126002d83f1800b60ea2002d82cf800b6008e002d81c3800b6071a002d81c4800b6020201048012c29041471002182ad800860412002182bc800860aee002182b9800860fbe0021844a80086148a00218023800860b3e002182a48008607aa0021840d80f4a003b000d000ec0064003b0577000ec1394003b0213000ec1704003b0575000ec0824003b054d000ec0054003b0003000ec13a4003b001d0010c15ac004305670010c158c0043055f0010c156c004307d90010c1f3c00430a41051c400761412001d81048007611d2001d82e0800760aea001d8289800760aee001d827280076001a001d848a800760032001d8438800760426001d82a68007603da001d80c9800760062001d800b80076045e001d810880076002a001d8003800760006001d82bc8007600fa001d803b8007600f6001d82748007609d6001d82718007609ba001d82b9800760bb6001d83a3800760ee6001d838680076012e001d82e1800760ae2001d800d8007601ce001d80728007605ae001d816680076102602fc800dc040400370537000dc21dc00370127000dc04a400370a2f000dc19240037080b000dc274c003704f3000dc02f400370099000dc0304003706ab0384400361412000d82bb8003609ca000d8109800360b82000d82ba800360412000d82a6800360032000d80f68003610e2000d81178003611d2000d810880036002a000d8003800360006000d82bc8003600fa000d803b8003600f2000d82738003609d2000d82b9800360de2000d80068006e113a001b83ec8006e0f9e001b817d8006e05e6001b817b8006e0b42001b83f08006e1472001b82af8006e0fba001b838f8006e10ca001b84988006e0ac6001b84968006e0dda001b82b38006e0dce001b80738006e1516001b8091823d2001b0a090006c15dc001b04e70006c1b8c001b05750006c0824001b04e50006c0064001b08710006c005c001b08e90006c0844001b00150006c001c001b05c10006c15e4001b00790006c13a4001b02130006c15cc001b001b0006c114c001b03570006c1d1c001b03b10006c116c001b056b0006c1f84001b0a390006c053c001b05670006c0a04001b071f0006c2194001b09310006c0704001b05630006c0034003b092d000ec168c003b05c9000ec1134003b0881000ec07f4003b008d000ec0084003b0a8b000ec01640ca5001b82ba8006e0412001b82bb8006e09ca001b800c8006e10e2001b81098006e0b82001b82a68006e045e001b84748006e0422001b80038006e0af2001b803e8006e00ee001b82738006e09d6001b82718006e09c2001b82b98006e14ee001b80198006e0b42001b82af8006e0ac6001b82b38006e0ad6001b82ed8006e0ece001b83b98006e0e1a001b82e18006e0ae2001b80808006e11b2001b84058006e017e001b805c8006e0e0e001b80948006e022a001b83578006e0a6e001b842481cfa00330209000cc005c00330003000cc15dc003304e7000cc13ac0033056f000cc1c34003305db000cc15ac00330567000cc158c0033055f000cc0064003702f9000dc168400370a77022c400661412001982bb8006609d6001982b7800660e1a001982ed800660ad6001982b3800660ac6001982af800660ab60019810480066002e00198272800660426001982e0800660aea001982a680066045e001984748006604220019800a80066000e00198289800660006001982bc8006600ee001982748006609be0019826e800660ae60019848a800660322001980c9800660032001b800d80076113a001d83ec80076062a001d818c8007605b6001d815c80076060a001d8175800760492001d82ac800760ea2001d8409800761472001d80a780076012e001d8445800760aba001d81878007614fa001d82c8800760ac2001d8074800760042001d840f80076149a001d80a680076124a001d82b28007611c6001d802f800760112001d8277800760a56001d82b480076019e001d8412800760e46001d810d80076010a0086800dc282400370577000dc13ac003704e9000dc000c00370209000dc005c003708e9000dc064c00370019000dc0644003705c1000dc15d400370513000dc139400370915000dc15bc0037070d000dc176c0037056b000dc159c00370563000dc157c0037055b000dc084c0037054d000dc08bc00370211000dc005400370007000dc15e400370077000dc01e400370573000dc006c003b07df000ec253c003b0291000ec0aac003b02a5000ec204c003b0a39000ec053c003b0751000ec0a7c003b0141000ec29f4003b05c9000ec022c003b06b7000ec0534003b0219000ec032c003b052b000ec086c10d1) (ReplayFast.packedGroup 3 0x2d8109800b60af2002d800d800b60042002d8449800b6112a002d800e800b61482002d8432800b60e32002d80a7800b60e3e002d80e0800b60da2002d8287800b612f6002d83ba800b60d06002d848e800b61336002d84d9800b611fa002d828d8247a004305a10010c06440b3d001d84498007614720894800dc061c003700ab03684006611d2001981088006603e2001980f480066045e0019800680066000e001982bc800660aee0019803e8006600ee0019803c8006609d6001982718006609c2001982ba800660ae6001982b5800660bb6001983a3800660ee600198386800660b86001982b880066014a001980808006611b2001984058006613d6001983c780066043600198383800660226))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x338004800ce0b4600338479800ce00aa0033802f800ce0c7200338480800ce00da00338073800ce020a03988018c2824006300150018c15dc006304e70018c13a4006305a10018c224c006307fd0018c22540063001d0018c0804006309310475400b61412002d8474800b6002a002d82ba800b60a26002d82e0800b60aee002d8273800b609d2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3382af800ce0ab6003382bc800ce0aee0033803b800ce00f200338274800ce09c20033826f800ce09ba003382ba800ce0ae600338449800ce0fc6003382ac800ce0ea2) (ReplayFast.packedGroup 0 0xce041a))))))
def a20 : List (Nat × Nat) := [(6,0xe2030407a021), (12,0x34487102020fd060828007a019), (13,0x17e83880c105882bc058028), (14,0x17403880cc060828003c01c), (16,0xbf45d106082c4058028), (18,0xe204041fa0c1056828013e09d), (22,0x2fd07102020fd060828007a028), (24,0x17e83880c105602a014003d), (25,0xc6c1c407f03e015c09c04802000e203d01800a4040019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5370027c1944009f006d0027c1d04009f009d031d401260e5e004983a0820d2008f05710023c243c008f070d02cd401060ae600418271801060aee00418275801060af20041803b8010600fa0041800380106001a00418016801060086004182b3801060ac6004182af8010609d20041800a8010600320041849f801060082004780558167a008b0a090022c1574008b05610022c1594008b05690022c16c4008b090b0022c15e4008b05770022c01f4008b00790022c1394008b04e30022c1374008b05730022c0404008b00450023c1d2c008f07470023c166c008f057b0023c162c008f00470024c04a4009305f30024c202c009306790024c26f40093073f0024c232c009300e10024c02040d59004782b98011e0202004782ae8011e0ac2004782b28011e0af2004782bb8011e00fa0047803b8011e11ea004783348011e0b2a004781128011e01ce004784ea8168a008b05730022c0404008b055d0022c1584008b05650022c0034008b00070022c15e4008b05770022c01f4008b00770022c138c008b00a50022c275c008b08d90022c1e3c008b01290022c044c008b05370022c0894008b00e70022c168c008b09d50022c2944008b06cd0022c1654008b072f03834010e03e2004380f48010e045e004382b58010e0dca004382ed8010e0e8e004383b98010e011e004383868010e0b86004382b88010e014a0043846c8010e1016004383838010e0226072e8020c2824008300190020c06a4008301f10020c07a4008301ed0020c08bc008300150020c001c008305790020c15dc0083007d0020c01dc008304e30020c084c008305e30020c15d4008305730020c01040087015d0021c010c008b00450023c2594008f05fb0023c149c008f015b042b40116073e004581d680116074a004581d480116074e004580808011601ce004584eb80116025205368021c2824008700190021c01040087015d0021c00b4008701a90021c242c008701f10021c07a4008701ed0021c08bc008700150021c001c008705790021c15dc008700770021c01e4008704e30021c15d4008705730021c088c008708ad0021c0794008700430022c0e8c008b025f0022c0e7c008b03ad0022c0e94008b03a90022c0e9c008b008f0022c039c008b00a50022c0194008b055103244010e1216004382ba8010e0a26004382e08010e0006004381098010e0bc6004382828010e01460043842b8010e1442069a8020c28240083002d0020c0064008301a90020c242c008301f10020c07a4008301ed0020c08bc008300070020c15d4008305130020c1704008300030020c15e4008305770020c01f4008300770020c13a4008304e30020c084c008305e30020c15cc0083003f0020c14140083003d0020c22b4008301e50020c05bc0083069b0020c215c00830a2103db400fe0676003f81a2800fe0686003f81a4800fe069a003f8052800fe0202003f8073800fe1016003f8094814da007b0a09001ec242c007b0575001ec144c007b05e3001ec15e4007b0505001ec2594007b05fb001ec212c007b0a65001ec05f40b99002d8504800b60032002d80d4800b60aee002d8274800b6002a002d849f800b603d2002d80f6800b6000e002d82ba800b60a26002d82e0800b60006002d8273800b60426002d82f1800b60af2002d82b9800b60396002d8520800b613a2002d8019800b6005a003d801e800fe0ad6003f82b3800fe0ac6003f82af800fe0b3e003f8423800fe12da003f8282800fe12d2003f80d0800fe0346003f80bf800fe0a46003f8293800fe033a003f80cd800fe0b52003f828d800fe1172003f854782212007b0a09001ec2904007b0007001ec07a4007b0019001ec06a4007b01cb001ec15d4007b0513001ec000c007b09d1001ec00cc007b002d001ec242c007b01f1001ec08bc007b000d001ec15e4007b0577001ec01f4007b0077001ec01e4007b04e9001ec13ac007b04e3001ec1384007b0573001ec176c007b0767001ec1d1c007b0773001ec1344007b070d001ec170c007b0571001ec0294007b0101001ec202c007b09eb001ec04a4007b0069001ec14dc007b0153001ec16e412c9002d800c800b60352002d8485800b603e2002d80f4800b6045e002d800a800b6000e002d82bb800b609d2002d8275800b60af2002d82b9800b6041a002d8534800b6005a003d82b1800f60ace003d82b5800f60bb6003d83a3800f60ee6003d8386800f6121e003d82e1800f61486003d840d8094a006705790019c26ec0067050b0019c142400670a8d0019c24cc12cd002d8106800b60032002d80d4800b61216002d82bb800b609d2002d800a800b6127e002d80f4800b603da002d8117800b6001a002d8003800b60af2002d803e800b600ee002d8275800b609c6002d82b9800b614d2002d8019800fa00330015000cc001c00330575000cc144c003305c1000cc15e400330577000cc01f400330077000cc13a4003304eb000cc1394003304e3000cc15cc003308e9000cc0844003300190016c159c005b05630016c157c005b002d001ec0834007b0031001ec2454007b003d0020c00fc008308930020c29040039003f8504800fe11be003f8106800fe03e2003f80f4800fe045e003f82ac800fe0ea2003f82ae800fe0b46003f82b0800fe0aca003f82b4800fe0b62003f8516800fe0e1e003f82cd800fe0b86003f82b8800fe0af6003f8052800fe0202003f82c4800fe1016003f84e0800fe0252003f83bc819a2007b08e9001ec0064007b0567001ec158c007b055f001ec00b4007b020d001ec00c4007b0193001ec1704007b0575001ec144c007b0577001ec1394007b0915001ec156c007b0211001ec07a4007b01ed001ec08bc007b000d001ec0054007b0579001ec01dc007b0079001ec13a4007b04e1001ec137c007b04dd001ec15cc007b0033001ec2904007b0a39001ec0074007b07df001ec1d44007b0a45001ec0024007b08f3001ec0154007b005f001ec18e4007b0901001ec01b4007b00e7001ec041407bd) (ReplayFast.packedGroup 3 0x2d800a800b60032002d849f800b60ab2002d82ae800b60ac2002d82b2800b60ad2002d82d8800b60352002d8485800b603e2002d80f4800b6045e002d8006800b6000e002d82bc800b600fa002d803b800b609d6002d8271800b60ae6002d8016801060086004182b3801060ac6004182af801060ab60041802080116008e0045802b8011600b2004582e180116008a005d8080801760ee6005d846f801760b16005d82cd801760122005d84eb8017602260048802cc15a400b305b1002cc1c3400b30a2d002cc176c00b3059b002cc162c00b30097002cc20ac00b300ff00244015e0fbe005780ae81f8a009f05790027c15dc009f007d0027c01dc009f04e10027c1374009f05750027c15cc009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f1000cc0064005b093f0016c06a4005b090b0016c00b4008306f10020c1684008300570020c157c008305630020c159c0083056b0020c176c008307470020c1dcc0083070d0020c170c008305710020c0404008300a50020c275c0083010b0020c04a40083063d0020c14dc008300090020c039c008300230020c02ac0dd9002d82bb800b609d2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7000cc000c00330579000cc15dc0033007d000cc01dc0033007b000cc139c003304e9000cc13ac003304e3000cc1384003304dd000cc15cc003301ed000cc07a40033) (ReplayFast.packedGroup 0 0xcc08bc0033000d000cc00540033))))))
def a21 : List (Nat × Nat) := [(12,0x38810107e830407a019), (25,0x1c407f03c01d80c105802bc15a09f), (30,0x1c407603301820bc05802b415209c), (31,0x3f81f00f007002b815009c04001e80e803e01b80a0038019), (35,0x6ed0e203f81c00c105801f805201e), (36,0xe046af0b002000fe0610280134040019), (39,0x70235787102fc11804001fc0e206e03080f4040019), (43,0x17481820a10480078038010), (44,0x1da8d0e0f0070033010007f0148080032011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x71f0021c1594008709190021c15a4008705950021c16c400870a2d0021c03a400870a8b0021c166c0087005b0021c048c009d0009850480026002e000981168002611de000983bf800260aee00098275800260ade00098386800260bb6000982b5800260ace000982b1800260abe0009800680026002a00098003800260aea00098289800260b82000982bc8002600ee0009803c8002609d200098272800260426000982b980026041a0009801880026122a00098021800260012004581318011604b60045815580116054a00458148801161026004580a7801161472004580a08011601ce0045814f801160b92004583aa801160116004580568011604320045806581502008705c10021c15d4008705130021c15dc008704e50021c1c34008705db0021c15ac008705670021c158c0087055f0021c0834008700310021c24540087000d0021c0054008700070021c15e40087007d0021c01dc008704e90021c137c008704dd0021c178c008705730021c0104008700430022c224c008b08950022c0074008b0a7d0022c053c008b014d0022c0744008b052b0022c067c008b021b0022c082c008b052d0022c04840cb1004381068010e0e1a004382ed8010e0ad6004382b38010e0ac6004382ac8010e0ea2004382ae8010e0b460043832c8010e0ac2004380908010e0aca004383348010e0ad200438073828b2005b022d0016c15dc005b04eb0016c0064005b056f0016c1c34005b05db0016c15ac005b05670016c158c005b055f0016c156c005b022f0016c0034005b00150016c001c005b05750016c144c005b05c10016c15e4005b00770016c13a4005b04e50016c1384005b04df0016c1374005b02130016c15cc005b01ad0016c242c005b07b30016c24fc005b00570016c189c005b05590016c1574005b05610016c1594005b05690016c16c4005b0a2d0016c282c005b059b0016c00b40087059f0021c0024008700670021c0104008700430022c1964008b065b0022c1bec008b00690022c2444008b083f0022c18e4008b011d03cd4010e0aee004382b98010e00aa004380908010e0bea08268020c1384008304df0020c1374008305750020c15cc0083006b0020c01b4008306590020c01540c71002d82bb800b609d2002d800a800b60b82002d8272800b60aea002d8289800b60426002d80d6800b609d6002d82b7800b60e1a002d82ed800b60ad6002d82b3800b60ac6002d82af800b60ab6002d8485800b600ae002d8003800b6127e002d82ac800b60aba002d82b0800b60aca002d82b4800b6145a002d83d9800b60b62002d82cd800b6012e002d8505800b609a6002d82b6800b609ce002d82d0800b6045a002d8006800b60af2002d803e800b600ee002d803c800b60ae6002d8282800b60156002d83ae800b60b46002d841d800b600ca002d80168010600d6004184808010600b6004180918013a005b05370016c062c005b01270016c082c005b004d0016c21e4005b07d50016c163c0b19) (ReplayFast.packedGroup 4 0x458535801160b5606288021c28240087059f0021c02ac008705a10021c15d4008705130021c1704008709690021c186c008701c9048b400b6014a002d8271800b609c2002d826e800b60aea002d82b9800b60cfe002d803681c82000b0a090002c15dc000b05790002c068c000b05050002c15d4000b05130002c1704000b05e30002c0574000b08c10002c074c000b016f0002c1a6c000b09bf0002c067c000b061b0002c1474116100018504800060aee00018275800060ade00018386800060bb6000182b5800060ace000182b1800060abe0001800680006002a00018003800060b82000182bc8000600ee0001803c8000609ce000182748000611d2000180db8000600420001800d800060aba000182d18000611260001844a80006003a000182b080006029e00018432800060e3e000182b2800061232000182b4800060b2a000182d880006145a0001838a800060e22000183948000613b600018446800060fda0001800080016000a002d82ab800b61246002d8492800b611fa05548004c2824001305770004c13ac001300190004c15bc0013070d0004c176c0013056b0004c159c001305630004c157c0013022f0004c0034001300150004c001c001305c10004c15e4001300790004c139c001304e90004c15cc0013002d0004c0844001301a90004c005c001300090021c06dc008700210021c006c0087055d0021c168c008708930021c1ff4008708950021c0074008705610021c21940087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x551043f401561412005584d580156000e005582e0801560af20055811180156008a0055802a8016e044a005b82f38016e0c36005b810f8016e03c20600802ac15e400ab0577002ac01dc00ab0079002ac138c00ab0575002ac15cc00ab05510324401361412004d8441801361456004d80f08186a008b05050022c15d4008b05130022c15cc008b019b0022c294c008b07b70022c2344008b05d10022c04ec0c05004382bb8010e09d20043800a8010e127e004382cf8010e0156004382738010e0b42004382828010e0aea004382898010e0b82004380018010e0426004382bc8010e0ae6004384c68010e136a004380d08010e0346004380028010e13a20043802180116033a004585298011614e2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9ab002ac15dc00ab04eb002ac15bc00ab070d002ac159400ab0569002ac1c3c00ab05b1002ac1ca400ab057d002ac160c00ab0a0b002ac001c00ab0a2d002ac141400ab05db002ac15d400ab0513002ac15e400ab0077002ac01e400ab04e3002ac084c00ab0573002ac015400b7003d002dc259400b707f9002dc087c00b70a5b002dc179c00b7) (ReplayFast.packedGroup 0 0xab0065002ac282400ab))))))
def a22 : List (Nat × Nat) := [(0,0x1c407e030414007e01e80a0032011), (2,0x7101fe0cd06082c015a0ab054828413a098), (4,0x38810106081fc07a019), (22,0x1c404001e40c205e02800f4040019), (32,0xe201dc07a0300148080032008), (33,0x17e83880ff06f03341820b0050824007a028), (34,0x1c407c03dc1e00ed06082c015a0a9), (38,0x3fc1f80f607803b41cc0e406f033017c0bb), (42,0x65d0e203fc1f80de06603041600ad05482000e205802800f405e011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1381 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1381 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1381 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1381 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1381 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1381 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1381 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1381 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1381 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1381 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1381 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1381 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1381 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1381 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1381 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1381 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1381 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1381 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1381 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1381 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1381 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1381 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1381 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1381 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1381 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1381 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1381 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1381 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1381 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1381 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1381 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1381 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1381 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1381 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1381 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1381 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1381 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1381 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1381 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1381 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1381 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1381 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1381 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1381 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1381 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1381 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1381 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1381 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1381 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1381 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1381 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1381 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1381 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1381 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1381 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1381 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1381 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1381 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1381 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1381 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1381 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1381 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1381 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1381 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1381 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1381 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1381 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1381 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1381 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1381 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1381 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1381 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1381 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1381 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1381 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1381 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1381 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1381 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1381 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1381 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1381 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1381 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1381 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1381 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1381 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1381 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1381 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1381 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1381 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1381 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1381 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1381 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1381 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1381 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1381 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1381 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1381 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1381 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1381 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1381 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1381 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1381 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1381 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1381 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1381 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1381 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1381 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1381 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1381 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1381 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1381 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1381 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1381 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1381 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1381 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1381 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1381 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1381 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1381 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1381 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1381 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1381 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1381 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1381 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1381 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1381 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1381 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1381 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1381 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1381 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1381 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1381 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1381 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1381 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1381 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1381 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1381 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1381 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1381 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1381 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1381 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1381 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 17, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1381 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9105) : outRef i%2≠0 → outRef i/2<1381 ∧ newAt (outRef i/2)=i := by
  by_cases he0_71 : i<4544
  · by_cases he0_35 : i<2240
    · by_cases he0_17 : i<1088
      · by_cases he0_8 : i<512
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
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
        · by_cases he8_12 : i<768
          · by_cases he8_10 : i<640
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
            · by_cases he10_11 : i<704
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
          · by_cases he12_14 : i<896
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · by_cases he15_16 : i<1024
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
      · by_cases he17_26 : i<1664
        · by_cases he17_21 : i<1344
          · by_cases he17_19 : i<1216
            · by_cases he17_18 : i<1152
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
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
        · by_cases he26_30 : i<1920
          · by_cases he26_28 : i<1792
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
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
          · by_cases he30_32 : i<2048
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · by_cases he33_34 : i<2176
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
    · by_cases he35_53 : i<3392
      · by_cases he35_44 : i<2816
        · by_cases he35_39 : i<2496
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
          · by_cases he39_41 : i<2624
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · by_cases he42_43 : i<2752
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
        · by_cases he44_48 : i<3072
          · by_cases he44_46 : i<2944
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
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
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
      · by_cases he53_62 : i<3968
        · by_cases he53_57 : i<3648
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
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
        · by_cases he62_66 : i<4224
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
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
          · by_cases he66_68 : i<4352
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · by_cases he69_70 : i<4480
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
  · by_cases he71_107 : i<6848
    · by_cases he71_89 : i<5696
      · by_cases he71_80 : i<5120
        · by_cases he71_75 : i<4800
          · by_cases he71_73 : i<4672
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
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · by_cases he78_79 : i<5056
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
        · by_cases he80_84 : i<5376
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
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
              · by_cases he87_88 : i<5632
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
      · by_cases he89_98 : i<6272
        · by_cases he89_93 : i<5952
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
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
        · by_cases he98_102 : i<6528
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
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · by_cases he105_106 : i<6784
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
    · by_cases he107_125 : i<8000
      · by_cases he107_116 : i<7424
        · by_cases he107_111 : i<7104
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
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
        · by_cases he116_120 : i<7680
          · by_cases he116_118 : i<7552
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
          · by_cases he120_122 : i<7808
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · by_cases he123_124 : i<7936
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
      · by_cases he125_134 : i<8576
        · by_cases he125_129 : i<8256
          · by_cases he125_127 : i<8128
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
        · by_cases he134_138 : i<8832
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
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
          · by_cases he138_140 : i<8960
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9105 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9105 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9105 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9105 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9105 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9105 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9105 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9105 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9105 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9105 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9105 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9105 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9105 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9105 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9105 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9105 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9105 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9105 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9105 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9105 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9105 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 37, newAt (1344+i.val)<9105 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1381) : newAt i<9105 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
