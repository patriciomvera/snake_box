import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8a8e28e0b9cfdb8a8a28d89d0269394ceb106081803a989d8173cc48185c99d16bc5ef8a322730dfc7df29ac2d50b4ca6389c425c1f6825f213825d217017421401722130697090c247091845f11b01560acc45c115445405442ae0de8378032c24c098424e09340c202f8146050c142 else (if page < 2 then 0x1aa46ac1aad5f21ac63008b9a2b7553844b8ad95fc57c15f154c95b50bc02ef8a4c1048bd62ee8b922ca8ad22a78a48ce14a20c5d8acca773faca714da4a743fa13678b8a2c88aca290206c8683adc8614abc6681a0d1133df865f3df505c8b1e2b18a9228f89d911611d0eac11e62c6 else 0x4b212cb8cfe2e88b3a2b98a591e15aed7cd44f514e44f11505a1914b5ec114d5f1960557f9795580e3308b10fab3ea8fb456a4faf3eb97923ec17ac8c062e78ae229536196ab5d04c7e322cc8c31f56743220c8a5c8e32e2e1cb8b57d55f457d8a09285ca082844a0628416e1567c6b5)) else (if page < 4 then 0x7649d8d6a35d8975099a0736d99c6e259896dedb1a6421b09641990469b5a6968958ff65d9771536177253717fe5dcd7765ffe34f8d3a34c8d0a3058bd22eb8b462bc8a657468d363048bea2f38baa2bb5ccd39c4ea539b4ea13ad8d2a3408c0e2f28ba62cf8aea29789fd7135ef92bf else (if page < 5 then 0x850619458f16386ac1aaf6ab21578535a4066de125845210d64f610a527d4b479a9d7d4ed53b84ec93ba4ed13b74ee5cc14b4d2d64b41c387c65c4e7dc1c4d7bf1c567e81f0b7d95eef7d2db907d21f4d7d25aa47d15ec366cdecc66c5ec566bdec079c5d417701bf6700ddb06e01b15 else 0x83f220787ea1f188c60958226094825e024809a02b809602a80b9fbc866dfbb7f0e19e866a21d88a9f857e35f94860a2127e461857cb9f2d7cadf33853df327cd5e3078d1e3778be1cc8791de077a5ddd77c1dec851dd6f8525d718521c7b71d1c738515c7785d1c7971e218a71ca142))) else (if page < 9 then (if page < 7 then 0x137c4de136c4d913404cf13344cc13244c813184c4130c4ba12bc4ab12a049760f183a60d982b609d817604d8015f957d35f297bf5e7577a5d257365ca57175ba96bd58195c54fe91f9455d0993fc8fb53b04e65365cc8e2e48a7c286886f1fcc6bd12283940bd0275042e20183ea202 else (if page < 8 then 0x2a14a7f251494024d491c246c9192460917245491424488f023a08e4238c8e223808dd23688d623488c722b88ad22b08aa229c8a4228089f227488e223088b222488321ec87a21e48741d4074e1d3474c1cac6ff15dc5461514544150c541150053f14f853d147050e14044e713984e3 else 0x3064bfe2fecbfa2fe4bf82fdcbf62fd4bf42fc8bd82f5cbd52f50bd22f44bd02f20bc72f14bc22f04bc02ef4bac2e8cb9b2c98b252c78b172c58b152c4cb0e2c2cafe2bd0af32bc8af12bc0aef2bb8aed2b34acb2b28ac62b0cac22b04abe2af0ab92ad4ab22abcaab2aa8a9d2a6ca8b)) else (if page < 11 then (if page < 10 then 0x51c146b51a946951a1466517945d517145a51654575155453514144f513944d513144a43f50d143210c042fd0be42f50bc42ed0ba42e50b840c902940a10274099025409102340890213fe4f293c64f183c58f153c50f133c48f113c40ee73b34df337c4dee3714db83094c233080c1f else 0x5f0cebc3afcebe55897ae5eaca7a29e55bf21ad6fd557c7f05b956e01da87611d8075f5b8d36a2df50794da09f43e592841fc47e54fd87eb397c7ea4c1921403dc0f63950dc136d0db31f847db1f646f01bbc2b105641530514141034a38a8e017f2587d56751f147b51e947851c9471) else (if page < 12 then 0x4430c184678d2e52608712320e7d506ccfa2e9889b34a12fb5050ba834a941a468cf2172f61bd8856240889e21e84c6219887220d73a612f73a21b47dda06f8049f1b8045c9572cdea872a5cac7a8dea064c5e9b64c1e9972a191c69c598664c991d5ba57995ba181060197c73fbd5c2 else 0x201992d6981a5f1b9802100740121f087bb1efc7b844050563d354b75dbd6f65954b2a5e897aa5e355ea5ff57c25f04051048558f607d824600980481b1365803d28160e58328e2237f8dfa37d8dee37a8de63788dde3768dd637300e540b3f00a3e70a14a36539fbd2014a2e4ac8812)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x67bde7d7b89ae96b95e887d6891a87a574301a86b74a89378424a38b4b1c16983f41613a44e327a39c7d69d20024c05e577e2841f3ecdc5f50ed7808e1154d3d58b2b2549eb46da9b6000cc57f6b51eb00480ceb60720ce64ad3a37b111441a292a95e051525744dda5f7638120692bc else (if page < 15 then 0x46983d6105442b070019b0bf81e41dd41de0699f78824e03b81059dc8235f807275ac6653de63867e0db7e5dba163d5bac6ebd9f167e5ebb7a55afd83fe0538136049760a0c782aa0cc82b5b3d66f5b5e7ac61a077e435d682da0f672d9bc6add9c27f85fe57f8d83f83220ca832db39 else 0x3a80e44211429d3f2c2920a4c0b71e794097e218ed820617e6bbd9fb81edc3f52ac87204b835983b1d795a7ccea46bc95b1dcd2fe21a878f05787a977514ae5245b3c50601df08dcf2215312fc50793de4f54b00011cd2b34a4216387421908552f74be13000da94170f603f55a8d1a5)) else (if page < 17 then 0x1735a8664b862a1dd1b6e15f5dae01ad6be777076f602e38c58a9dcb5ded6c35b3603a1008a150655e606ffc22c415cf4e44094b8564165657ad0583d3d71e52e51035b20ed90bb9dd328ad6c25bbdc177a1d3d74b0e16c01dc3986b1d5152828e2c39e8e6d45649f738692ef02d80b5 else (if page < 18 then 0x4b29af77314205035dc7c452082281fd7fa5c849ba8648e805dfd6012084c86209423f8e14e171dc082a20ad7a806b53d84f1c3d534e1c262bd539067d4f573ae8eb915e176d0ca566b7a19f7d32142485e1820008f19977ea1eb73b20ec90e9c9d01a305cb04909d62754e188e253d9 else 0x1910d18257c17b175866a76c86993f0ce277c742cc4b112ee1e053997c7064f57f44ea3211a99786a02226a54cb86599f37ddd82d7ca14756fc054712f48af22c0a942254bb9430d7f57ec9d65776deab7f38e194ec43db205ce6b070937d4dfc2c5315043833e54880f7939203789fa))) else (if page < 22 then (if page < 20 then 0x2e5e20a8665fb88825e927e605a13de11a1459204e525cf8f7735d8315f8698283d2f664bde4635adfd215f07894be5a010e74a16725dfb779109963b611475e704116b88d0e5e15142453c9a220797370725073020027b3880e1f1e1877c0478f5106408193f045902d641293e013af else (if page < 21 then 0x764d35174804151fa0f5387095682757fc7f892a356a1c9e4ac60ea67c1e45882177c0f094a831cc780442dfae07fa1006cfc6bf63c5a811ff44da3495e228360ad0037c2ca7e3de052f2c5796bfc8755144c215184f1b2a4c9537a356c130d0b2c2bd8bfc1b0dfbf7e0a19836c4db2 else 0x7db60bc7438c3601406c0684963a88dc4c15d958d4880e1787121ada2a5d0c2439588d76b091e86c5951623a01c8631a13695595362306ee78c989078b21ad610d8cd06b84203eb1f405948fb27cedc61399883710612dd1e7174c19411d835dc40e33019a9518dd8072512a44a812c1)) else (if page < 24 then (if page < 23 then 0x39c478535102be6f04a147a29ae6722dac31b051f26eed4cc66b0f83363d2bd88f60f983b91da5fc136b74a0c2e7831c4930a147476e8bb87798d4744c91f335198687c19ae71a141b86a684eb3654d7c77fcd8435e4d7a35d9fd979594c852fe239340cb952a18a1858997f17be97ed else 0x7720cd05fe578a3651dc207805861ff209c726d7f3699077151fd9fe7cc11db8e0a23e4d9859c027110544407f9090043209f83a009f019335b81ca2db505b1dd9292531d78c7930d2704a1a960aae01626b82ce0755b532865d7a6be12b974ad87c6328652092866319b45b50ab1ad6) else (if page < 25 then 0x14eca3013f17747c243da4255ab902ae23614a866f6b79de27749dbb82313a251cc9c281609dc81cc81810fc03409fdb3b47ad1ea47e8f93619ddc321f4ad269595a300f08690be464e7dd5b9d37bd77912385d777291a730b0610135c680170ddaf73b1c394df9dd135f49f81e552c6 else 0x8e449c8174ca0307e4a0413009c92eec96278353f83b80a95355ddab4fe4c6e178c61943f098e31945ad1de85ac2648c382569f1115e93fb28708044fdc61c4fd058b162880839bcaa539ece7018906204fcc3bf3178f0e1879d8b1875c9a5fd061f19a4c3a70cdf86)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x323d3dc7b45310537d73863612f44bd44fb3c0005b07b20460c64d750005aa321fc62a0540cee36051ea6431f3c16a93045e589ed1885305404469102987e669b5a1a278513f1edde1426991e953b5f1c07412021778d033f382560b7016a00e83b677885dc1881bc1536140a0c70257 else (if page < 2 then 0x3e823bc8ef1f628ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc27f23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef02078ef23bc8ef23bc8ef23bc8ef23bc8ef23bc162a3bc8ef23bc8ef1dbf1b445f333a85d470502947664bb9 else 0x8ef23bc8ef23bc8ef23bc8ef1f588ef1de48ef1c6b8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc685e3bc3b4a3bc8ef23bc69c23bc8ef23bc5de97d08ef0e318ef23bc8ef01308ef23bc8ef1faa8ef05a48ef23bc8ef23bc8ef23bc8ef23bc28463bc8ef11188ef23bc77423bc8ef23bc)) else (if page < 4 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else (if page < 5 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc7e8a3bc77fa3bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc44a23bc8ef23bc8ef23bc8ef23bc7c463bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef04ae8ef23bc else 0x2f163bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc08023bc8ef23bc77f63bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc))) else (if page < 9 then (if page < 7 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else (if page < 8 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc)) else (if page < 11 then (if page < 10 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc) else (if page < 12 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else (if page < 15 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc)) else (if page < 17 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else (if page < 18 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc))) else (if page < 22 then (if page < 20 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else (if page < 21 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc)) else (if page < 24 then (if page < 23 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc) else (if page < 25 then 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc else 0x8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc8ef23bc)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x25a11d968467b01780ac017d80bc05a02b94847652119948447480a404e009d20290138097380dc05e027dc05e027003ee029013801f701780a404f8408202100ce101080640238408202100fc1010807c0238404201f00cc201f00c8046100f80740231f08cc7c2237403a01b006dd00e806c02b6c07601f00df601f00d802fb00e806c017d807c03a01b8c8446c806402a009b202100c8056c806402e009b202100c805e100c805c0135c06e01f00bee01f00b801eb80dc032017dc032017003ee01f00c805f88144062011c402200d004d1008803c0138804401e009a204f008803e780bc03e00fbc03e00f003de01f007802e780bc02200f9e01f008803ef00f804401f7804401e007bc02200f005d1026804401b3405a011006cd008803400b080640220099202900c802648064022009a4032011004d2019004801720110048016900c802400f48044012007c8044012007,0xaa20a8c0a760a490a1c0a0609f009da09ac097e0950092308f608c9089b086d083f081107e307b607890773075d072f070106d306a60679064c0636060805da05ac057e0551052304f604c8049b046e0440041303e503b8038a035c032f030202d402a60279024c021f01f101c301950168013a010c00df00b200860059002c0000) else (if page < 2 then (0x1c40a2049008f10288134023840a204d008f1030814409bc40a204f008d3c2834f097d3c23f4e06701b80bc050027812808d4e06701b80bc04f025011801d4d08ffd036817409b840ba051026ed02e814409b740a204d022ed02881340976c09a04b005cf026812c0174908ce5026811400b4109dd0426f41097d042534108fd0423b4108cd0018008002080f80780380107f01f80ec06ff80ec06e01f9d847eec0f603b00ddd81ec07602bbb01d80ac0377607b01e80eeec07a03b00ddd80f407602bbb01f80f407737097cdc2533708fcdc2333603b00f8070037019009802d6e07701b805edc0ee037013db80dc04e017b703b80fc06fc4062029008f101880bc023c4082031017f101880bc053880bc0520118203101780a6080c405e02d9784a65e11f9784765e119978447881bc06202fde02f013803f780bc056027de031017803e5a129,0xa390a0b09dd09af09810953093d0927091108ad08490833080507d707a9077b074d071f06f106db06ad06970681066b0655063f0629061305af05810554053e050f04e004b104820453042403f503df03c903b3039d0339030a02db02ac027d024f022101f301c50198016a013c0126011000fa00e400ce00a00072004400160000) else (0xf207703380dff81e40ee037b88586e212fb884a6e211fb88467881bc0a20318103881bc0a30207103781b7f81bc09e02ffe06f03580bf881bc09e02ffe07103780bff81c40de04fe206f03380bff81c40de067e206f03580bff81c40de06bfa0710368137881b40ca04dfa0710368197881b40d604db48546d2127f206902480a7881a4092029f207103480a7c81c40d2049f206903280a7881a40ca029f20710348197881a40ce029f2071034819ec2141b084bec211fb08467081640a20218103081640a30207f030817ff817c09e01ffe05f02d807ff81840be01fc205f027807ff81840be04fc205f02b807f0817c0b601ffe06102f816eba151fa05d0268077e81740aa01dfa05d02a8137081740aa04dc205d02d8137c8164092019f206102c806708164092019f205902a8066c8154092019c205902a8067c81840b2055f205902b8127881840a2011,0xa640a360a0809f209dc09c609b0099a096c093d090e08e008b208840856082807fa07cc079e07700742071406e606b806a2068c065e0630060205d405a60578054a051c04ee04d804c204ac049604680439040a03dc03ae03800352032402f602c8029a02840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0xdb05d827c137b60bb04e826eec13a09b045dd827c13a09be106c8284133ae0b704b821f5c16e09f04bdb827c12e087cf057827c11f9e09f047821f3c15e091047e682b413a08dad04e823410b5a09d04882373412208d042ce824411a085ad04e82341173a091046822f24152091044e482a4112085c9048822410f020790388186040fa071020c081f40e20618103e81e40830207d03c81c6040fe071030c081fc0f20618103f81e40e37f0bedfc2f37f0b8dfc2c37f0a0dfc26f7f097dfc2537f08fdfc2330207f037817efa179be8506fa13bbe84defa12fbe847fe81ec0ea05dfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfe07d03d80eef2171bc8586f2141bc84def212fbc84a6f211fbc8466f21118103c81a40b30207903b81a7c81dc0ae037,0x948091908ea08bb088c085d082e07ff07d007a107720743071406e506b606870658062905fa05cb059c056d053e050f04e004b104820453042403f503df03c903b3039d03870371035b0345032f031902ea02d402be02a80292027c02660238020a01dc01ae01800152013c0126011000fa00e400ce00b800a2008c005d002e0000) else (if page < 5 then (0x1c20d10678327fc1de0df067f703781a00cf065023809ddc0de068033c18c08e02775833c19608bdb067832c1179e0cd065822fac19e0cd065fc83a41b20c9d9064831c113ce0c9063821f9c1ae0c9063f2835419a0c5e506a832418b9a0c906282179419a0c9062e082f81780b805802800810006082f81780b80580102020c10588287e817c0bc05d82c815409afb05d826c077f60bb05580eeec15609b01dfd82fc17603bbf05d826c0777e0bb05580efec17a0bb01dfb02f81700b7059029812dee0b704b80dfdc16e0a701bdb829c12e037f105882a4123e20c105882a7c41620ad048f883041620adc105882b4123820b105682a7c41620af048f883041620aff105882bc153820b105782b6c415e0ad054f782c415e0abb105782ac11fda0b105682afac1760af055f582ec15a0abbb05682ac117760af05682afa41620a9053f382dc14e087e705b82bc14f6e0af053821f9c16e0a9053db82a414e087b705782a414f010708304143c20c10508267841820a104ef0828413a091e1050827c123820a104f82768413e097047ee827412a08d,0xcad0c7e0c4f0bf90ba30b740b450b160ae70ab80a890a5a0a2b09fc09cd099e096f091908c20892083c080d07de07af07800751072206f3069d066e063f061005e105b205830554052504f604c704980469043a040b03dc03ad037e034f032002f102c2029302640235020601d701a801790149011a00eb00bc008d005e002f0000) else (0x8083fc1fa0c18083fc1fa0e1ff07d83bc1bf0107e83ec1bb0107e83ec1dbfe0fb07582eff41f60db05dfe83ec1d60bbff07e83ec177ee0e706b82dffc1ee0d705bff83dc1ce0b7f907b835c16ff20f707382dffc1f20f705bff83bc19e0afff077839c19fe20ef06782bffc1e20ef057ff83c41de0cff1077839c19ffe0f1077839ffc1e20ef075fe83b419a0adfd076839415bfa0f107682b7c41da0e5066fe83c41da0e5fd07683ac15be20ed0758337e41d20c9054f883a41920a9e90728324153f20e907282a7e41d20e5064f883a41ca0a9f9074839c153fe0df067827ffc1be0d704fff83841be09fe106f833c13ffe0e106f835ffc1c20df06dfe837419a09dfd06e835413bba0d50668277f41c20dd04efe83741b609df906c8354193c20d906a8267e41b20d7064f083641ae099e106c835c193e20e10688247c41a20c9048f08344192091f10708344193e20d10668247c41c20d1066f8834419e091e1068833c123e20e1068833f4419e0c9048f8834419e0c9,0xbc40b940b640b350b050ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x19009e048012003c010c004f024008001e00857027812002e00f0042b013c0900160078021f809c04801f0038010f804e02400f001c00878027012007000e00438013809003000700219009c0480120038010c004e024008001c00857027012002e00e0042b013809001600700215009c04800a0038010fc04c02400f801800856026012002c00c00427813009000f0060021380980480070030010c00480100026010808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f28197840c3be05fdd02eed816f640b3aa055d1028e681372c0977a03db1018d780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130a0058083f41e20e18083f41f20c18083fc1e20e1,0x92d08e4089b0852080907c00777072e06e5069c0653060a05c10578052f04e6049d04540418040203ed03d803c303ae03990384036f035a03450330031b030602f102dc02c702b2029d02880273025e02490234021f020a01f501e001cb01b601a1018c01770162014d01380123010e00f900e400cf00ba00a50090006000300000) else (if page < 8 then (0xc004f027008001e00e56027813802c00f0073f01e009803e01c0031f80e004c01f00c0018fc06702600f804e00c7f030013007e0200063f018009803e0100031f00c004c01e0080018c004c01cc080018f006002600e004000c7003001300600200063381800980270100031900c004c0120080018fc05702600f802e00c6002b81300400170063f815809803f00b0031f80ac04c01f0058018f805602600f002c00c7802b013007001600633815809802700b0031800ac04c0100058018ae056026005c02c00c7e02a013007c01400630015009802000a0031fc09e04c01f803c018fc04f02600f801e00c7c027813007800f0063c013c09803800780319809e04c013003c018c004f026008001e00c57027813002e00f0062b013c09801600780315009e04c00a003c018fe04e02600fc01c00c7e027013007c00e0063e013809803c0070031e009c04c01c0038018c004e026008001c00c57027013002e00e0062b013809801600700315009c04c00a00380189e04e026003c01c00c7f03000fc040009fc03000f0040009f803000e0040009f003000c0040009e002b008002c009d6027005801c009ff03f012007e03e0043f818009003f0100021f80c004801f0080010f806002400f00400086002400e604000878030012007002000438018009003001000219c0c00480138080010cc060024009804000864030012004802000430015c09002000b8021800ac0480100058010c005402400800280087e027812007c00f0043e013c09003c0078021e009e04801c003c010,0x11d8118f114610fd10b4106b10220fd90f900f540f0b0ec20e790e300de70d9e0d550d0c0cc30c7a0c310be80b9f0b560b0d0ac40a7b0a3209e909a00957090e08c5087c083307ea07a10758070f06c6067d063405eb05af0573053704fb04bf0483043a03f103a8035f032302da0291024801ff01b6016d012400db009200490000) else (0x1e00e004f01c00c001ecc064027809804800f7f030013c07e020007bf018009e03e010003df00c004f01e008001ec004f01cc08001ef006002780e004000f70030013c060020007b3818009e027010003d980c004f013008001ec8060027809004000f7e02b813c07c017007be015c09e03c00b803de00ae04f01c005c01ee005702780c002e00f6602b813c04c017007b2015c09e02400b803d800ae04f010005c01efc05602780f802c00f7c02b013c078016007bc015809e03800b003d980ac04f013005801ec8056027809002c00f6002b013c040016007ab815809e01700b003d800a804f010005001ef004f01c004601eac04f00b004601efe07c02700fc07800e7e03e013807c03c0073c01380730380073f81c009c03f0180039f80e004e01f00c001cf807002700f006000e7803801380700300073e019c09c03c0138039c00ce04e018009c01cfe06402700fc04800e7f030013807e0200073f018009c03e0100039f00c004e01e008001cc004e01cc08001cf006002700e004000e70030013806002000733818009c0270100039980c004e013008001cf805702700f002e00e7802b813807001700738015c09c03000b8039800ae04e010005c01cfe05602700fc02c00e7e02b013807c0160073e015809c03c00b0039e00ac04e01c005801ce005602700c002c00e6402b01380480160072b815809c01700b0039f80a804e01f005001cf005402700e002800e6402a013804801400730015009c02000a00398009c020008c0395809c016008c039e009e04e01c003c01c,0x11e5119c1153110a10c11078103c0ff30faa0f610f180ecf0e860e3d0df40dab0d620d190cd00c870c3e0bf50bac0b630b1a0ad10a880a4c0a1009c7097e094208f908b00867081e07d5078c074306fa06b10668062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01e5019c0153010a00c1008500490000))) else (if page < 11 then (if page < 10 then (0x1f00f006001e00e0040fe07003000fc0600207e038018007c0300103e01c00c003c0180081c00c00398180081e00e006001c00c0040fe06703000fc04e0207e033818007c0270103e019c0c003c0138081e00ce06001c009c040e006703000c004e0207f033018007e0260103e01980c003c0130081c00cc0600180098040fe06403000fc0480207e032018007c0240103e01900c003c0120081900c00398120081e00c806001c0090040e006403000c00480207f03f015c07e03e00bb381980ae027013005d980c8057013009002efe06002b80fc0400177e030015c07c02000bbe01800ae03c010005d800ae039810005de00c005701c008002ee006002b80c004001767030015c04e02000bb301800ae026010005d900c0057012008002ece06602b009c04c0167f030015807e02000b3f01800ac03e0100059f00c005601e008002cc005601cc08002cf006002b00e004001670030015806002000b3381800ac0270100059980c0056013008002cc806002b00900400166002b815804001700b3381980a80270130051fc0c005401f8080028fc06002a00f80400147c030015007802000a30015007302000a3c01800a80380100051c00c00540180080028ce06002a009c04001466030015004c02000a3201800a80240100051800ae054010005c028c005602a008002c0147f03000fc040011fc03000f0040011f003000c0040011e002b008002c011e002a0080028011fe03c013c07c038007bc013c073038007bf81c009e03f018003df80e004f01f00c001e,0x11b11168111f10d6108d105110080fbf0f760f2d0ee40e9b0e520e090dc00d770d2e0ce50ca90c600c170bce0b850b3c0af30aaa0a610a2509dc0993094a090108b8086f082607dd07940758070f06c6067d063405eb05a20559051004c7047e044203f903b00367031e02d5028c0243020701cb018f0153011700ce009200490000) else (0xde06d035e7023809f7819c04fa40ce027d2067023f7034819f781a40cf7c0b601bba05b00ddd02d812eb811c02fdc0be057b2057023dd02a8057a81740ab740b2055e6013b6013ae013aa013b6055fa03d01dfa03b00efa03b016c101e80ef901b8067901b80a6080e406fd402b28057a80f7d00afa025e402be80e7b01b80ced012801690128016d0148096b011ce023940475403a015aa01900af4032015b804ea013d803c0173803c00f7007801ee009003f802400f1401a005e2c703d846affe07e03c00fc07c0387f03f019c07e03e013b381980c80270130091fc0fc06001f80f8040fe07c03000fc0780207e03e018007c03c0103f018007c0398103f81e00c003f01c0081f80f006001f00e0040,0x88c086b084a0829080807e707c607a50784076307420721070006df06be069d067c066806540640062c061805f705d705b705960576055605350521050e04fa04e704d404c104ae048e046e044e042e041b040803f503d403b303940382037003510331031202f302d502b4029c0284023b01f201a90160011700ce009200490000)) else (if page < 12 then (0x2e008003881a00c204f01800be020c104f01e00e006000f5c00f207103701a00c205001858010006102f01700a00208003841820be05e02e013e040a104f018008001e00e0062e416e04001400625c06e01f00c005e02a0135f80fe07a03b01c40dc06101f4001fc0f407603081780b005001f00830416209e03800b005001ec1058827813002c01400780316003081780b80580280082f007903b01d00e205801c5f80fe07a03b01b80bc03ec105882780e002e014007ac007903881840bc0580280082fc08003f81e80ec05e01f5c010007103601a00a0030b401c00d20660320120051bc0be050027c134096fd07a8357f41ea0e5fd07c83d7bc1da0ebf7077839fa41ce0c7ef074839fac1cfce0e5df06b825f7c1ae0c7d906b825f5c1ab7a0bb056e082f4177f20b905bdc82dc153820b905bfa02f01700b20520253d412bea0a5a504adc8256e414bca0ad052d6829410bca0a9052d4829410b5a0a9052ea827412b3a095042e582341172e08f043e2829410b8a095042fd03a8157e81d40cbe40ea055fa07903af7039fb03781af681ac057b40d604b,0xcca0c660c0f0bab0b540af00a9a0a5e0a0709a3092608d0086d081607bf0768071206ae0657060005a90560053e051c04fa04d804b604940472045d04480426040403e203cd03ab038903670345032302da02c502b0029b02860271024f022d020b01e901c701a501830161013f011d00fb00da00b9009800770063004200210000) else (0x10007f03d01d80bc03e010007c034016dc06682f013a09a042f5036819c0cb0457503681980cb0455740e405a02b015002569011004801400600254404401200500180090d01100480140060025f40e803c01c00c80480149781d007803801900900296103a00f007003201200523e07401e00e006402400a6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0c002070237683800c1b68d620d602b6b0343833809d6a0afe09c00e74038a83a81cc06a03372c38b83980cdc58dda0e40326b03438330099d58e820f003875639683a80d5d00e2e0ea0355540450210014004aa808a043002800da20cba0c802476907e03e00f8078ed60f803c76839f83c80e5d5c1e4072e202eb8803ae202db88036ed60fe03f76b07e01f38a1bb7581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315feaa02181080060025f810007f03d01d809e03eb882dc0f207403881b80b003e01b80c005e02a9d01e807c03c01d80a8035dc0cf05f02bc1520a6048c001820be05e02dc140040ce04f024011e08a0434001e20ec074034015f1e02780f804001f00d005a3c05902b80f804001f00d6082dc0820378f01780b603e01d808003e016,0xdfd0d800d370cfb0cbf0c750c2b0be10b970b400ae90a920a3b0a0909d709a509730941090f08dd08ab085f082d07fb07c907970765073306f406b506830644061f05ed05c805b2059c05860570054b0526050e04f604de04c604ae0496047e0466044e0436041e040603c7037002d80281022b01d4018b014100ea009300640000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0xb805802a414c0a40447402e01600a90530293e01d20e60720320151d80bc05802b414808cec05e02b41540a40467602f01600ad0550293c01da0ea0720330159720b703c01000310007e83e81d80dcd620d503f81840bf55003e0110078013c01980c803081440237e04001fc0f406102b80f806f7e04001fc0ec06102d80f8077d58e0607d036819805bd00e077804001e40e807103380de5c03e01b80c005e02a008801fa01b00d006483181891e01f00dc04001f00d004400fc409b01640ae0410134b009a03c01800b4054024f107582ec1600ad0526c02e014009904b0253281760ad04e8238117c4059de010007d03c81d80d0038ff07883841bc0dc0668282000fd07a03c41b80ad9700f806e03001780a805200eeac70307201e40d4069014c001e20ee074038415e091e2010407fd00dda06a0330193811ac7880c5022cb80dc03e01b80c005e02a014da604e0072d30260031da0eb05f02c015e0a6ee05f02c015e0aa0477702f815e0aa053023aaa002800c0048c018409203800c8050023b80bc050027413408ccf05f02c015e0aa053554042802800d0007903b01d00c205e02e0160070020ed610106081f00f1c406082ff701780a004e826810b7c04001f40f407103280efc81d40e405b82a414fd58e06071037819005f7004001c40d006502680c00237e04001fc0f407103380f806fd58e0606a0330193ab1c5c1ca07103780beb807c03001740b40540264b80dc03e01800bc047d58e2e0e503f81c40dfbb0d5f0007f03d01d80dc03e01c00dc06402600b5e010007d03c817c0ae037,0x123011e7119e1155110c10c3107a10310ff50fb80f790f3a0ef10e8d0e290ddd0dc50d6e0d0a0cc10c5d0c130bbc0b730b2a0ae10acb0a740a1e09d40970091708c0089d085e0846082307bf079a0775072c06e3069a0668061105c8057f054d04d00491046e042503ce0385033902d50271023201e6018f014500f900e100570000) else (if page < 15 then (0x2e008003881b80d805001847807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c805802800888014006002000880300110007e83d01d60bb056c001fa0f407883ac177f20f607283601920b88003e41ec0f406482e38417009904b02501110007e83d01d80dc05dc001fa0f406e033415be80dc06c0354188094dc05e02741340940466702b812008f045021a000e106f03701a00a08003841bc0dc06c0342020fe07c03c01c00c0fe07783a81cc0ce05770030014209e04c024310148094046022010be00b105702b0150090f006002c415c0a80487402e01520a60520223a01700b00548290111ec0ee074039c18c0a6f407603a01ca0c40527603701a00cd0620233b01b80d006683281890007c83d81e80e805c4001f20f607a0360171f20f607a03a01b00b8fa06f03701b60ca04d7f83e81ec0ee06f02fbf41f40f407603701790007f83e81ec0ee05f4001fa0fa07a03b0179bc0be04f826812c08ed0058024411c08c0445f02c015e0aa053023bb817c0b005782a814d0007883b81d80e80687f037c1b40d6067027a5806c01800b405400ce806c03401920c40447403601a00c90630223401600a00488238111a00a00488238118088d0058028012208e0466802c01400910460222000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b0c804c02401120860424001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817d7c0a004f826812c08e,0x12ee1297124011e91192113b10e4108d10360fdf0f880f310ee70e9d0e540e0a0dc10d770d2d0ce40c9b0c520c080bbe0b740b2b0ae20a990a500a0709be0975092c08e3089a0851080707bd0774072b06e20699064f060505bc0573052a04e10497044e040403bb0372032902e00297024e020401ba0170012700dd009300490000) else (0x2f207603701a00ce0460134a40e806c0340194088024bc81d80bc05802b811802d7f02500a803400e006002e3207a03701b00d604a01547409402a00d003801800b8f812805401a007003001741022009002800c00400163805c01d808003e01d00a5f80fe076038818409e03e8003c41dc0e806802b7880d4066032018a084fd07a03c41c20cd05dfe83c41dc0e807083379419a0bc05682a8119ce0c905b82a4148088ff07e83b81bc0c105df883941780ad0550247841820bb05782a4081820a1030007803801893019805c028013801a5803b01780b405200cfd07c83a01b00c1fd06a828013a09ae2033c09f0007903b01d00c205e02c01400700208003c41dc0e8068030015c0a804800c23c05e01f00dc04001f00d00663004901c008003201600a5e010007903b01c40ca038bc02000f207402b80e002f18030815c06e02000c8052300370100064028011003c700f605b01e008003a0148003f41e80ec07082ec13bc20c105f02e015e0ad0204001c20c105f02ec132040ff06782f813e09a04b023afc07f03d01d80e205e01f4600b003800c8058028008a401a00b005002481100116803c01a40cc06402400a2a007003001440980480085e010007903b01d00b0038bf02000fe07a03b01b807d7c04001f40f407403600f2f808003e81e80e805c01e5700c005d02d015009801c86013005801c00680280096004001840bc0580280082c008003081700b00500104a00d003801480980480089401a007003001480980492803400e006002901200225003801800a404c0240045e00f207603a01a00b0038bc02000f207403401600717804001e40ec07403400e29806c02e014009a04a0065f810007f03d01b80bc03e8f017807c01f00d005801d1e02f00f804001f00d003ae008003881b80d80680285c010007103701a00a0030,0x150a14b3145c140513ae1357130012a9125211fb11a4115a111010c7107e10350fec0fa30f5a0f110ec80e7e0e340df80dbc0d990d1c0c9e0c3a0be30b8c0b350ade0a870a3009d90983092c08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 17 then (0x4600aa04901c0080032011bb056828013a094045dd82b414009f04e8216aa04400a004d01780a40400118003081780b005001c008003201600a7101e20cf05782b411d1802c012407002000c8050023aa0cd05d828013e09daa802f008803c009abc1c006002d01580a9f20d5066832413bc08d5e013e046af039f6a381f703781a00cf065021c09dd80e106803341940ad04ef6a35781c80d40660326b102d01580a9ac40fe06102f8153e41ec0e806a83241711e030816c07c03b010007c01dc08d5e07902d0164033e00c004001d00d005002200e0060023f41c20de06c0340141fa0f1070836013a0919401c40ca03801800a401174c15802cba60a80145fb05700bb1b830008197c190048d120ce0276890660132fc02b00597e0150028db60da02d65c06001031a02b805dac41ac0d402b0152e882b015002c0144e80d605b01f00f007600b8003f41e80db05d82763c06102b80f806e02000f806b811abc0b405602a70236183540b4056fd07883841bc0dc0500247f01e00ea07202f01600ad0550292f808003e81e80f205c01e5e00f207603a01c40b00378003f41c20de06c033c19b55023c03e01b807c03401900880123c03e01b807c034019008803b8417809d04d0250119c40608106f008003c81d00e204900cca00e206701b80c005202497013c07c03001780a804d280388194070030014809a800c004001040760370185e00fe079038812406e01994012407003001480980497804001e40ec07402480e25a0440120050018008002ca408802400a0030010005,0x11e3118c114310fa109410170fcd0f690f200ee10e950e590e340e0f0df70da10d4b0cff0ccd0c8e0c450be10b950b1a0ad10a880a310a0c09e709c2099d09780953092e090908e408bf089a0875083607f707a0075606f206b30674061e05ae0557050004a9043603d203890366030f02b80261020a01b3015c010500ae00570000) else (if page < 18 then (0x5e010007f03c81d00d0037e203f41e40e605802b4119c407c83c81d40e405f02a412d18030815407002000c802230038010006402c011002f101f2091e806ed03f81bc0c802fe204d80fe06701f00e0052016fd07a03ac1b80cd05deb107801c34483f41f40f407582f00c205d02df1025011803081240600290100067880ff07c83c81cc0e406f033e5c07103580f8076030017809b5881a80cc064d6207d036819809bc403f81e80ec06e02f00f807002600b6b103f817c0a801fe202000fe07a038819c07c02900b5540148064014009eae6b1d62023d62013e204d825c06701c00c005e02a00b71026c06702b80e005e016eac70303e81c40da066a0038018008003201600a004401c008be01f40f407403601840797c04001f40d805502680f3e01800bc054026010007c0340160077100fe07d0107883ac1760ad05202472f071018009c0200072f808003e81c40b604d01dfc832416e0af05482901112e03881b807c03701780a80538d015c0a801b809f1b174415c0a801b809ebf0240021ac41c0060e2046406002d012008003a0190066af07001fc0be054027e682f01600ad0550293e41ca0cd06482b7811abc0fe05f02a007eaa071007801f00e8064022009eac70303f81c40de0648c015c09203701000640115500320110050027e41ce0be05b82c812c087f9073833c1920b7057fc83b81ce0cf06482dc14d8d8ba20ec05d80b8058028c680ec05d80b8058028aa8110028013406002000c804401d6004001840aa05002680800337004001fc0e206b02680c002355022004f02680c0040019008d54026804401a006b002000fe06102b8140040019b002000fa06102a8140040019e806ed011f3e376df010007d03d01a40ca03c,0x13e3138c133512d1127a1223120011b41150110710e2106f0ffe0f9a0f360f040ec50e470e080d970d580d400d280d100c9f0c480bfc0b800b290ad20a570a2709de0992093b08e50881084207f607d107ac073b06ef06a6066a061e05b8056c051504d60480043703e10388033c02c902650201019b015c00f80094006f00570000) else (0x4a00e204901c00a4048011b001f40e206102b8134041ac4388129030807c0340199400dc060029012006400f2801b80bc05a02900c8046e0080038819409a029008f101e40cf06082b413e09dc681c407e02e00e2031008cb80fe06701b80c005e02a9401a006e03001780a4049f20ee073833c1920b7054c7009a03b010007403200bbc02000fe07903a016006f7803c81d00e206102480e23005801b808003e01900a5f010007d03a01840b603bf6077039c19e0c905b82a6000e206e02480a404c011be01f40f40710308136e807101e409d00f00435783800fe05f02a007eec1600ad0520274117f20d7067832416e09ff907a039c1b00c905bc600c205501b807c0337803e81e40ec058020ff83c41d80e8070833fe41920a90530290111fe0eb06783341760ade7e0fe07e01f80f9fa0e50668324153d041e00c00380103880f204f82741239781800900200042e9026012001800855504f026003c018ba409e04c007803174813c09c00f0072e9027013001c00c5a7054027805001eb4e0c0057010005dcfc1f80f003e01c3880f1070830415fc407c8384182099e204001c20c104ef4030415a0a90537101c20c1058703011c001820bb04880ef8807601c00c005e026010007c02c00eec06801f00dc06403001480980480168003881940a004d01c00c00520268801c40c2030010004401c008bf02000fe07603701ac07c03bbf02000fe07d03b01b807c03b9700f8076030017809802200be2038010007103000c005e01f9701c40d603e01d80c005e00efe07603881840b004f01f00830417c0b805782741220408f017807602000f805801d7c04001fc0fa07402680ee5003801800a404c011002de010007d03c815c06e019,0x13c71370131912c01269121211bb1164110b10b4105d10070fb00f590f020eab0e540dfe0da80d5e0d120cc60c7d0c340beb0ba10b570b0e0ac50a7c0a3d0a0109c209850946090708c80889084a080b07cc078d074e071106d40697065b062b061305d6055804dc046c040803a4034002dc0278021401b2015c010500ae00570000)))) else (if page < 22 then (if page < 20 then (0x1748b4e09e011007bfc1e40f10778393fc1e40ef072033fc81de0e406782bfc81d40e60726c83541780b80590293f81e00ef06702baaa071025e03001680740320119701fc0d603b01b80c005e029b802000e206e03281400610007903b01c40dc06502800e00610007e83e41ec0d805c7f83f41820b8050027c0817004001e40e206e02800c00530007e83d019a0ad04efe83e81bc0db06783341350006102f012407001900a0046fd02b01500710188046c008003081780b805000cde010007d03c81a00ae038cd05d828013e09d042f102000c10505d204c02400c2041010c001e20e50680314161fc0f207102480dc04001900a00463005802480a404001900a5e010007d03c81a00b0038e805c02c015a0a90444400e2050014807c0320110076b103c81680b2019f405e02dc1640ad05482538810007f83e81c20cf057f101fe0e106082823007902a80dc04001f00cdfa0528214058028d6207f037819005f3e0910478197400f806e03001780a80520240075d82c015a0aa0520232c008003081540a004501076a35781fc0e206f0326af07f01c40de064017f1507f03f00f807103780bf811abcaa81c403080c005e02900f8066000f207603a01a007c037019009802dac438817e04001fc0e2066032017a800dc06002f00f8064028011004756381871028208003e819806002daa812e01f00dc05e02a014804400955025003801800a404c024008802a000f207603a01a00600290130093c81d80e806802c00c00520260124001840ae05001b807c032014c205701f00dc03e01a00c8052aa04a00600290130064014006bf00f907382e016e0b005680a2aa04600b00370100064014008e201fc0e206701800a40480169701c40ce03e01b80c005e02ae201d805e029010007c02c011be047010007d02d80ec04001daa80e1054826412c01d00a801aec0fe07903880ec06e02f014f603701760b0056827411803b,0x160915ca158e1552151614e7149e146213fc1398134112d11287123111cd1183112d10ca107e10270fd00f870f570f0b0ec10e520dfb0da40d5b0cf70cb80c620c0b0bce0b770b380af90aca0a5b0a1209bb096f092308ca084a07cd075a06eb067806050592052204b3045003ee0388032202bc025801f40190012c00c600630000) else (if page < 21 then (0x4a006e02f0148090022008d621c403e81e00c0020e202000f206803080c005202400c8046aa04400a0030010005c02200800255507e03000f8040fd07c83d81d00c18003881b80d005001c00c005202601247009a03b01000740340198003f41ca0dc06282f38183c00e1fa0f107703a01a00b08003f81e80f207402f016007c037d6207903501a4093fa0f406c035419a0c904a6b10a081f40f206102d010406fc407e83e41ca0d5060f903a81920b805b82a414c0a40447101e20c10506b10e203fc1fa0e1e0607203501980c910028013406002d010004401dfa0e106082f81700a002071007e01f8c012406e02000f80640297004001e40e204f02480c005fc405f82bf8817903400c005202000c8023b01d00e506e03601aa0c4e2037813e09a04b023a000fe07c835c1920c005b8047880e406a033018a084e203e817c0bc047822e3005802a80e004001900b71015c09e03c00b803c010b002000c205e02a8140041c405f827f880ff05fe3406f033c17c09f04b00b80392c01e00bc05a02a00880163c03b017808003e016005fe83c81da0e6056f9039019e0be05782a814c09faaa0ac04f00b003d740120010f207603981b80cf06683241197481820a100f00700315541900c00240102aa838013c06000f55507003000c005402055506002a0080028aaa09e04e0078039740130018f2073039019a0bb05802b4149da8b4e05a02b0152e8027803d74013801caaa0c004e010003955418009e020007bf81f80f90600047fc1e40ef07202bfc81da0e606682b7c81e20ef072033ee8169c045748b52022,0x124711f011a4112610b3107410380fbb0f640f1a0ef50eac0e3c0dfd0da70d410cf70c870c570c180bd90b750b1f0afc0aa50a410a1e09ba0964091a08b6086c082207cb0774071d06fa06d70671061a05c30587052404e504c0045d041103d203930347030802c902a40241020201dd01b80179013a00fe00c20086004a00250000) else (0x7101e40f105782b7fc1f40f607903901a80cf05f7101e409f04e8266e803fc1e40df06a007ae8026006e02200b8028009c407c83c81c20c0008e48244114089f207703901bc0d4068033c19208e0277101fa0f907903c6e807101e401e00e00437687101fc0f907901f80f8060f2072033c17c0af0550298109c407e83e41e40e1f207083741ac0cde203c815e0ad048f903841ac0bb05002741197401820a100f0072aa830015c0400175702780fe06102f815005d5e09f0478213880f206682bc14009f04ed550600260080018ff07903841be0d4ec05d82c015a08c04367827c11e084ff07d03e41e40e105f02dfc81c20df06a033f2415208a044f283341920b805482741159a0ad046821b3c12208f04257e2aa804bfc1e40df06a027f3c15e08f04279037c1a80cf04ff903681ac0d48a0430213c81a80cf05f02ec14009f0425802800e006002000c805002200e0044b80dc03e01780a805200eb802000e206e0360140053f40ee07603ac19e0cd05574839c1bc0d0067832809dd00dda07103501a4053d20e705f02dc1600af0557101820b0048dfa2e882b0150025e204d80d206701f00e002d2e03880f805e02a013003bab1c0c23e07d03c81d80e203b01c47009a03b010007c03a014d5e0e003501980c80609701b807c02f01500980238d8ba20ae054010406374813c09804801040432e01f00c005e02300771028004101e00c0041bc0be050027c134087e0067030013c07f02f8103880fa05782b4135fa0f905d82e01640a404a5f80fe07a03c81840bc03e01bdf810007f03d01e409e03e01bde00fa07903b01840b0037,0x1297125a11f711ba116e111510cb109c101f0fe20f960f300ecd0e900e540e170dc10d820d430ced0cbe0c670c280bec0ba30b740b1e0ae20ab30a5d0a2e09ff09da099e096f0933090408e2087f080307ac075506ff06a9065d060705d70598054104ea0477042003d4037d033102e5029b0251020801b20175011f00bb00570000))) else (if page < 24 then (if page < 23 then (0x10007903b01940600290134600c204901b807c032014ed61c4078830415a020e2047803e019008802f8419e0bb04f8258123abc1c007902d0164033d80bb05802bc15a0a4fd06682b41540a40466e033415a09d04d0253f41e20ad0550244119c407c83c81e20c0008f8030015c0a804800c77015a0a004e82501237c03e81e40d805b020f101ec0b8054827c10fc409701c40d602f014e002781300900308086f007d03c81840ae037e203fc1fa0f90797101fe0f90790307f41f20eb06e03071a0710150041018f3f07c03c00f0070c0056027007a03be203c81c209d04cf4107c02780f001ee203f41b60aa04ff101e40af0568246aa83c013c07000f55507803000e0040e203c81c209f04ed55054027805001e8003841bc0d80680277b587101fc0fc01071007e02fc680ae0540240063dac3880f106082f0160020e806c034019e0c90548228109c407882b4153760b005782b414808cb802000e206c034018405e011a003e01b80bc054029010004401c008e203e81780af04e822ee90278130090030808402174013c0980480086e80270120041010fe83841b00cf064828013f74013c09c0208086e80260120041010dd204f0270120041010dd204e0260120041010c001fe0f207883a01a00cd0587f83c81e20e106c0334141ac438814107f838410007102a01072f850410005e02a013c09a041e203fc1fa0f2078eb10e20204082020cbe0d505082000fa06002c815008202000f6b10e205042000ff07883701a00cd060027810007d03d01e40da06a033010403c01cd620fd06a034019e0a003c8164033fe0f2072035019e0c9048821009dcfc3880fe07c83c818007e03e01c3880f207603901600ad054eb10e201f00f0070,0x13cd1377132012d4128a124111f511ac1163111a10d11087103e0ff50fab0f610f170ece0e840e470e0a0dce0d8f0d500d140cd70c980c5b0c1e0bdf0ba00b630b240ada0a9b0a780a3909e0097d094d090408a0082407da07810742070306ad066e062f05e30597053304dd046a040403c7038802fb01ec017901090096003f0000) else (0xe203d41de0af05682778814002080c0041da8d5e0f00386b10e205040fa07903881932f030013c0980480087f419a0ad055029013b1801c00dc04001f00c8050011c0cc6a1c407881f40f206503080f803e01900a8046000c205e02a814007002000c805a000fd07d035418a0bce506282f01700b204a6b10e201f80f8070dc05e02ec13a094046022ef016007c038010007c03401900b0053f01e00e006002040fe040e805802a414c088f907b03d01d00d8054e362e882b8158041018f6a3a09abfcef808003e81e40be05b01e00ee3805c02680ec04001d00c804758955029c0ce04201b80a8050027813403e004c005d82dc10007f037017808203b01b80c005fac438817e09702dc10007f038819006002fbf047817607f03881b80c203b00f806402d55029c0ce03701780a004f0070034013d58e0612e038819007603701800bc01d550230030014809804001900b0050015b80a003e01b80bc05202000c804401d55025008501b80c0052024008802a3203e018008003e016008802c0117481780bb05b827813406102080868013c06e03000f80640280110044001f40f406c02680c005a02400ef40376871010007f03e80c005e02d8003c81d80e8058010006402c014bf02000fe07902f016c076037d621c40a081f40f207102a01075887102f817803e81e40e2064fd070835c1a80d006783241416003c81c40c205b02c014004155038812e09400bc0520110037101fa0db05f028013e09d045d001d80c003a0190088038017ac42000ff07703901bc0bb05beb12aa07102fe07f030807c033c403700c005e02000f8064017c409e03e01780a80400110047101fe0fd079028013e09d0475e010007903b01d00c20198003f41d80dc05002741350007e83b01d60b00568232f008003f81e40c205501bf9030017c0b7050027c133bc0bb05b828013e08e0426f033c1760b7050027c10955038803001780b4052011aa81c408f007c032011004cb80fe04f01b80bc052011b801e40e206c03080a4023c403b00bc05201f00c80478811e010007c03200e005f101fa0ec06e02b413608c,0x181c17d217951763170a16be16751611156a14fa14b01467142813d21356130012c4127b122f120a1202119e113a10a010090f7c0ef10e710df10d710cf50c820c110b9e0b2f0abf0a4c09dc0978091208ac084907e5077f071b06b9065305ed0589052704c3046c041503be0367031102bb0265020c01b3015c010500ae00570000)) else (if page < 25 then (0xe2030015e09c01e80438812e08f01b80bc04f01f00bc05401f00d7101800b0057810005802800876b0e203fc102071030f101600af054c7807c03b010007c03a01600768707e03c019807003680b70017809e04e82681300940480233880f0060027813809804801c008003c0026b10e203f81f80f80787f03e018009003b810006e0109701b809e03701800bc054011e203fc1f40e4067833414009d0467102000ff07e83e81dc0cd04ec001fe0fd073033417609dd606682ec15a0a004ec001fe0fd0728370177c0c0fa07b0330190077c409703fc1fa0ef06783000e0040e205e02320ff07c03c01cc0e506f033c1800b805702a40f207103701840800300100067fc1f00ef06783001737403880610108067fc1fa0f6070837817c0bbed46af03c81c40c803e01d80e006e03001780a4048016eac6b10e203e010007d03a01c40c803e01800bc01d5f838811e01f008003e019007001800955025011801b80c0052026010006402c00aff06f02ec13e09a04b023b1a02b8150071018e362e882b8150071018f101fe0ef0678300063f80f006002b80f804001880a77819e0be05b827c13408a0427101fe0fd07303941600ad0548277c015c09c04c024006201c00c6002b8138090038810006201ce506482e01600ad054822ae008003c81c40dc06c0308126e9046013c09c04c00e006e02201000780140080025d004f026006e017a003e01800bc054026010004401c00c9401c40ca0380148098023c407e83ec1f20e606c03241700ade203f41d80e006002b414209804a8243880c00408184080023ed67563a0871010207f030d55060024008001200871010007f03c81c40c20300148064023c408083f419a0c10568277ab1c0c2e008003f81e40e206c02800c3a0871018209e03f01e003dc407802b815009e04001f40f207002e013406001e008f101820b104f00b005001e00875638185c010007d03c81c409a03001780478808003c81d00e205801800a4040019008f101980c1050027c13bc4070030414209e04e0263880c10548246fc08003f81d80e206b01f00ee000fd076039819a0bb04edd00e20300122041010de010007f03c815406e019e046af0e203f414009d04d01840bc05d028013404001900a6b10bc03e010007403881a80c8037,0x1a1419ca193f18db188f185f17fb17a2173216a7165b15f81594152314bf1468141f13d51389131811fe11b511761120106c0fc50f450eb80e620e230dd70d8d0d2a0cc70c560bf30b900b3a0ad60a2f09f00974091d08ac082e07e4078b073f06c1066a05ea059104df047b03ee0363031902c20292022e01d7018b013400730000) else (0xcba5fa0e203fc1f80de06082c015a0a9050824010007102c014007a02f01400478808003c81840bc05001e8080033c407e030414007e01e80a0032011e2040418207f01e80678807701e80c005202000c80238810107e830407a019ba40c1050824003c01c00870235787102fc11804001fc0e206e03080f4040019dda1c407f03801820b003f00a403dfc0f8078038015c0a804e02000f407401f00dc05001c00cf101fc0f007603041600af056827efd07101820ac054028007b7e8ba20c105880b00517403880cc060828003c01ce2030407a021e204041fa0c1056828013e09de203841820a001ef1018203d00ff1030813c07c03701780a804001f00d0047400f806e03001780a805202400f80478810107e03041600ae03f01f005de40e206101e80dc05202000f80675785f81c008003f81d80e2066032017c07c03b00ff903880f406e029010007c032011d5e0e004001fc0f407903a00f806e02000f8068032014e206801e80dc05202000f806402300079034016007a037010007c033c404001fc0c203d013808003fac41fc0f803d01c40b203e01b808003e01a00cf101820af054de01f00e006e029010007c03401900a0047880f106080f7f81f00c105602a014209803d00f806e02c0140070035fc0f407903080f806e02000f806802dc404c80f758955038808003c81c40c203d01800a403e011e202b0138081038818407bf00dc06002f01500a404001f00d0058023f00c005e02a013008003e01a00b0046000fe07a03b018407c02000f806802de40ec07103080f406002901370030416209c03000b005001cfe07a03b01c40c203e01800bc0540268003c81d80e203d01800a404dd58d621c408f81e40c203d017807c023c404001fc0dc06101800bc05401f008de00f207603881a00c203daa811f028013407c03701800bc054020008803afc07f03d01e40c203e01b807f880fc06002b40e003d0146b032e98d0aa81c405701c40c203d014807c023c407e83b015a0a104e826f880fd06002b4100079038818407a02900f8047e41ca0bc05c02c815a094d621c407002040f8070d626362e8955038817f05682000fe06101e80a403e011d626362e887102f00ad04001fc0f206101e80a4023ac438808003c81dc0d006101e80c005202000ff1015a0a9048f101fe0fd07a835019e0ad,0x1aa819a6193518c4187a181617cc177316cc1659159b152a14d11485142c13fc1398135b132b12a2122611b51146109f10300f7c0f0d0e9d0e390d9f0d6f0ce60cb60c050b890b660acc0a7509ed097208f50893083007b4075106d1065305fc056204fe04a7040d03b6031e02c8027c01c80121008700570000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1660 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9105 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000009000000040000002000122020001000100020000010100002000810000020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9106 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9106 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9106 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9106 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9106 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9106 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9106 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9106 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9106 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9106 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9106 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9106 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9106 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9106 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9106 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9106 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9106 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9106 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9106 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9106 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9106 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9106 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9106 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9106 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9106 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 60, refAt (1600+i.val)<9106 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1660) : refAt i<9106 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9106, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1660) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9106, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1660
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b81af8096e0202025b812d80ace076602b3861d80ace02ca02b384c180ace194602b382f780ace075e02b3819180ace038202b3849280ace068a05fa812dc04e404b70aa5012dc32cc04b70639012dc154c04b7020f012dc1a7404b7054f012dc18dc04b705b3012dc0cbc04b7025f012dc08e404b70205012dc0d7c04b70cd5012dc289404b7061d012dc188404b70625012dc18a404b7062d012dc1aec04b70865012dc155404b70631012dc0bfc04b70633012dc1a7c04b70cb9012dc23b404b70551012dc212c04b707d9012dc0d6c04b70543012dc18d404b70cbd012dc338c04b703af012dc0d2404b70149012dc2e1c04b70197047f408e60c72023982aa808e6041e023982a9808e619aa0239834e808e60a9e0239831b808e60b6602398197808e602720239812f808e6144a0239830e808e60c4202398312808e60c5202398316808e60d7602398432808e60d3e0239831a808e60c620239817f808e60c66023980be808e6197202398476808e60aa202398425808e60fb202398552808e6196602398359808e606b60239831d808e601760239805a808e6016e023982a1808e60a76023981b0808e6075a0239860f808e6078e02398036808e607860239810f808e6197a02398498808e60142023980a4808e619420239847f808e60646023980e1808e60e46023981a581e9a00db01010036c05f400db009f0036c059400db0ca30036c27ac00db05ef0036c01b4047308e3011cc0704111d01398107804e619aa0139865c804e619660139831c804e60aa2013982aa804e60c760139831a804e60272023981e0808e6079a023981e4808e60bd202398117808e606060239817f808e60786023981e5808e6130603ce809cc2f64027302b3009cc08e40273025b009cc0cb40273020f009cc0d6c02730cb9009cc1a7402730cb3009cc18ec02730639009cc02ec027300b5009cc02dc02730551009cc155402730635009cc304402730871009cc2b5c027309d7009cc2ad40273013901b1c0f7c06c703db01b1c0f5406c703d901b1c0c0c06c702ff01b1c059c06c703dd01b1c0f8406c70c6901b1c06e41505013985ec804e604b60139834e804e60c7601398159804e6182201398438804e613ae0139855a804e615ae013980fc804e604720139866b804e6065a01398107804e606b60139866d804e6197201398659804e60c720139805a804e6016e013982aa804e6065e0139831b804e60c6a0139811b804e6183e01398630804e603d2013981fc804e607f6013981e9804e607ca013981fb804e603e601398353804e6020201398033804e6101e013982eb804e6067a0139809c80d8e067e05f88159c096c0567020f0159c335405670cb90159c18dc056705b30159c32cc056706390159c1544056705530159c15540567054f0159c18ec056706350159c0ec4056703ad0159c0eec056709330159c0edc0567022f0159c08dc056709e70159c0c0c0567061d0159c211c056703af0159c0ef40567098301dc408e604b602398107808e619aa02398659808e60c72023982a8808e60aa6023981b1808e60566023981d8808e60472035e81b1c0f0406c7023901b040ace17b202b3866a80ace041e02b3815980d8e19660363831c80d8e0aa20363849f80d8e19b203628159c2f6405670cb30159c18e4056705530159c1554056703cd0159c0eec0567093f01b24083e06b6020f866a8083e0d3a020f831c8083e0aa6020f82aa8083e0c76020f831b8083e19da020f83188083e10ca020f835d8083e0c5a020f83148083e0c4a020f83108083e19e2020f810780ace064a02b3866780ace04b602b3867080ace047202b3826b80ace073e02b381c280ace06ee02b380fc80ace182202b3863080ace03e602b381598175a09af0bd9026bc333c09af0325026bc18e409af0555026bc18c409af0865026bc1aec09af062d026bc18a409af0625026bc188409af0ce1026bc08bc09af032d026bc336c09af0cd5026bc32e409af069d026bc18ec09af00b5026bc02dc09af0553026bc18dc09af000b026bc33bc09af063f026bc284409af0a13026bc337409af0c61026bc07e409af0973026bc21c409af01f3026bc175c09af0af9026bc144409af050f026bc2e7c09ad063f85ec818fe064a063f831c818fe0aaa063f8318818fe10ca063f835d818fe0c5a063f8314818fe0c4a063f865c818fe0c76063f805a818fe016e063f829f818fe0a76063f831a818fe0c36063f845a818fe0c3e063f8333818fe0f26063f8311818fe0126063f8313818fe0d6e063f8315818fe0d0a063f85fd818fe10ce063f8317818fe1106063f8650818fe1356063f831f8190e16b206428667c2f64199f06390667c1554199f06310667c2194199f06bb0667c18b4199f06290667c1894199f06210667c1874199f0cdb0667c3354199f0cb90667c18dc199f05b30667c1a74199f05530667c153c199f05430667c0cbc199f025f0667c2a94199f09230667c2b7c199f0ceb0667c186c199f061f0667c188c199f06270667c18ac199f06850667c2fec199f08670667c220c199f065f0667c339c199f00a10667c18fc199f0b590667c190c199f010f06094083e17b2020f831c8083e0aaa020f86768083e0c62020f84328083e0d76020f83168083e0c52020f83128083e0c42020f830e8083e19aa020f831b8083e0b66020f834e8083e0aa2020f82a98083e0a9e020f81978083e041e0ccf85768333e19be0ccf812f8333e154a0cea8107c2f64041f0cf10107c18e4041f05550107c33b4041f06310107c2194041f06bb0107c18b4041f06290107c1894041f06210107c0d6c041f0cdb0107c3354041f0cb90107c1544041f05530107c0c44041f0cf30107c2b7c041f025b0107c083c199f061b0667c1994199f06630667c187c199f0cbd0667c188c199f0ccf067bc189c19ef062b067bc1a1419ef0bfb067bc219c19ef0883067bc197c19ef0945067bc18fc19ef0101067bc2d6419ef0643067bc043c19ef0cf5067bc0cfc19ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x54f0107c18dc041f05b30107c0974041f05510107c212c041f022f0107c211c041f02370107c2124041f00670107c0cb4041f00bb0107c02d4041f00b70107c14fc041f053b0107c0594041f09830107c072c041f0ca30107c29cc041f03b90107c0d44041f0345053a404e619aa0139865c804e60c6e013982d9804e60d3a01398659804e60c760139831c804e601760139805a804e6016e013982a8804e60aa6013982aa804e60a9e01398197804e60c6a01398107804e602720239812f808e6154a02398512808e60fb20239830e808e6109602398310808e60c4a02398314808e60c5a0239835d808e611da02398432808e60c620239834f808e605fe02398319808e602fa0239811c8096e040a) (ReplayFast.packedGroup 2 0x41f0cd50107c04e4041f09d50107c18e4041f05530107c1f64041f0cb90107c2894041f061d0107c1884041f06250107c18a4041f062d0107c23b4041f063b0107c247c041f0cb30107c0d7c041f01010107c1554041f06bb0107c2194041f06310107c18d4041f032f0107c1a74041f))))
def a0 : List (Nat × Nat) := [(54,0xd6208003f81e80f2071030813407c03801b80bc054011), (156,0xe2040418203d), (263,0x3880c104e01fc07a018), (799,0x17443880fc06082b810007601e80c0052008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbd065b4097e01b6025f81978097e0d3a025f831c8097e0a9e025f831b8097e0b66025f809c8097e04ba025f866a8097e0aa2025f82a98097e0c76025f831a8097e126a025f81fe8097e0c3a025f81178097e046e025f84238097e13060848806dc18d401b7053f006dc18e401b70553006dc154401b7063b006dc02dc01b700b5006dc335401b7032f006dc1a7401b7054f006dc18dc01b705b3006dc04e401b7025d006dc247c01b709d5006dc083c01b70239006dc189401b70629006dc18b401b706bb006dc219401b70555006dc036c04bf013f0320408e615be0239830d808e6065a02398310808e60c3a02398332808e619be02398675808e6045e02398005808e60cce023980b2808e614fe0239804981ada027f0bd9009fc1aec027f08b1009fc2194027f0ae703184036e041e00db831c8036e0aa600db866a8036e027200db84ea8036e15be00db81978036e0d3a00db82a78036e0c6e00db82d98036e04ba00db866d8036e196600db82a88036e0aaa00db82a08036e0a7600db81a08036e039600db86078036e027e00db866f8036e182e00db83108036e020200db83128036e0c5200db83168036e0d7600db83708036e10ca00db85a68036e0c6200db82e88036e04b600db81598036e0ec600db84f48036e068a00db84218036e067200db80068036e0d5200db84ef8036e01b60239809a808e610b6023984d881eba027f020f009fc0cbc027f069d009fc18e4027f054f009fc18dc027f05b3009fc04e4027f025d009fc0cb4027f063b009fc247c027f0cdb009fc3354027f0555009fc04fc0473025f011cc0c0c04730351011cc33bc047302390137c002c04df000f0137c0e1404df03830137c0dfc04df026f04f44097e1966025f809c8097e13aa025f81a08097e181e025f81078097e065e025f834e8097e0c72025f82a78097e0c6e025f82d98097e04ba025f81968097e0c76025f848f8097e19b6025f866a8097e0aa2025f82aa8097e0a7e025f829d8097e0c6a025f80d98097e036e025f84b68097e0f2a025f84748097e04be035f817f80d7e0016035f82e880d7e04b6035f83b180dfa06070cb30181c04e4060709d50181c0d0406070c0f0181c072c0607020f0181c18e40607063b0181c247c0607032f0181c1a740607054f0181c18dc060705b30181c097406070cdb0181c335406070cb90181c02ec060700b50181c1544060705550181c15040607053f0181c14ec060707a70181c1ecc060701650181c097c060702ff0181c17440607025b0181c27a4060707630181c0ce40607030301afc08bc06bf09e301afc0dec06bf0adb01afc117c06bf046101afc1ba406bf09cd01afc04d41121030381bc80c0e08a6030384e680c0e00ea097e817fc116c05ff022f023440ace04b60a74812fc116404bf022f02334096e17b2025b831d8096e0c6e025b82e88096e05ca025b81738096e105a025b855c8096e054e025b85308096e16ae09f6809fc2f64027f0cb3009fc04e4027f09d5009fc0d04027f0c0f009fc072c027f0639009fc154c027f0cd5009fc2b7c027f061b009fc187c027f0623009fc189c027f062b009fc18ec027f00bb009fc02d4027f0555009fc18dc027f0345009fc050c027f014b009fc04fc04b70239012dc096c04bf07a7012fc302c04bf09af012fc238c04bf0631012fc190404bf062d012fc1f4c04bf05d1012fc29d404bf0645012fc0a7c04bf082d012fc0b9c1571025b81a28096e0472025b81078096e19b6025b82a08096e0a76025b831b8096e0c6a025b80d98096e036e025b812d8097e014a025f803881db204b7020f012dc0cbc04b7069d012dc18e404b7054f012dc18dc04b705b3012dc04e404b7025d012dc0cb404b7063b012dc247c04b70cd5012dc02ec04b700b5012dc02dc04b70551012dc14fc04b7053b012dc328c04b70793012dc002c04b70379012dc08bc147902398107808e6065e0239834e808e60c72023982a7808e60c6e023982d9808e602720239812e808e6065a0239831d808e6123e0239866d808e619aa023982aa808e606a202398677808e60016023981c2808e614ea03828107c0cbc041f069d0107c18e4041f054f0107c18dc041f05b30107c04e4041f025d0107c0cb4041f09d50107c18ec041f091f0107c3354041f0cb90107c32cc041f00bb0107c02d4041f00b70107c1544041f05530107c1554041f053f0107c14ec041f06350107c2894041f07d90107c1874041f084b0107c1884041f022f0107c08dc041f06250107c211c041f08490107c18a4041f00670107c18b4041f06bb0107c23b4041f08650107c18c4041f020f011cc081404730361011cc040404730239012dc059404b70983012dc072c04b70ca3012dc29cc04b703cb012dc0d4404b70345053a408e619aa0239809c808e613aa0239831c808e60aa6023983ec808e6197202398512808e60c3a02398310808e60c4a02398314808e60c5a02398476808e619660239831d808e6123e02398107808e6040a023981b0808e60202023982aa808e60d7602398432808e60c6202398370808e60c6a02398197808e60d3a023982a7808e60c6e023982d9808e604ba023982a8808e6109602398117808e6108e0239811b808e6109202398033808e6065a0239829f808e60a76023981e7808e618360239863c808e605de023980a4808e6194e02398539808e606a2023981a581cb2041f0bd90107c18e4041f05550107c04e4041f09d50107c154c041f0cd50107c2894041f061d0107c1884041f06250107c18a4041f062d0107c1aec041f08650107c18c4041f0cb90107c23b4041f06350107c0cbc041f069d0107c153c041f06370107c16cc041f025d0107c1544041f084b0107c08bc041f08470107c08dc041f08490107c019c041f07d90107c0cb4041f063b0107c247c041f0cb30107c14fc041f053b0107c0d7c041f01010107c083c047303bd011cc2d6404730c79011cc0bbc047303b9011cc052404730ca7011cc29cc04730351011cc0d2c0e59) (ReplayFast.packedGroup 3 0x2398087808e603aa02398080808e619ea0239819f808e60e06023981a8808e605d2023985cd808e6176e02398631808e6032a0239801b808e6107e023985d6808e61122085c806dc083c01b70639006dc154c01b70cd5006dc04e401b709d5006dc2b7c01b7032f006dc1a7401b7054f006dc18dc01b705b3006dc097401b7032d006dc18ec01b7091f006dc336c01b70cb3006dc02ec01b700b5006dc02dc01b700b9006dc154401b70543006dc150401b7053f006dc18d401b70359006dc08e401b70625006dc18a401b7062d006dc036c04bf0353012fc071c04bf017d012fc097c04df020b0137c22c404df010f0137c2edc04df00a50137c328c04df0ca70137c337c04df08470137c08bc04df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x239866a808e60272023984ea808e615be02398197808e60d3a023982a7808e60c6e023982d9808e604ba0239866d808e61966023982a8808e60aaa023982a1808e60a820239831d808e60c6a0239866f808e6182e02398310808e60c4a02398314808e60c5a0239835d808e610ca02398318808e60c660239852d808e605de02398607808e61162) (ReplayFast.packedGroup 0 0x239806d808e6041e0239831c808e60aa6))))
def a1 : List (Nat × Nat) := [(109,0x3880c104f01fc0e203d), (159,0x6b10e203e40f8060), (263,0xe2030407a018), (284,0x71018209e03c81c407a028), (301,0x7102000fd07c83dc18209d), (345,0x7102000fd07c83a018209d), (383,0x7e030416209e03e00b805801e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff806d807fe040a01ff8107807fe0c7201ff82a9807fe19aa01ff856f807fe0c3601ff830f807fe0c4601ff8313807fe0c5601ff8342807fe110601ff8197807fe0d3a01ff82a7807fe0c6e01ff82d9807fe04ba01ff8196807fe19b601ff82a8807fe0aaa01ff8005807fe19de01ff80ff808e6088a0239820c808e616b202398117808e6128a023980e5818fa03ff0bd900ffc336c03ff020f00ffc0cbc03ff069d00ffc18e403ff054f00ffc18dc03ff05b300ffc04e403ff025d00ffc0cb403ff000b00ffc33bc03ff016d00ffc275403ff00db00ffc081403ff055300ffc335403ff0adf00ffc18ec03ff00bb00ffc02d403ff055100ffc14fc03ff053b00ffc18d403ff023900ffc09bc03ff066500ffc105c03ff0caf00ffc188403ff0b5900ffc189403ff041b00ffc18a403ff062d00ffc0aec03ff024700ffc0b9c03ff01ff0181c0ce4060701070181c1f4c0607085b0181c0d14060705dd0181c06dc0f2901ff85ec807fe02da01ff8080807fe01b601ff8107807fe065e01ff834e807fe0c7201ff82a7807fe0c6e01ff82d9807fe027201ff812e807fe065a01ff866d807fe0c7601ff805d807fe016a01ff82a0807fe0a7601ff82f6807fe156601ff819f807fe0dda01ff8187807fe148e01ff80ff82ae205770541015dc14fc0577053b015dc29d4057709e9015dc0d1405770339015dc1e540577007503b8409be0272026f84ea809be01b6026f8102809be041e026f8197809be0d3a026f831c809be0a9e026f831b809be0b66026f812e809be065a026f866d809be0aa6026f82a0809be0a7e026f829d809be045e026f8211809be04be026f853a809be13d2026f81a2809be0672026f83ca809be00ea0770812fc2f6404bf063b012fc174404bf0769012fc18dc04bf02e5012fc0b9c04bf0a2f012fc27dc04bf072b012fc298404bf02f3055c408e619b602398107808e6065e0239834e808e60c72023982a7808e60c6e023982d9808e602720239812e808e6065a02398005808e619de02398192808e602da023984ea808e601b602398102808e60c760239848f808e619720239805d808e6016a0239805b808e60aa6023982a0808e60a7e0239829d808e60c6a02398195808e600ce023985cf808e614fe023983a4808e619460239803a808e60126023983b8808e60d520239835b808e60672023981a5808e604be0239811c827a204bf0447012fc10e404bf02b503ef408e617b20239831d808e60c6e023985ac808e60fa6023982e8808e605ca0239821a808e60576023983b4827da02db0bd900b6c18e402db054f00b6c18dc02db05b300b6c1a7402db032f00b6c04e402db00db00b6c17dc02db09d500b6c081402db020f00b6c154c02db0cd500b6c2b7c02db061b00b6c187c02db062300b6c189c02db062b00b6c1a1402db088300b6c18bc02db025d00b6c0cb402db063b00b6c247c02db0cdb00b6c32e402db00b700b6c154402db055500b6c150402db053f00b6c14ec02db063500b6c24b402db0bfb00b6c105402db043b00b6c110c02db037300b6c08bc02db023700b6c18f402db042100b6c102c02db064f00b6c019c02db000b00b6c1e4c02db007500b6c024c02db077100b6c0ce402db010f00b6c2d4c02db0b5900b6c27a402db05d100b6c18cc02db02e500b6c1da402db09ef00b6c25bc0cad00db81078036e0c7200db82a98036e19aa00db809c8036e13aa00db856f8036e0c3600db830f8036e0c4600db83138036e0c5600db83428036e110600db831d8036e123e00db81978036e0d3a00db82a78036e0c6e00db82d98036e04ba00db866d8036e197200db82a88036e0aaa00db82a08036e0a7e00db829d8036e0c6a00db806d805b614da016d8496805b608ae016d82f5805b60702016d8200805b6045e016d8005805b60416016d8232805b60cbe016d853f805b600ea016d83b8805b60672016d8087805b616a6016d812d827a201b7020f006dc18e401b70553006dc335401b70139006dc275401b70adf006dc186c01b7061f006dc188c01b70627006dc18ac01b70685006dc0cbc01b7069d006dc153c01b70637006dc16cc01b7025d006dc0cb401b7063b006dc247c01b70cdb006dc02d401b700b7006dc154401b70543006dc14fc01b70635006dc036c02db023900b6c306c02db06e100b6c221402db06bb00b6c21a402db062d00b6c18a402db062500b6c188402db061d00b6c199402db0cdf00b6c33ac02db093500b6c27fc02db022f00b6c002c02db020b00b6c186402db066700b6c33bc02db065f00b6c2b0402db0a7f00b6c040402db007300b6c024c02db076b00b6c21e402db0b6100b6c262c02db06b700b6c267c02db030d00b6c145c02db065100b6c2aa402db06bd00b6c1ff402db034900b6c05b404bf063f012fc0aa404bf075d012fc324404bf05af03ac408e601b602398107808e60c72023982a9808e619aa0239809c808e613aa0239856f808e60c360239830f808e60c4602398313808e6065e0239834e808e60a9e0239831b808e60b660239812e808e6065a0239831d808e6123e0239866d808e6016a0239805b808e60aa2023982aa808e60a860239829f808e60a760239831a808e60472025f80a48097e04be026f830e809be0cca026f8675809be126a026f8117809be0016026f8105809be19de026f8525809be0f2a026f83c6809be1936026f8039809be0126026f8241809be1162026f8231809be0902026f8510809be05de026f835b809be0696026f80b7809be18ca026f843c8194204bf0239012fc052404bf00db012fc083c04bf032f012fc1a7404bf0639012fc153c04bf0637012fc16cc04bf0139012fc097404bf032d012fc18ec04bf091f012fc335404bf0551012fc155404bf0543012fc14fc04bf053b012fc18d404bf0621012fc189404bf0629012fc18b404bf06bb012fc219404bf0631012fc18cc04bf0a5b012fc22c404bf010f012fc075404bf0a7b012fc1e3c04bf0379012fc063404bf022f012fc25b4108d) (ReplayFast.packedGroup 3 0x763011cc059404730101011cc0d1404730409011cc1e04047301730354407fe0c7201ff82a7807fe0c6e01ff82d9807fe0d3a01ff8197807fe027201ff806d807fe0bee01ff84ea807fe040a01ff8107807fe04ba01ff8196807fe19b601ff82a8807fe0aa601ff82aa807fe047201ff8005807fe03fe026f8209809be087a026f821f809be04be02ba811cc04e4047309d5011cc036c04730205011cc083c0473032f011cc1a7404730639011cc153c04730637011cc16cc0473025d011cc0cb40473063b011cc247c04730cdb011cc154404730553011cc155404730377011cc0dd404730369011cc17440473025f011cc1d8c047302bb011cc003c06dd01ff85ec807fe02da01ff809c807fe13aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f7011cc07fc04730ca5011cc05b404730cd5011cc2b7c04730cdf011cc188404730625011cc18a40473062d011cc1aec04730865011cc190404730b59011cc18cc047301cb011cc155404730631011cc17440473020f011cc0cb40473063b011cc247c04730541011cc14ec0473022f011cc08dc0473025f011cc211c04730367011cc29d40473) (ReplayFast.packedGroup 1 0x4730bd9011cc18e404730553011cc15440473032f011cc1a740473054f011cc18dc047305b3011cc04e40473025d011cc2754047300db011cc08140473))))
def a2 : List (Nat × Nat) := [(109,0xe2030413c03d), (182,0xe203040e003d), (255,0x1c406081e007a029), (284,0x1c406082b40f003d), (303,0xe204001fa0f907b83041780ad), (349,0x8003f41f20f606082e007a0300148080032008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83806d8020e106e008383138020e0c760083805a8020e0172008382aa8020e0a86008382a08020e0a760083831b8020e03fe008383d48020e0f1e008384b38020e0152008380bf8020e029a008380a28020e17d2008383168020e0c52008383228020e0cc20083849e8020e0c3e0083830d8020e12b20083862a8020e040a008385f28020e00ae0083803a8020e024e008383be8020e14620083832d8020e004a008380418083e065a020f811e8083e168a09928041c2f64010702830041c0c3c010701e50041c161c0107063d0041c18e40107054f0041c036c010708370041c189c0107062b0041c1a140107063b0041c02ec010700b70041c1554010707270041c0c24010701d70041c2bcc01070cef0041c2b44010709550041c1b3c010700830107c0d24041f05a50107c0cc4041f02770107c194c041f07f70107c192c041f085f0107c193c041f02cd0318407fe0c6a01ff8033807fe021e01ff80b6807fe068201ff806d807fe0c7601ff831c807fe017601ff805a807fe0aaa01ff82a7807fe0a8601ff82a0807fe0a7601ff829c807fe031201ff80e1807fe032201ff8102807fe0c3601ff830f807fe0cc201ff8314807fe0c5a01ff8476807fe17d201ff80ff8083e02fa020f85348083e192e020f85418083e0f4e020f81cd8083e0156020f819f8083e06fa020f81c88083e1372020f81668083e062a020f851c8083e03f2020f85bf8083e0e52020f81968083e159e020f80f68083e03ce0ad08102c2f64040b06350102c2564040b0c5504b1407fe17b201ff80f2807fe127e01ff806d807fe0c7601ff831c807fe017601ff805a807fe0aaa01ff82a7807fe0a8601ff831a807fe0d7601ff8476807fe17d201ff8432807fe047a01ff80be807fe14d201ff8541807fe0f4e01ff8318807fe11fa01ff819f807fe151601ff81a5807fe16da01ff8166807fe0b8e01ff8144807fe044201ff84c0807fe14d601ff8555807fe055201ff8150819e202db0bd900b6c0d4c02db034100b6c18e402db054f00b6c036c02db084500b6c18ec02db00bb00b6c02d402db055300b6c155402db054300b6c14fc02db053b00b6c18d402db0a1100b6c22fc02db0b5100b6c0db402db043100b6c31fc02db041d00b6c18a402db0c8300b6c18b402db040700b6c04e402db08ed00b6c2fa402db0c8b00b6c08f402db017d00b6c259c02db0a6900b6c070c02db033f00b6c04a402db012500b6c1bb402db07a700b6c0ffc02db084100b6c0d2c02db09b900b6c26dc02db028900b6c0d0c02db0a6b00b6c09e402db0af100b6c172c0df5013980ea804e6188a013980a4804e612da013980c681e3a01b70639006dc154c01b7054f006dc150c01b7053f006dc14ec01b7032f006dc18ec01b70637006dc18d401b7069d006dc16cc01b70139006dc097401b7091f006dc275401b7032d006dc083c01b700db00b6c081402db05f700b6c05b403ff01ff0117c08e4045f022f011bc08dc04df026f0181c0dc4060703670181c0dac0607010f0181c0754060701490181c1e3c0607018d04b6409be065e026f834e809be0c72026f82a7809be0c6e026f82d9809be0272026f812e809be0472026f8117809be03fe026f80b6809be01b6026f82fb809be13aa026f8102809be041e026f8196809be19b6026f831d809be016a026f805b809be0aa2026f82a9809be0aaa026f829f809be0c6a026f813780c0e087e0303865280c0e083e030380a480c0e0016030384c180c0e12da030385cf80c0e08820303804980c0e086e0303817780c0e056a0303835b80c0e069607048137c2f6404df032f0137c1a7404df06390137c153c04df06370137c16cc04df01390137c097404df02390137c08dc04df022f0137c07fc04df03530137c05b404df00db0137c17dc04df09d50137c081404df020f0137c0cb404df0cdb0137c32e404df063b0137c02ec04df00b50137c154c04df05550137c150c04df06350137c043c04df01d50137c040404df0c130137c33d404df0ce50137c103404df033f0137c0bbc04df07df0137c1c0c04df05cd0137c0d4404df0a2f0137c2e6c04df06ef0137c065404df033d03cd408e603fe023980b6808e60c72023982a7808e60c6e023982d9808e60d3a02398197808e602720239806d808e60bee023984ea808e6040a02398107808e60c760239848f808e619b6023982a8808e60aa6023982aa808e60c6a0239820c808e606d202398209808e6195e02398080808e619ea0239819f808e60472026f81a8809be02fa026f820d809be05de0702811cc04e4047309d5011cc036c04730205011cc18e404730553011cc154404730cd5011cc2b7c04730cdb011cc05b40473054f011cc18dc047305b3011cc1a740473032f011cc17dc04730413011cc32bc047301ff011cc150c0473020f011cc18ec0473091f011cc0da40473025d011cc0cb40473010f011cc304c04730831011cc32f40473040f011cc0e8404730403011cc212c04730a01011cc196404730ac1011cc02d404730541011cc14ec04730635011cc2e6c04730bb7011cc06240473018f011cc029404730771011cc2444113d01ff85ec807fe02da01ff831c807fe0a9e01ff831b807fe0b6601ff834e807fe065e01ff809c807fe01b601ff82fb807fe13aa01ff8102807fe041e01ff82a9807fe19aa01ff856f807fe04ba01ff8196807fe0c7601ff848f807fe19b601ff805d807fe016a01ff805b807fe0aa201ff82aa807fe0a8201ff829d807fe0c6a01ff80ff808e619be02398652808e60c4202398312808e60c5202398316808e60d7602398469808e611aa02398432808e60c6202398320808e616b202398319808e603960239811c809be1096026f8418809be06d2026f8500809be197a026f832c809be081e026f8560809be02ca026f813780c0e06a20303865180c0e0bde0303805280c0e0366030380dc80c0e11ee0303843781de204df01010137c174404df0a750137c1d8c04df03450137c104404df07810137c05cc0d51) (ReplayFast.packedGroup 3 0x18385888060e12b20183862a8060e18620183825e8060e02520be48041c2f64010706350041c019c0107010f0041c05b4010703410041c18e40107054f0041c036c010708370041c32cc0107063b0041c02d4010700b90041c1554010705410041c14fc0107053b0041c14e40107008300c1c322c0307062d00c1c18a40307066100c1c24f40307061f00c1c24fc030701e500c1c186c0307095900c1c315403070c3100c1c08140307005700c1c01d4030700ad00c1c1df403070a3100c1c02ac0307030f00c1c060c03ff096d00ffc1e6403ff032d00ffc0c2403ff000f00ffc236403ff072700ffc191403ff029305a24020e17b20083831a8020e00ce008380878020e02da0083831c8020e0a9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66700ffc132403ff093f00ffc2c4403ff061b00ffc117403ff04d100ffc315403ff0c3100ffc04a417c9018385ec8060e021e018380b68060e0c72018382a78060e01b6018384228060e0c42018386598060e0c760183805a8060e0172018382a88060e0aaa018382a08060e0a760183831a8060e07120183825d8060e096a018383328060e127e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10f00ffc05b403ff063900ffc153c03ff00db00ffc211403ff0cb300ffc18ec03ff00b500ffc02e403ff055500ffc150403ff053b00ffc18d403ff038b00ffc133c03ff) (ReplayFast.packedGroup 0 0xffc2f6403ff))))))
def a3 : List (Nat × Nat) := [(65,0x3880ad03c81c00c203d01780a4032010), (109,0x71018203d), (156,0xc6c5d105702a00f207403881840b003801b80bc052024), (182,0x710138079030816007a010), (193,0xe202b00f207003080f4032010), (255,0x1c405701e40e006101e80b8032010), (258,0x5d00e2046013a06102c0064028010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8385ec8020e0c72008382a78020e01b60083841b8020e0c4e008383158020e0d0a008384418020e0aa2008382a98020e0aaa008381978020e0d9a0083831d8020e0c6e0083847a8020e0972008382178020e0a0e008382478020e0c82008381d48020e1692008386418020e03ca0083849f8020e10ca008382668020e09460083823b8020e0d76008383168020e0c52008383308020e0c3e0083830d8020e14060083830c8020e1582008384d48020e065a0083804d8020e11fa008385a98020e059a008385b68020e0df2008385688020e1302008381268020e0b4e0083810d8020e0542008381538020e1572008380fa8020e05da0248802ec2f6400bb0639002ec153c00bb00db002ec211400bb0621002ec32cc00bb063b002ec02ec00bb00b5002ec02e400bb0551002ec155400bb0543002ec150400bb053b002ec18dc00bb0635002ec0d4c00bb010f002ec05b400bb0083002ec0d3400bb01d5002ec022400bb083d002ec0e2400bb04bb002ec199400bb061f002ec24fc00bb0959002ec315400bb0c31002ec081400bb0661002ec265400bb0be5002ec017401f30cb5007cc2edc01f30189007cc18a401f3033f007cc049c01f30121007cc124c01f304bd007cc0d4401f3062d007cc12c401f3085d007cc16d401f30a37007cc0bbc01f30337007cc1cc401f30afd007cc0d2c01f30c43007cc0b8401f302df062c40226010600898087802260c72008982a78022601b600898422802260a860089829f802260a760089831a802260306008985148022603fe008981c580226011200f9809c80e1a01130bd90044c18e40113054f0044c060c011300db0044c07fc0113038b0044c15540113039b0044c24f4011300830044c07540113010f0044c05b40113063b0044c02ec011300b50044c150c011305410044c14ec011306370044c18d4011305b50044c1674011300f90044c25540113013d0044c1e3c011301890044c070c011301970044c08dc0113039d0044c051c0113038d0044c2df40113037d0044c08e401130089012ec30d404bb0349012ec2c0c04bb05c5061e4051e17b2014782ce8051e0c6e014782da8051e186e014785648051e1606014783f0828ba027b0345009ec051c027b0743009ec2b24108500f985ec803e60c7200f982a7803e6030600f9806d803e603fe00f981c5803e6127a00f98314803e60c5a00f9835d803e6072e00f9831e803e6010600f980ea803e6021e00f98422803e60c4200f9830e803e6196600f9831d803e6016a00f9805b803e60a8600f982a0803e60c6e00f9831a803e6065a00f9807c804f606fa013d8594804f60066013d84b1804f61986013d85db804f6011a013d80a0804f6014e013d834a817c201f30bd9007cc0cb401f3059d007cc18e401f3054f007cc036c01f3093d007cc18a401f3062d007cc1aec01f30397007cc18f401f30555007cc0e6c01f301d5007cc05b401f3063b007cc02d401f300b7007cc150c01f3032f007cc1b3401f30637007cc18d401f30a39007cc07e401f30239007cc0d1401f30147007cc050401f3013d007cc210c01f308e3007cc1a5401f30347007cc184c01f30227007cc2fd401f30259007cc0e3c01f302ef007cc03e404bb0153012ec30740739022785ec8089e0b3a0227831b8089e0b6a022783668089e0c76022781108089e044e025d8564809760fc2025d83a28097613ee025d8109809760ba6025d839f80976156e025d82c88270a0473063b011cc05b4047301f9011cc28e40473059d011cc18dc047305b5011cc18e40473054f011cc036c04730555011cc0e6c047301d5011cc02ec047300b5011cc150c0473053b011cc0cbc047306cd011cc18d40473078f011cc070c04730197011cc17fc04730391011cc08dc0473039d011cc0bbc047302b5011cc096404730221011cc30fc04730599011cc16c4047305d50640408de02fa023780b281e9a03ff018300ffc28a403ff063900ffc153c03ff00db00ffc211403ff062100ffc154403ff01ff011bc31ec046f022d0331407fe17b201ff831d807fe043e01ff831c807fe0a9e01ff806d807fe030601ff849e807fe0c5201ff8316807fe0aaa01ff81cd807fe010601ff80ea807fe021e01ff80b6807fe017601ff805a807fe0a8601ff829d807fe0c6e01ff831a807fe029201ff83c7807fe038601ff802e807fe06fa01ff80fc807fe169601ff8544807fe05de01ff81ce807fe14d201ff8541807fe067e01ff8376807fe072201ff855c807fe03de01ff80f98291a00bb005d06664060e17b2018380418060e021e018380b68060e01b60183831c8060e0a9e0183831a8060e1692018386418060e127e018380c1807fe092a01ff822e807fe00ba0ccc80c1c2f640307008300c1c07540307010f00c1c05b40307063900c1c153c030700db00c1c21140307054300c1c14fc0307053b00c1c18d40307018300ffc04e403ff014900ffc256403ff0c5506614060e0106018380ea8060e021e018380b68060e0c72018382a78060e01b6018384228060e0c42018386598060e0c760183805d8060e016a0183805c8060e0aaa018382a18060e0a820183829d8060e0c6e0183831a8060e094a0183841d8060e0cc6018382268060e0c3e0183862a8060e1862018381028060e17ca018383308060e196a018386618060e176e018380468060e067e018380938060e0c52018382538060e02820183809e8060e06a2018380538060e1082018383168060e146e018381778060e11c6018383988060e188608e48041c2f640107010f0041c05b4010706390041c153c010700db0041c2114010706210041c32cc0107063b0041c02ec010700b50041c02e4010706350041c060c0107020f0041c07fc01070083011bc3254046f022f011bc320c046f093f011bc127c046f0663011bc1134046f0b11011bc3154046f0c31011bc32d4094d022f806d808be0c72022f82a7808be070e022f859980e52041f0bd90107c036c041f06390107c153c041f0aff0107c2b8c0729) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6390004c153c001300db0004c15540013005d0004c020c0013039b0004c1544001303890004c0224001305530004c0db4001301f90004c2a24001302f10004c2934001303990004c2bbc001303950004c2d6c0013039d0004c072c001306370004c16dc0013093d0004c0d0400130cb30004c02ec001300b50004c14fc0013053b0004c0cbc001306cd0004c18d4001303150004c0294001300a90004c1e9c001301b70004c201c001307930004c210c0013003d0004c242c001303910004c07bc0013089b0004c1c0400130a2f0004c27dc00130c290646400160c76000580fc80016149a000582a0800160a760005831b800160ede000583d880016063e00058002800260012009b843d8026e15b2009b830b8026e03e207008044c2f64011303250044c036c011306390044c153c0113005d0044c020c011305550044c0e6c011303990044c2bbc011303950044c2d6c0113039d0044c072c0113093d0044c18a40113062d0044c28a40113035d0044c308c011305530044c0db4011305510044c0e24011308450044c18ec011300bb0044c02d4011300b70044c14fc0113053b0044c18dc011306350044c0e2c01130b690044c22d4011301650044c328c011308b90044c02a40113008d0044c0244011301b90044c024c01130bcd0044c1e24011309790044c0df40113033f0044c04940113085b0044c264c01130a390044c07e4011303910044c041c01130a3f0044c0c2c0113031f0044c21ec187d) (ReplayFast.packedGroup 0 0x130bd90004c18ec0013))))
def a4 : List (Nat × Nat) := [(2,0x2aa07102300af056827c13a05801e80a4032016), (4,0x71013e06e030816007a030014806402e010), (46,0x38807903080f4032010), (65,0x38809103c018407a019), (68,0x71015c06101e80a4032010), (158,0x65f05c02c01520a404501e40e2069), (163,0x7101fa0c905802b415208a), (263,0x3880af05681c007a010), (275,0x3880fd07503a01920bc05882b41560a9), (279,0x71015a09003800f4050010), (283,0x17e04001fc0f407903880f806e02f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18582a98061606da018585a18061606fa018580c180616025a018581c880616067e0185804180616007a0185831a8061615ce01858635806160066018581cc80616054601858514806160aa2018581c480616108a0185831d80616016a018582a0806160a760185829c8061606b6018580e380616041e018581ca80616116a01858142806160156018583aa80616015a0185818f81dba03070bd900c1c020c0307063900c1c153c030700db00c1c15540307039b00c1c00240307039300c1c24f40307062900c1c18b403070a5b00c1c0e740307063500c1c154c0307036d00c1c2d0c0307037d00c1c00cc03070ae700c1c0e64030702a300c1c15440307038900c1c18ec030700bb00c1c02d4030700b900c1c150c0307054100c1c14ec03070be500c1c29a40307031f00c1c0d6c030701c700c1c0e54030702cd00c1c1bbc0307025705cc4020e17b20083806d8020e0c72008382a78020e007a008381c38020e0c6a008382aa8020e0736008380048020e0726008385738020e127a008383148020e0c5a0083852d8020e18d6008381ce8020e0aa6008381b68020e1686008381be8020e0066008381cc8020e0546008385148020e0aa2008381c48020e108a0083831d8020e016a0083829f8020e065e0083829c8020e0216008384e28020e11ba008380418060e06b6018380e38060e030a018381078060e072a018381668060e116a018383638060e0dde0183848d8060e0b5a0183812a8060e065a06f48041c18e40107054f0041c036c010708450041c18ec010700b50041c150c0107053b0041c18d4010705390041c2ed4010701bb0041c070c010700ab0041c23fc010708b50041c0524041d005d80ef82f9a007b0bd9001ec18d4007b00db001ec18e4007b054f001ec1554007b039b001ec0024007b0393001ec2b9c007b093d001ec18a4007b062d001ec296c007b0c6b001ec0e74007b0553001ec0db4007b0b43001ec0df4007b0033001ec0e64007b0551001ec0e24007b063b001ec02ec007b00b5001ec02dc007b00b9001ec150c007b053b001ec14e4007b0637001ec0c94007b05b5001ec1674007b003d002ec08bc00bb038b002ec071c00bb0165002ec08dc00bb0683002ec06d400bb01b9002ec070c00bb0323002ec179400bb0c05002ec204c00bb08ff002ec32fc00bb08dd002ec210c00bb0345002ec0c7c00bb0c7d002ec1d1400bb0391002ec2b2400bb027f002ec21f400bb059b05844002617b20009831c800260a9e0009806d80026108a000983108002619660009831d80026016a0009805c800260aa2000982a9800260aaa000982a0800260a7600098197800260d9a0009831b800260c6a0009802e800260106000981c48002606da000981cd80026073200098514800260b6e000985ad800260ba2000981ce800260012018383318060e1386018382cc8060e0b36018380b68060e0b8a018382e38060e05ca0183815b8060e17be0183819c8060e02e2018380c1807c6147201f180fc807c616c601f1812c807c604420ab680c1c21140307062100c1c18740307037d00c1c2ca40307003300c1c04a417c9017185ec805c60c760171831c805c604a201718179805c611f6017182df82ae202db0bd900b6c18dc02db06cd00b6c174402db09c300b6c166c02db059900b6c167402db063b00b6c18e402db0a2f00b6c022402db072f00b6c095402db02f100b6c0bcc02db0bf500b6c27dc02db0ab900b6c0af402db02e700b6c2f7c02db073f00b6c0a6c0fd1008985ec802260c6e00898366802260ba2008984e1802260b36008982cc802260b3a008982db802260c760089831c802260542008981008022615720089837b8022605ce008981268022604420089855b802260426008980fa80922007b00db001ec18e4007b0551001ec153c007b022d063d4002617b20009806d800260c72000982a78002600ba00098041800260aaa000981cd8002607320009857780026072a000985ad80026073a000980e580026127a00098314800260c5a000982e8800260c6e000982db8002606ba00098611800260aa2000981c480026108a00098310800260c3a00098659800260c760009805d80026016a0009805c800260a820009829d80026065e0009831a8002601120009852680026043e00098004800f606fa003d8594800f60066003d84ca800f612f6003d8660800f60252003d85d1800f611b6003d8654800f60f92003d85f2800f6134a003d83c4800f606a2003d809b800f60672003d8083800f60136003d81a1800f6101a003d839a800f610ba003d8196800f602e2003d8553800f60bf2003d8475827da00130bd90004c18e4001305510004c153c001300db0004c0174001300830004c0e240013063b0004c02240013021f0004c2934001305550004c0e6c001303990004c2d6c0013039d0004c2bbc001303950004c1744001306370004c16dc001305530004c0db40013093d0004c0cbc001306cd0004c07e400130a890004c0bc40013003d0004c026c0013000900b6c0cb402db00f900b6c0b9402db021900b6c2a9c02db072500b6c092402db073900b6c2b6402db020300b6c0be40d3500f985ec803e6145e00f984fb803e60b4a06f4804dc174401370637004dc16dc01370339004dc043401370843004dc25441855003d85ec800f6127a003d8314800f60c5a003d835d800f60a2a003d81cb800f60c7a003d80b1800f60d0e003d81c8800f613ee003d810c828b200130bd90004c18e4001305510004c153c001300db0004c0174001300830004c0e240013063b0004c02240013021f0004c15540013039b0004c2d2c001303990004c2bbc001303950004c2d6c0013039d0004c072c0013093d0004c18a40013062d0004c0d7400130c230004c154c0013036d0004c02ec001300b50004c14fc0013053b0004c18dc001306350004c0024007b0005001ec01d4007b01b3001ec17bc007b0789001ec029c007b0125001ec1bb4007b0807001ec0e44007b0ab9001ec254c1085) (ReplayFast.packedGroup 4 0x8385ec8020e1906008385a48020e0c72008382a78020e01b6008384228020e0c760083805d8020e016a008382a98020e0aaa008382a18020e0a820083829d8020e0c6a0083829c8020e02fa008384b38020e176e008380c48020e0386008380c88020e063e008383d88020e1506008380558020e06120083845b8020e116a008383308020e1422008383148020e03ca008383168020e10820083835d8020e1162008381438020e10ca0083838a8020e0c62008385618020e0546008382cc82d9a007b0bd9001ec0024007b0639001ec153c007b00db001ec2114007b063b001ec02ec007b00b5001ec1544007b0553001ec1554007b0543001ec1504007b053b001ec18d4007b0539001ec0e24007b093d001ec0db4007b039b001ec0e4c007b0a29001ec18a4007b0b43001ec2b9c007b062d001ec0df4007b0399001ec296c007b0033001ec0e74007b0c6b001ec00f4010703870041c020c0307018300c2c04b4030b08dd00c2c0e44030b033700c2c061403bf096700efc2edc03bf018900efc070c03bf019100efc0c7c03bf07b100efc1e9c03bf00ab00efc003c03bf034b00efc0c8c03bf08b500efc210c03bf0a4d00efc087c03bf027f00efc1ab403bf0baf00efc2af403bf01e705704061617b20185806d806160c72018582a7806160aaa018581cd806160012018581c980616127a01858314806160c5a0185852d80616073a))
def a5 : List (Nat × Nat) := [(4,0x1c403080f4032010), (30,0x1c404800f4032010), (46,0x3701780bb056827412808b), (65,0x71015a09104001fc0f206002c00f4032016), (68,0x1c407e83e41d80dd05e02b415209d), (77,0x65f0e203f41f60f905681840b2019), (124,0x3f41d40e605e02c015a0aa), (182,0xe203f41f20e605e02b415209d), (184,0x1c407e83ec1f20ea07203641a80a9)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20701ff405ae17b2016b819f805ae01b6016b831c805ae0aa6016b82aa805ae0a9e016b831d805ae0852016b827d805ae09ea016b849f805ae03ca016b811e805ae059a016b8238805ae1516016b85b6805ae11fa016b8568805ae1302016b85cb805ae025a016b8144805ae0442016b816b805ae10c6016b8154805ae0542067880b4c2f6402d3018300b4c2d2402d3063900b4c153c02d300db00b4c20dc02d3062700b4c155402d3034b00b4c05a402d704fb00b5c22c402d704c700b5c13d402d7016b00c2c08f4030b02cd00c2c196c030b02890386405a617b2016981a5805a60c6a016980be805a61906016985a4805a60c72016982a7805a601b60169841b805a60c4e01698315805a60d0a0169831d805a6016a016982a9805a60aaa0169829f805a60a760169829c805a602d20185821880616094a0185831880616099e018582808061603ca018581048061617b60185803380616047a0185814a806160e22018584798061601560185818480616028a0185805881e6202d300db00b4c18e402d3055300b4c153c02d3032f00b4c021c02d3042b00b4c08f402d3029500b4c0b340e19008781048061201070bd90041c003c0107035b0041c00f4010708f50041c0024010706390041c153c010700db0041c2114010706210041c18ec010700bb0041c02d4010700b90041c1544010705550041c150c010705410041c14ec010706350041c14e401070b510041c12ec010704b30041c12e4010706650041c0a8c010702090041c05f4010701c70041c2564010704b50041c0a540107084f0041c2094010703390041c0cfc010700830043c178c010f01690043c1e44010f01890043c062c010f01910043c1ec4010f07870043c02ac010f03090043c0c3c010f008700edc1c5c03b702350255405a617b2016981a5805a6107a0169830f805a60cc201698314805a60c5a0169835d805a6052a0169825b805a60c7a016981a2805a614d601698360805a60e4201698120805a6095601698164805a60926016980b481b0a010708f50041c18e4010705510041c153c010700db0041c12e40107063b0041c02d4010700b90041c150c010705410041c14ec010706350041c14e4010701b30041c06d4010701bb0041c070c010707b10041c1e1c010700ab0041c1e44010703090041c0c3c010700710041c1c5c0107024102494003e17b2000f81ac8003e007a000f847a8003e0012000f831c8003e0a9e000f806d8003e108a000f83108003e0c76000f805d8003e016a000f805c8003e0aa2000f82aa8003e0a86000f829d8003e0c6a000f829c8003e0106000f841e8003e16a2000f825d8003e0966000f825c8003e0cca000f830f8003e127e000f81048003e02fa000f84ac8003e0cc2000f83148003e0c5a000f80f88003e0156000f81918003e001e01db82498076e03be01db846e8076e14d201db82ee8076e067201db80888076e138a01db80da8076e038601db82568076e067601db83c38076e11fe01db80ed80776052201dd818780776068a01dd8428807760e2a01dd838c8077603c201dd80ee807ae0b8201eb859a81c7a03bf063500efc23d403bf063900efc154403bf054f00efc036c03bf04b900efc05f403bf0b5100efc082403bf055500efc12ec03bf02a300efc18ec03bf00bb00efc02d403bf054300efc042c03bf0c0500efc29a403bf01c300efc0cfc03bf012d00efc1e9c03bf082500efc12c403bf034b00efc12d403bf023700efc12ac03bf0a4d03074003e17b2000f806d8003e0c72000f82a78003e0aa2000f841e8003e0c3e000f83308003e0c52000f83168003e0d76000f828a8003e0c6a000f847a8003e0972000f80be8003e16a2000f81048003e0aaa000f825d8003e0546000f825b8003e0c7a000f831d8003e0176000f805a8003e0a86000f82a08003e0a76000f80ef8003e0956000f80fa8003e067e000f80958003e025a000f846e8003e104a000f84e28003e0962000f819b8003e180a000f825a8003e050e000f80f58003e0312000f80e18003e0f62000f83d38003e001e01fb81a5807ee0d0e01fb8578812b203eb017d00fac29a403eb05dd00fac0ce403eb01c300fac213c03eb08ff00fac0524096901f180be807c6037601f180c8807c60bba01f186028237203bf063500efc05f403bf063b00efc18e403bf00bb00efc02d403bf054300efc14ec03bf053900efc019c03bf068300efc269c03bf014504dc4020e17b2008381978020e0c6a008385a48020e1906008380c18020e02fa008380418077e021601df80ef807c6127e01f180f8807d603ea01fb81048061203eb063900fac153c03eb00db00fac20dc03eb062700fac18ac03eb063b00fac02ec03eb00b500fac14ec03eb063500fac14e403eb049d00fac11c403eb04c700fac255c03eb006700fac177403eb01bb0055407c60c6a01f180be807c60c7201f182a7807c601b601f1841b807c60c4e01f18315807c60d0a01f1831d807c6017601f1805a807c60aaa01f182a1807c60a7601f1829c807c6094a01f18318807c6099e01f18033807c617b601f18341807c6134e01f180a2823ca03bf063500efc05f403bf063900efc153c03bf00db00efc211403bf063b00efc02ec03bf00b500efc154c03bf054300efc14ec03bf053900efc284403bf08bf00efc107403bf040700efc22d403bf062900efc1a0c03bf09a700efc18b403bf014504dc4061617b201858366806160c760185831c806160c6e018580f2806160546018585708061616ce01858353806160b52018582cc80616049e018580fd8061617020185855b80616145e018580fa806160436018581768092203070bd900c1c23d4030700db00c1c18e40307055300c1c15540307054f00c1c0cbc030706cd00c1c18ec0307063700c1c13e40307042f00c1c141c0307020900c1c0794030702a300c1c2b8403070b6700c1c1a9c030705a900c1c16640307024f00c1c07ec03070b8100c1c2adc03070a2f00c1c07d40307021b00c1c0bb40491) (ReplayFast.packedGroup 3 0x16b8641805ae1692016b806d805ae0c76016b831c805ae016a016b805b805ae0aa6016b82aa805ae0a9e016b829d805ae0a72016b80b580616030a01db82188076e094a01db82678076e0a0201db80f28076e041201db80338076e047a01db814a8076e0e2601db80558076e061e01db805982ac2030b0bd900c2c0cfc030b063500c2c05f4030b0c8300c2c2d24030b063900c2c153c030b00db00c2c2114030b063b00c2c02d4030b055300c2c150c030b053b00c2c0cbc030b053900c2c021c030b0a1100c2c22fc030b042b00c2c22d4030b062900c2c08f4030b029500c2c0b34030b00ab00c2c18b4030b070f00c2c0644030b034500c2c1e44030b033900c2c042c030b085100c2c2374030b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb50007c154c001f05550007c14ec001f032f0007c18d4001f000f0041c0d6c0107008300b4c2d2402d30c8300b4c060c02d3017d00b4c071c02d3016900b5c05ac030b08df00c2c22dc030b08b500c2c1984030b0a1100c2c18a4030b062d00c2c1aec030b08b100c2c2194030b00870318405ae17b2016b80b4805ae0c6a016b80c1805ae02fa) (ReplayFast.packedGroup 1 0x7c2f64001f003d0007c0024001f06390007c153c001f00db0007c2114001f063b0007c02ec001f))))
def a6 : List (Nat × Nat) := [(7,0x38807f01e806402c010), (67,0x7101fa0e105e02b413a091), (193,0x3880ad04881e00c003d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d81f4801b6113609f6801ec2f64007b0cb3001ec18e4007b0551001ec036c007b054f001ec0f5c007b063b001ec087c007b0a4d001ec003c007b0a19001ec186c007b061f001ec1984007b0629001ec18b4007b06bb001ec1b84007b03ef001ec18f4007b0865001ec3094007b0515001ec154c007b03b5001ec02ec007b00b5001ec18dc007b0635001ec1ecc007b0615001ec1e9c007b033f001ec04a4007b03e9001ec1a1c007b03c5001ec07bc007b01f9001ec28b4007b024305234008e17b2002380048008e001e002380808008e01b60023831c8008e0a9e002386598008e14320023830d8008e0c3e002383308008e0c52002383168008e0d76002383708008e07de0023831e8008e10ca002386128008e0a2a002382a88008e07ae002382aa8008e07e6002383598008e108a0023831d8008e01760023805a8008e0c6a002380be8008e0046003d8497800f6149a003d810f800f6004a003d81e8800f60142003d8643800f60292003d8647800f6194e003d80e1800f6032e003d83c0800f6078a003d8191800f61506003d8343800f6145a03e88012c08b418ed002385ec8008e001e002381a68008e06820023806d8008e06b2002381a98008e0ea20023831c8008e0a9e002386598008e14320023830d8008e0c3e002383308008e0c52002383168008e0d76002383708008e07de0023831e8008e10ca002386128008e0aa2002381eb8008e0aaa002381f98008e0aa6002381da8008e00120023831d8008e01760023805a8008e016e0023829d8008e0c6a002384c18008e00da002381e88008e107e002382ce8008e03d2002381688008e0552002385b88008e04aa06ee8007c2f64001f00db0007c18e4001f054f0007c32cc001f0a190007c186c001f061f0007c1984001f06290007c18b4001f06bb0007c1b84001f03ef0007c18f4001f08650007c3094001f05510007c0f5c001f00090007c2114001f063b0007c02ec001f00b50007c1554001f06350007c2c04001f03ed0007c05f4001f0b330007c2bfc001f03d10007c0f8c001f08b50007c0264001f0c870007c2dfc001f01c30007c26e40f4d000985ec800260c72000982a78002601b600098422800260c420009830e8002619660009831d8002601760009805a800260aa2000982a9800260aaa000982a1800260a7600098197800260c6a000980048003e1432000f81da8003e07e6000f81eb8003e07de000f849d8003e0c36000f849f8003e03ca000f80438003e1692000f86418003e0c7a000f847a8003e0c3e000f849b8003e07d6000f81f18003e07a2000f81f88003e0cc2000f83148003e0c5a000f835d8003e0dc2000f84328003e001e002386128008e192e002380948008e1306002380be8008e0386002385348008e07da0023847f8008e100a0023819c8008e047a002381668008e068a002381f38008e11fa002385688008e0526002381358008e03ae07188007c2f64001f00db0007c18e4001f054f0007c32cc001f00090007c2864001f061b0007c187c001f06610007c18a4001f062d0007c1aec001f05150007c2114001f06210007c1874001f093b0007c23d4001f03f10007c1544001f03d70007c320c001f03d10007c18d4001f0b490007c22d4001f03e30007c0cbc001f05530007c0ed4001f05550007c0fcc001f00870007c0fac001f093f0007c24dc001f03ef0007c18f4001f01e50007c18ec001f00b50007c02dc001f05430007c14fc001f053b0007c0fd4001f0be90007c0bbc001f01d50007c0524001f0c450007c04e4001f099b0007c26d4001f07970007c3214001f00270007c05dc001f00930007c0c7c001f01330007c0fa4001f08b90007c176c001f068d0007c1a54001f01570007c319c107d0009806d800260c72000982a8800260aaa000982a7800260012000f801e8003e001e0023801180096107a0025825d8009609660025825e800960c3e0025852d800960cc200258316818a200470bd90011c18e40047054f0011c036c004708370011c189c0047063b0011c02d4004700b70011c154c004705550011c14fc004706350011c14e400470b490011c320c004701830011c008c004b04290012c13ec004b049d0012c22c4004b04c70012c13f4004b093f0012c18b4004b00670012c28dc004b0b110012c0bbc004b04710012c18a4004b04f50012c00cc004b06610012c311c004b01490012c243c004b091b0012c26d4004b035b0012c0d44004b00270012c1c0c004b072d0012c09f40cb5002385ec8008e1906002385a48008e0c72002382a78008e01b60023841b8008e0c4e002383158008e0c760023805a8008e016e002382a98008e0aaa002382a08008e0a7e0023829d8008e065e0023831b8008e0c6a002380418008e0862002382528008e14ee002383188008e099e002382858008e127e002380f28008e0412002384328008e00ce0023823c8008e15c20023835d8008e0066002382de8008e055a002381758008e0c5a002380b48008e0a02002386208008e0292002386288008e0f2e002384da8008e06860023803a8008e004a00238011805ae004e016b846c805ae0d46016b832d805ae0f62016b8583805ae0222064480b4c2f6402d30a3700b4c18ec02d3063900b4c0c0402d3070700b4c1c0c02d309fd00b4c09540fb90083806d8020e0c72008382a98020e0a9e008381978020e010e0083845f8020e0866008383148020e14b6062c8007c2f64001f003d0007c0024001f06390007c153c001f00db0007c2114001f06210007c1544001f05530007c1554001f032f0007c18ec001f06350007c0d64001f000f0041c0c54010700330041c2bb40107061b0041c19940107061f0041c2d2401070c830041c060c010706610041c199c010706630041c18a4010709830041c18b4010706bb0041c22c4010708ed0041c21940107023d0041c0a54010706310041c021c010702cd0041c0c14010703ff0041c1c340107070f0041c2ddc010705c90041c1d3c010708c10041c16b40ecd) (ReplayFast.packedGroup 3 0x5510036c0f5c00db00250036c0f4400db00a10036c18ec00db021f0036c008c00db03f10036c040400db0a190036c186c00db061f0036c198400db06290036c18b400db06bb0036c1b8400db03ef0036c18f400db08650036c309400db05550036c0fcc00db0ad50036c154c00db03b50036c211400db053f0036c14ec00db06370036c18d400db01b70036c070400db0c890036c25fc00db08110036c0f1400db03e70036c07e400db0a890036c0bc400db006d0041c27b401070aaf0041c238c010701530041c20fc010702a90041c2fd4010705ab05b7401b617b2006d850c801b60c36006d830f801b60cc2006d8314801b60c5a006d835d801b60a2a006d81f7801b60c7a006d80b1801b60d0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8383308020e0c52008383168020e0d76008383708020e07de0083831e8020e10ca008386128020e0aaa008381f98020e00120083805d8020e016a008384ae8020e0f12008381f38020e0252008380928020e0dda008381e28020e07d2008385a58020e12a60ab88036c2f6400db000f0036c002400db00db0036c32cc00db06390036c153c00db) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x83806d8020e19660083831c8020e0a9e008382a88020e07ae008380128020e07a20083831d8020e043e008380118020e07e2008380078020e14320083830d8020e0c3e) (ReplayFast.packedGroup 0 0x8385ec8020e0c6a0083831b8020e00da0083801e8020e014e))))))
def a7 : List (Nat × Nat) := [(4,0x71007a010), (7,0x38807f038018407a018), (17,0x38807f03c818407a018), (18,0xe202bc15a0a9), (30,0xe205f815e07f03b018407a018), (54,0x7102fe0af03f818407a018), (65,0x71015e07f037018407a018), (180,0x1c407f83d81e20e106f02f015a091)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d84cc801b606b6006d8645801b6084a006d819c801b6055e081c8011c2f64004706350011c019c0047063b0011c18e4004700b50011c14ec004705390011c05f4004700090011c14fc0047000f0011c002c00470a7f0011c02c4004700ab0011c0c54004700990011c02dc004700930011c1b140047030f0011c25bc004706dd0011c2444004709ef0011c2e24004701b70011c01d400470b850011c0c440047054f0011c036c004708370011c189c0047062b0011c32cc004700bb0011c1504004700230036c18a400db06610036c187c00db061b0036c284c00db0a390036c2d0c00db01f90036c1c0400db07290036c0c7c00db033f0036c1dc400db0a850036c0ce400db01110036c042c00db048d0036c13d400db04eb0036c2a6400db04d90036c287c00db0af70036c0b3400db0abb0036c00f400db0c290036c175400db0a650272400f61116003d806c8200200470bd90011c18d4004700090011c14fc0047000f0011c002c00470a7f0011c024c00470b890011c18ec004706390011c02d4004700b70011c0264004706b70011c019c0047017d0011c1554004705430011c18b4004708410011c23b4004709b90011c0b34004701450011c2dfc004709990011c0d6c00470c8b0011c0ce4004707bb0011c0a14004705d50011c2b2c167d000f85ec8003e0012000f831c8003e0a9e000f806d8003e108a000f83108003e0c3a000f86598003e0c76000f805a8003e016e000f82a88003e0aa6000f82aa8003e0a7e000f81978003e0c6a000f850c8003e076a000f81f98003e07ae000f830d8003e0c3e000f83308003e0c52000f83168003e001e002381f58008e027e002385a18008e0546002381f88008e126e00238011800f607da003d8599800f615fe003d8166800f6060a003d8363800f607a2003d81f1800f60dde003d82d6800f60ba6003d82ea800f60132003d8668800f604aa003d8178800f605e6003d85fa800f60dee003d81a2800f6029a003d84fb800f61572003d80f3800f607ce003d8134800f6052e003d8521800f6051e06da8011c2f64004706350011c036c00470cb30011c18e40047054f0011c155400470a190011c186c0047061f0011c1984004706290011c18b40047000f0011c04fc004703f10011c05f4004706bb0011c1454004703ef0011c18f4004705510011c0f5c004703f30011c154c004703b50011c1acc004700090011c14ec0047063b0011c071c00470023001ec0594007b0163001ec228c007b0687001ec24bc007b03e9001ec1f14007b0a4d001ec087c007b0025001ec065c007b018d001ec0f44007b0975001ec30b4007b083f001ec0c8c007b0bf5001ec168c15d1002385ec8008e01b6002386598008e0c72002382a78008e0aaa0023850c8008e0c360023830f8008e0cc2002383148008e0c5a002380078008e027e002381f88008e038e0023831a8008e02fa002384228008e0c420023830e8008e0aa6002381da8008e07d6002385a18008e126e002382a88008e07ae002380048008e0c760023805d8008e016a0023805b8008e0a86002383d38008e0372002380e18008e11fe002380a48008e07a2002380128008e07c60023804f8008e003a07788007c2f64001f00db0007c18e4001f054f0007c32cc001f0a190007c186c001f061f0007c1984001f06290007c18b4001f06bb0007c2194001f06e10007c0fbc001f063d0007c1554001f03f30007c154c001f03b50007c0024001f063b0007c02ec001f00b50007c02dc001f032f0007c18dc001f06350007c3094001f000f0011c040400470023001ec0fc4007b05d1001ec00f400db03e30036c027c00db01650036c020c00db02550036c022400db05ef0036c01b4026700a70099c0a8402670a970099c1cbc026701790099c0d240efd0089800480226013e0089806d802260c72008982a7802261966008982aa8022607e6008982e8802260aa2008981eb802260aa6008981da802260c760089805a80226016e00898197802260c6a008980dc8022603820089845c802260efe008981e88022606920089804481cba01070bd90041c036c010706390041c153c01070cb30041c18ec010700b70041c00240107003d0041c0f8c0107000f0041c027c01070a190041c186c0107061f0041c1984010706290041c18b4010706bb0041c1b84010703ef0041c18f4010708650041c3094010701650041c3274010703c50041c0404010705510041c0f5c010705550041c0fcc010705530041c0ed4010700b50041c18d401070b4b0041c01b4010701b90041c0704010708b90041c262c010709ed0041c1dfc010703d10041c238c010701530041c167401070bf5041f401b617b2006d831d801b61966006d831c801b60aa6006d82a7801b601b6006d81da801b6016e006d8004801b6007a006d81f1801b6001e006d804f801b61432006d830d801b60c3e006d8330801b60c52006d8316801b60d76006d8370801b607de006d831e801b610ca006d8612801b602ca006d864e801b6078a006d80fc801b61472006d8011801b607e2006d831b801b60de2006d8080801b60682006d82a8801b607ae006d82aa801b607e6006d8188801b60176006d805a801b60d9a006d831a801b60bde006d83c4801b6014e006d819f801b6024a006d8376801b6152e006d81f4801b61572006d80bc801b603e6006d83bf801b60bae006d8394801b60692006d8614801b6159e006d82d182a1a007b0bd9001ec0024007b000f001ec0404007b00db001ec18e4007b054f001ec32cc007b0a19001ec186c007b061f001ec1984007b0629001ec18b4007b06bb001ec1b84007b03ef001ec18f4007b0865001ec3094007b0551001ec0f5c007b0555001ec0fcc007b0553001ec0ed4007b053b001ec0cbc007b063b001ec18dc007b0635001ec087c007b0025001ec0f44007b00a1001ec01b4007b003d0041c029c010700830099c228c026709190099c20fc026701e90099c0b44026702a90099c2fd402670b810099c16ac0eb1) (ReplayFast.packedGroup 3 0xdb0011c20dc004706270011c18ac004706850011c18ec004700b70011c154c004705550011c14fc004700990011c002c00470b850011c019c00470a7f0011c024c004709ef0011c25bc00470023001ec10c4007b0631001ec1414007b0479001ec2194007b085f001ec2d0c007b065f001ec072416fd0023831a8008e0c760023831c8008e016a002380048008e01320023805b8008e0a7e002380078008e00160023853f8008e01260023836e8008e17120023835b8008e00ce002380be8008e170a0023806d8008e0aa6002382aa8008e0a9e002382a18008e0a8200238011800f6117e003d8507800f607fe003d8213800f60c52003d84cf800f60c5a003d84dc800f6028a003d85bf800f6007a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x63b0036c02d400db05530036c2ccc00db02cd0036c198c00db04070036c113400db049b0036c2bdc00db0a390036c07e400db030b0036c244400db0a470036c30fc00db032d0036c07b400db01e70568400f601b6003d831c800f60a9e003d824e800f6166604f48011c2f64004706350011c05f40047000f0011c0024004706390011c153c0047) (ReplayFast.packedGroup 1 0x36c18d400db06370036c029400db03150036c002400db06390036c153c00db00db0036c211400db06210036c32cc00db))))
def a8 : List (Nat × Nat) := [(7,0xe201fc07a018), (17,0xe202b40fe07903800f405e029), (30,0x7101c00ad038018007a028), (54,0x38812e07e83c41bc0ad02700f405e028011007802e004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b10044c0d14011301450044c0cc4011306090044c238c0113034903fb401b601b6006d831c801b60aa2006d82a7801b600da0089825a80226095600898118831da00db00db0036c18e400db054f0036c2ccc00db002502644008e17b2002380078008e00120023831c8008e0a9e0023806d8008e106e002383138008e0c56002383428008e0c760023805a8008e0172002382a88008e0aa6002382aa8008e0a820023829d8008e065e002383668008e0c6e0023831a8008e0046006d8580801b60c5a006d8314801b60cc2006d845f801b60c3e006d841e801b600da00898192802260b6a008982ce8022616660089864a8022609fe008985368022615ea008982e880226150e008980b6802260cbe008982cc802260b36008982e2802260b8e0089817280226056e0089810a8022600c6008985ef802260e8a0089819c8022602e200898184802260ee20089802b8022600e60089823980226003a08188039c18dc00e705b50039c1b3400e7063b0039c28e400e701f90039c2d8c00e702590039c0884156d006d85ec801b601b6006d831c801b60a9e006d82aa801b60046006d8580801b60c5a006d8314801b60cc2006d830f801b60c36006d82a9801b6117e006d8195801b6001e006d8004801b60622006d841b801b60c4e006d831d801b6016a006d805b801b60a7e006d831a801b61076006d845b801b61672006d8005801b614fe006d803a801b6036e006d8039801b60126006d8058801b61712006d8362801b61222006d832d801b6061e006d800e801b61426006d85a1801b600da008980448036600c60cee8044c2f640113063b0044c036c011306390044c154c0113054f0044c18b4011306290044c22fc011301f90044c28e4011306610044c187c0113061b0044c003c011300090044c20dc011306270044c32cc011300bb0044c02d4011305410044c14ec0113032f0044c18d4011305390044c02ac011303150044c1c04011307290044c0c7c0113033f0044c2aec011307710044c17740113059b0044c04c401130c270044c1dac01130af70044c0c34011300130044c1d64011302a50328401b617b2006d8004801b601b6006d831c801b60a9e006d827a801b616d604f88011c003c004700090011c036c004706390011c15440047054f0011c18d40047017d0011c008c00db00890036c002c00db006d02494022617b20089831c802260a9e0089806d80226108a00898310802260aa2008983328022616a20089800480226062200898659802260c760089805a802260172008982a0802260a760089831a80226011200d985a18036608a200d9859380366003a00d9840c8036600ae0bf28044c036c011306390044c153c011305510044c20f40113061f0044c1984011306290044c18b4011300090044c1554011305430044c15040113053b0044c12cc01130c8b0044c018c0113010f0044c2e6c0113018903b8401b617b2006d806d801b60c72006d82a7801b60aa2006d8011801b6107a006d830f801b60cc2006d8314801b60c5a006d81d1801b60916006d8422801b60c42006d8332801b61406006d830c801b61582006d825a801b60aaa006d825d801b616a2006d831a801b602fa006d8007801b60012006d831d801b60176006d805a801b6016e006d82a1801b60a82006d831b801b60022006d8006801b6000e006d8256801b610de006d8160801b600da0089822880226168600898259802261916008980878022617360089853480226176e008980e180226031e0089809280226014a008983d3802260962008983bd8022606960089814080226065a0a6a8036c0b0400db000f0036c002400db089f0036c0c2c00db00110036c0c2400db06370036c16d400db06350036c05f400db03590036c18ec00db06390036c02ec00db00b50036c02e400db05410036c14ec00db05390036c0c7400db00330036c2e2c00db0cb50036c015c00db00af0036c22c400db076f0036c02ac00db03050036c0a3c00db03390036c271400db03230036c2cfc00db07190036c1c6c00db033b0036c1d1400db05c10036c164c00db0b35038f4008e17b20023831a8008e02fa002380078008e00120023831c8008e0a9e0023806d8008e106e002383138008e0c560023831d8008e01760023805a8008e0172002382a98008e0a820023829d8008e0a720023831b8008e0046006d864a801b600da0089804480366085600d9853680366093e00d985a180366054600d982da803660b3a00d9823980366006600d9802d80366003a00d983be8036600ae00d9805780366036a00d985f98036614a200d984de80366015600d981848036609b600d9845380366064600d983f0803660bba00d9852f80366145e00d981ad8036605e206ee8044c2f64011300090044c0c44011306390044c153c011300db0044c2114011306210044c32cc0113063b0044c02d4011300b70044c02e4011305530044c15040113053b0044c0cbc011306350044c2ccc011302cd0044c0c14011306630044c101c0113083b0044c2874011307bb0044c2d0c011302a30044c187c011305ad0044c2c9c0113044d0044c30c4011306ef0044c19840113001d0044c1df4011302550044c18a4011300570044c2fd4011306f70044c18b40113076f0044c2fcc011304990044c0c34011309c50044c227c011300df03f9401b601b6006d8011801b6192a006d831a801b602fa006d8007801b60012006d831c801b60a9e006d841b801b60c4e006d8315801b60c76006d805d801b6016a006d805c801b60a86006d82a0801b60a76006d831b801b6007a006d8031801b60392006d8087801b61736006d8663801b614d2006d85db801b60312006d80c7801b6067e006d8092801b6014a006d801a801b60d52006d83b8801b6000e006d8041801b61666006d8244801b2010700db0041c3254010700090041c18ec010706390041c02d4010700b70041c153c01070b450041c127c010704db0041c21bc010706ab0041c1dec0107030b0041c0cb4028d) (ReplayFast.packedGroup 3 0xb1850281faa01130bd90044c008c0113006d0044c003c011300090044c0c44011306390044c153c011300db0044c2114011306210044c32cc0113063b0044c02ec011300b50044c02dc011300b90044c1544011305550044c150c011305410044c14ec011306350044c20f4011304bb0044c1994011304b50044c12ac011304510044c124c0113061f0044c2c9c01130c310044c2dac01130cbb0044c002c011306610044c12e40113033f0044c04a40113012b0044c04b401130bf30044c18a40113017d0044c12cc011304b10044c015c011300ad0044c06240113062d0044c0c14011302850044c0b74011308190044c23c4011308dd0044c27140113030f0044c3014011307910044c09ec0113))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb1829d802c60c6a00b185b5802c615fe00b18266802c6092a00b18267802c6106a00b1822e802c602fa00b18005802c60cc200b18019802c600b600b185f9802c60c5200b1865a802c6197600b180c4802c60c5a00b18263802c6025600b18096802c6138a00b18151802c6060a00b18262802c60f2200b18363802c6050a00b181a2802c60ba6) (ReplayFast.packedGroup 1 0xb185ec802c6011200b18011802c600da00b18007802c6001200b1806d802c60c7600b1831c802c6017600b1805a802c6017200b182aa802c60a9e00b182a1802c60a82))))
def a9 : List (Nat × Nat) := [(17,0x1c403f81c007a02f), (54,0x1c405481c007a02e), (57,0x1c407d03d81780ad054827c13a084), (65,0xe204b81e00ad038012007a02f014009800c004), (68,0x3880ac04f01fc0e003d), (88,0x7101e209e04e81fc0e003d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5006cc006401b3076d006cc23dc01b30309006cc227c01b30675006cc287401b30a23006cc0ea401b303a3006cc167412910089801180226001e008980048022606220089831c802260a9e0089806d80226108a00898310802260c760089805a80226016e008982a9802260a760089831b802260c6a008985088022616a200898507802260c3600898044803660cc600d98012803660cce00d9861c8036602ca00d9806c804be00c6012f8097804c60366013180dc804c6152e013183bc804c6014a0131847b821ba025f00230097c0364025f01cb0097c0024025f000f0097c018c025f06390097c154c025f0a110097c186c025f054f0097c036c025f08450097c2d44025f06210097c0224025f06630097c0094025f06670097c0594025f08bf0097c18a4025f062d0097c18ec025f00bb0097c02d4025f00b70097c1504025f053b0097c18dc025f06350097c17bc025f07890097c029c025f00a90097c216c025f0a970097c041c025f008d03b74043602ca010d831b804360386010d80cb80436031e010d84f682f3a01bf01cb006fc05f401bf0237006fc070c173500d98011803660c7200d982a980366142200d9830d803660a9e00d9806d80366108a00d985a8803660c4200d98044803660cc600d98012803660cce00d980b280366001200d9818880366187200d9845f803660c5200d98316803660aaa00d9821880366141e00d9835a80366080a00d98007803660c3a00d9831d80366017600d9805a80366016e00d982a1803660a7600d9831b803660c6a00d9809f80366085200d982178036602fa00d980e380366046e00d980d980366037200d980e180366152e00d983bc8036618d200d982f280366101200d9805280366003a00d9843780366108200d9819c80366108600d984ff8036611ee00d9818f82c8a011300db0044c18e4011305530044c153c011308bf0044c18a40113062d0044c008c0113000f0044c0024011305550044c150c0113053f0044c14ec011306350044c002c011300a10044c022401b3013f006cc10bc01b301c7006cc052401b308ff006cc06340f29008985ec80226004600898004802260142008980078022600160089806d802260c72008982a9802260a9e0089845f802260c5200898316802260d7600898216802260c7a0089831d8022601760089805a802260a820089829f802260a760089831b802260c6a00898031802260396008986778022600da0089847c802260eda0089842d80226014a008982ee80226036e07928036c01d400db01b30036c213400db08a302f74008e17b20023806d8008e0c72002382a98008e0a9e00238011801b600da008985a880226083a0089857f810aa00db0bd90036c008c00db006d0044c003c011300090044c036c011306390044c15440113054f0044c18d401130089006cc2d0c01b300d9006fc12d401bf0493006fc12cc01bf0b6b006fc002c01bf0063006fc02c4097100d985ec80366011200d985a180366004600d9803680366001e00d980048036601b600d9831c803660a9e00d9831a8036601b200df85b58037e15fe00df82668037e092a00df82638037e001600df8031802c201b30bd9006cc18ec01b30089006cc07e401b30b43006cc008c01b3006d006cc003c01b30009006cc18e401b3054f006cc036c01b30837006cc155401b30541006cc14ec01b30637006cc18d401b30501006cc29b401b308ed006cc132401b3049f006cc13d401b3062d006cc2a2401b3000b006cc018c01b300b1006cc13fc01b305b7006cc174401b300d9006fc1aa401bf0771006fc191401bf0339006fc2544185500d982e8803660c6e00d982db803660c7600d9810f80366169600d9800480366001e00d980318036603f200d98544803660c5a00d9831c803660a9e00d9806d80366106e00d9803a80366036600d980978036601b200df806f8043606b6010d819c80436021a0131839b804c60c8a01318172830aa025f05d10097c18dc025f05b70097c18ec025f02f10097c0024025f000b0097c087c025f0a390097c14fc025f053b0097c0cbc025f06350097c0d44025f00a70097c33bc025f07990097c0cb4025f03450097c03e4025f07390097c0864025f02f70097c1c94025f0b730097c168c15b100df85ec8037e036600df809a8037e0ba200df831b8037e0b6e00df831d8037e043e00df85a58037e001200df80078037e00c600df80fc8037e147200df831c8037e0a9e00df806d8037e106e00df83138037e0c5600df805d8037e016a00df82a08037e0d9a00df806c8037e06b600df80978037e13c600df82f18037e0ca200df81a58037e01f600df82f38037e067a00df86018037e0ebe00df85178037e05ca00df810c8037e049200df810181ab201b30bd9006cc036c01b30639006cc153c01b3062d006cc18a401b30661006cc28e401b30837006cc189c01b3062b006cc144c01b3063b006cc02ec01b300b5006cc154c01b30637006cc18d401b306e7006cc1b9401b30615006cc177401b30827006cc196c01b3033f006cc2ae401b301f3051a402c60a8600b182a0802c60a7600b180be802c6039200b18087802c6173600b180c481dc201130bd90044c008c0113006d0044c003c011300090044c18e40113054f0044c036c011308370044c189c0113062b0044c1a14011308830044c18ec011300b50044c02e4011305550044c150c011305410044c14ec0113032f0044c18d4011305390044c0224016300b1006cc140401b30a6d006cc23b401b30b45006cc132401b3049f006cc11cc01b30a4d006cc087c01b3000b006cc00cc01b3005b006cc2fcc01b30cbb006cc015c01b300ad006cc062401b30129006cc04ac01b3012d006cc229c01b30819006cc2de401b306d9006cc13d401b3065b006cc0c3c01b306a3006cc2bd401b302a3006cc2d4c01b3017d006cc215401b30c05006cc02ac01b30791006cc0d6c01b30323006cc0d1401b306ad006cc2ba401b30bff006cc169401b302cf006cc29bc0e7d) (ReplayFast.packedGroup 3 0x5d104a8404ce0016013380df804ce108a0133844a804ce112e01338330804ce140601338314804ce0c3201338316804ce11a60133842d804ce10ba01338560804ce13b60133844f804ce0ada07f88098c15e4026307ad0098c053c0fad012f83c0804be13da012f82bc804be0f5a012f80a781f5a01b30635006cc003c01b30541006cc002401b30063006cc06cc01b307bf006cc14ec01b306a9006cc070401b301b9006cc008c01b30101006cc072c01b300db006cc18ec01b30639006cc02ec01b300b5006cc02dc01b30551006cc153c01b30543006cc18dc01b3009f006cc059401b308b9006cc037c01b3098b006cc1e0401b30689006cc2a5c01b30779006cc27b401b307ad006cc0c8c01b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb70097c02e4025f05510097c1554025f054f0097c150c025f06370097c0c8c025f052f0097c0294025f00a70097c1dbc025f076d0097c2e6c025f03390097c041c025f03090097c002c025f012f00a6c0cb4029b002f00a6c00ac029b013300a6c0d24029b078300a6c0d14029b0be100a6c125c029b049300a6c1294029b04a300a6c28bc029b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5410097c0024025f00630097c06cc025f07bf0097c1f04025f053b0097c1aa4025f01c30097c0704025f00230097c0404025f01cb0097c036c025f06390097c18ec025f) (ReplayFast.packedGroup 0 0x25f0bd90097c0364025f06350097c003c025f))))))
def a10 : List (Nat × Nat) := [(17,0xe201fc0e003d), (54,0x75638184640fe07a03b01c40c203e01c00c0052008), (68,0xe202700fe03d), (88,0x3f81e40c203d01b8080032008), (108,0x38817f03f818407a02f), (111,0xfe07a03c81d00e206101f00dc05e019), (134,0x6b10e205e410007f038814006002f), (151,0x7102fe07f037018407a027), (152,0x3c01a40c804801700a004e006), (153,0x17f076030017608003f81840ac054028010005c02c01500880340190088038018009)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54f006cc0cbc01b302c3006cc04bc01b304ab006cc05b401b3059d006cc0b9401b30215006cc254401b300d900abc1d1402af09f300abc09b40e81012f806d804be06b2012f8004804be1416012f82e8804be0056012f8007804be00c6012f8011804be0c76012f831c804be0176012f805a804be016e012f82a0804be0a76012f831b804be0c6a012f80b2804be0bde012f81a8804be014e012f8054804be0e6a012f854b804be011a012f819c81dba01b30bd9006cc0b0c01b300db006cc0d6401b30009006cc282c01b305d1006cc18dc01b305b5006cc00ac01b30023006cc040401b301cb006cc003c01b30063006cc022401b3034d006cc18ec01b30639006cc02ec01b300b5006cc150401b3053b006cc0cbc01b30635006cc171401b305c7006cc0b9401b30951006cc25ac01b30859006cc0ce401b30171006cc0a6c01b3034b006cc2ae401b305ef006cc1e2401b301fd006cc0a8401b300a9006cc0cfc01b3072f006cc1dbc01b30733006cc278401b30349006cc05cc01b30275006cc1bcc01b3077f006cc0cb4028d002b8044800ae0046002b8007800ae0012002b806d800ae0c72002b82a8800ae0aaa002b82a7800ae0a82002b829d800ae065e002b831b800ae0c6a002b80d9800ae0386002b8354800ae01b2002b8099800ae0056012f81a5804be02c6012f80978055e0016015780a78055e0cc2015783148055e1086015783168055e10820157835d8055e10ca015783188055e0c82015780ab8056e0956015b824a8056e12d6016c80abc2f6402af063500abc003c02af002300abc070c02af013300abc036c02af063900abc153c02af055100abc036402af000900abc04bc02af000b00abc053c02af066100abc18a402af062d00abc1aec02af086500abc190402af055500abc18c402af002b00abc056c02af015f00abc238c02af034300abc058c02af084100abc150402af053b00abc06cc02af06a900abc210c02af030900abc022402af032f00abc1b3402af063b00abc18dc02af0a4d00abc226c02af09f700abc0bc402af022500abc096402af01f900abc054c02af044d00abc28741745015385ec8054e04220153845d8054e0b3e0ae880a7c187c029f083500a7c20f4029f0025041d404be0c6a012f8007804be0046012f80e1804be0266012f806c804be0a82012f8004804be00c6012f80d9804be0f82012f829d804be0d52012f80df804be036e012f8080804be0396012f8044804be01b6012f831c804be0aa2012f82aa804be0a9e012f829f804be0c6e012f83b6804be11f2012f83b8804be014a012f819c804be0226012f8330804be0c3e012f841a804be107a012f8012804be1076012f805081e4a005701b70015c008c0057000f0015c00240057053f0015c14ec0057012f0015c00ac029f000b00a7c02840f25002b831a800ae001e002b8011800ae0386002b8099800ae01b2002b82a0800ae0012002b8031800ae0366002b83e0800ae0a76002b8354800ae037e002b8080800ae0396002b8044800ae01b6002b831c800ae0aa2002b82aa800ae0a9e002b80158053e11f2014f83b88053e0672014f80898053e0cc2014f830f8053e106a014f841e8053e004a083a8089c2f640227063b0089c18dc022706290089c210c0227062d0089c1aec0227085b0089c2174022708650089c276c022706310089c19040227033d0089c044c029f05b700a7c1744029f095100a7c20fc029f086b00a7c23bc029f083300a7c27dc029f02e703b2400ae025e002b831a800ae001e002b8011800ae0386002b8099800ae01b2002b80e0800ae0366002b8004800ae0202002b80e5800ae00c6002b831c800ae0a9e002b806d800ae108a002b82a8800ae0aaa002b82a0800ae0a76002b831d800ae0c6e002b80158053e0f02014f83bf8053e068a014f81a48053e112a014f844b8053e0cc2014f83148053e0c5a014f835d8053e11a6014f846a8053e10ca014f85018053e0c62014f830c8053e1582014f85d18053e113e014f85098053e0616014f83208053e0ba2014f80a78054e06a2015380548054e0ede0153819c8054e0b6e073480a7c18ec029f008900a7c07e4029f0a3900a7c18b4029f00d900a7c06fc029f01bb00a7c0024029f002300a7c0404029f01cb00a7c003c029f006300a7c036c029f063900a7c02ec029f00b500a7c153c029f053b00a7c0cbc029f063500a7c14e4029f063700a7c02ac029f031500a7c0104029f090b00a7c17b4029f079b00a7c2104029f033f00a7c216c029f033d00a7c30fc029f072900a7c2244029f067d00a7c07bc0985013382a1804ce0a76013380be804ce021e05e48015c0364005701c30015c06d4005700090015c008c005701010015c072c0057000f0015c018c005700890015c036c0057063b0015c18e4005700bb0015c02d4005700b90015c153c005705430015c18dc005706350015c0cb40057002b0099c20640267013300a7c0c54029f00a900a7c0104029f0b9b00a7c242c029f05ed00a7c0cfc029f014f00a9c125402a7044d00a9c126c02a70a4d00a9c07e402a701ef03944053e0c72014f82a78053e01b6014f84228053e0aa2014f82aa8053e065e014f831b8053e0b6a014f863b8053e0956014f83338053e099a014f82678053e1322016c8099c00240267002b0099c00bc0267032d0099c0c240267012f0099c03640267000f0099c18d4026705410099c018c026701b30099c1f040267053b0099c1aa4026701c10099c06ec026700230099c0404026701cb0099c036c0267063b0099c18e4026700b50099c02dc026700b90099c15440267054f0099c14e4026700ab0099c1dbc0267017d0099c0ce4026701070099c053c026708950099c04cc02a7066100a9c235402a7062d03144053e01b6014f831c8053e0aa2014f82aa8053e0a9e014f831b8053e0692014f83c18053e068a014f80a68053e0b6a014f863b8053e139204aa80a6c2f64029b049700a6c124c029b04a500a6c128c029b0a2f00a6c174412a1) (ReplayFast.packedGroup 3 0xf006cc036c01b30639006cc154401b3054f006cc150401b3053b006cc036402af015700adc12ac02b704ad00adc027c02b7016500adc04bc02b706a900adc0d1402b7017303c04055e01b20157806d8055e06b2015780048055e1416015782e88055e0c6e015782da8055e0046015780e58055e0112015780078055e0622015786598055e0c72015782a78055e0a820157829d8055e065e015783668055e1386015780b68055e0b3a015782cc8055e05ca0157815b8055e042a015783a28055e0e12015780978055e16c6015782608055e08ba015780948277a01b300db006cc0d6401b30009006cc282c01b305d1006cc18dc01b305b5006cc022401b30023006cc0d3401b30639006cc154401b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b00adc008c02b7000f00adc002402b700db00adc18ec02b7063900adc02ec02b700b500adc02dc02b7054f00adc150c02b7054100adc14ec02b7063700adc18d402b7016500adc037c02b705ef00adc137c02b700a700adc1aa402b7008d054b4055e09560157806f812e201b30637006cc16d401b30009006cc008c01b30101006cc072c01b3) (ReplayFast.packedGroup 0 0x2b7))))
def a11 : List (Nat × Nat) := [(21,0x1c40bf81fc0c203d), (108,0x7101f20ae05481fc0c203d), (137,0x197c38816006c027410007f03e01e00c205602a0140090019), (151,0xe203e41d00b803f818407a02f), (153,0xbc01fc0f207103080f406e019), (166,0x3b41b00c005b82a00f80780240100058028), (167,0x6340e200b8058028), (169,0x1f20e4067832417c0b705782a8152088), (171,0x1f00c005702b00fe07a03a01c40c204001f00dc058019), (173,0x7101f00c803f818407a02f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90036c0c4400db06390036c153c00db00db0036c211400db06210036c32cc00db05510036c150c00db05410036c18d400db083d0036c199400db04b30036c187c00db0af50036c2d0c00db06610036c12e400db04510036c30c400db0b270036c18a400db017d0036c071c00db012b0036c18b400db09c505db400ae17b2002b8044800ae0046002b8007800ae0012002b831c800ae0a9e002b806d800ae108a002b8310800ae0aa2002b82aa800ae0a82002b829d800ae0c76002b831b800ae00c6002b80e5800ae0202002b806c800ae0656002b8036800ae064a002b8012800ae029e002b825d800ae0cca002b8330800ae0c52002b8316800ae0056009b819f8026e0252009b80928026e10b6009b83768026e1426009b82588026e020e009b80fc8026e03de009b85238026e062a009b80f98026e0ede009b855c8026e026a009b81798026e13c2009b8448812ba005700db0015c18e40057054f0015c1544005700d90015c0cac0057006d0015c0c940057014f0015c1984005705550015c0094005704bb0015c18dc005705b50015c00ac01370009004dc008c01370101004dc072c0137000f004dc018c0137063b004dc02ec013700b5004dc15040137053b004dc18d401370a85004dc1774013709df004dc12e401370351004dc02a401370843004dc174401370877004dc0b0c01370339039a401b617b2006d806c801b6149a006d8195801b60056006d8011801b60396006d8044801b6001e006d8004801b60c72006d82a7801b601b6006d8422801b60c42006d831d801b60176006d805a801b60aa2006d82aa801b60a82006d829d801b60c6e006d831a801b600da009b81968026e0142009b84ee8026e094a009b80a78026e023e009b810f8026e0cc2009b85428026e0f12009b84ef8026e0c52009b82518026e0696009b80b18026e092e009b84208026e0d5e009b844d8026e157a009b80f3823f200db00d90036c00ac00db00090036c003c00db00630036c008c00db063b0036c18e400db00bb0036c02d400db053b0036c026c00db05ef0036c1ecc00db07ed0036c0d2c00db033f0036c04a400db011f0036c002c00db01330036c1aec00db08d70036c216c00db006d047c404ce149a01338195804ce0c72013382a7804ce01b60133841b804ce0c4e013382a8804ce0aa60133831d804ce0c6e0133831a804ce0c5a0133832d804ce0c5201338330804ce0c3e0133830d804ce107a01338509804ce043e013380f7804ce146a0133812181ab2023f00db008fc18e4023f0555008fc153c023f011f02524026e0012009b80078026e00c6009b806d8026e0c72009b82a78026e0c6a009b80be8026e025e009b82518026e17b2009b806d8026e0c72009b82a78026e0aa2009b806c8026e0656009b80078026e0012009b80318026e025e009b80a78026e0cc2009b83148026e0c5a009b831d8026e0926009b810f8026e0c6a009b80be8026e0c6e009b80548026e06a2009b805d8026e0046009b80e58026e016a009b80158026e0dce009b83488026e0202009b80448026e06b2009b82aa8026e0a82009b829d8026e0b6e009b85058026e0ba2009b808f8026e134a009b83c48026e13be009b85f78026e10ee009b81a18026e0696009b80b18026e092e009b819c8026e01360133824d804ce1136013380a6804ce0e6a01338089804ce13ee01338556804ce068a013380bd804ce0d260498808fc036c023f0639008fc153c023f0551008fc0364023f032b008fc053c023f0661008fc18a4023f062d008fc18ec023f0493008fc087c023f0635008fc02ec023f0023008fc072c023f00b5008fc00ac023f06e7008fc0224023f0637008fc0cfc023f0129008fc0494023f011f0099c126c0267044d0099c07e4026701ef0099c2d2c02670a470099c20e4026701f3032e404be0012012f8005833ba01b3002b006cc002401b30023006cc040401b301cb006cc0d3401b30311006cc036c01b3063b006cc18e401b300bb006cc02d401b300b7006cc18dc01b30635006cc0364025f0b690097c04cc025f05b70097c055c025f01650097c04bc02b705ef00adc0d1402b700a700adc1e0402b70179054b4055e17b2015780048055e06220157806d8055e0046015781a68055e01b2015785b48055e0056015780078055e00c60157831d8055e0c720157805d8055e016a015782a78055e0a76015782658055e106a0157824a8055e0c7a015783308055e0016015783148055e19de015783168055e0f660157835d8055e10b601578036823e2026700090099c0c44026700db0099c008c0267034d0099c036402670b690099c072c0267000f0099c18e40267054f0099c04cc02af04cd00abc3084092901338004804ce06220133806d804ce0046013381a6804ce01b2013385b4804ce005601338007804ce00c60133831d804ce0c720133805d804ce016a013382a7804ce0a860133831a804ce02ca0133806f804ce0bde01338251804ce00160cee806cc00ac01b30023006cc072c01b30009006cc003c01b30063006cc18e401b3054f006cc036c01b30837006cc189c01b3062b006cc18ec01b300bb006cc02d401b300b7006cc150c01b30637006cc18d401b300d90099c04cc02af016500abc037c02af05ef00abc190402af00a700abc219402af0a9700abc023419d1013385ec804ce01b2013380ad804ce0c6a013382a1804ce0c72013382a7804ce0aa20133831d804ce016a0133805d804ce01b601338007804ce0046013380ab804ce0b3a013381a0804ce069a013381ac804ce0ea201338004804ce0202013380e5804ce00c601338044804ce0aaa0133831b804ce099e0133841a804ce099a01338330804ce021e01338058804ce19ea013380998057e0c52015f81848057e032a015f83168057e0fc2015f83cd8057e10b6015f85178057e022a015f8604820fa02b7000900adc003c02b7006300adc008c02b700db00adc18e402b7054f00adc150402b7063500adc056c02bf04c100afc273c0999) (ReplayFast.packedGroup 3 0x850804dc008c013706bb004dc219401370639004dc15540137002b004dc04fc01370641004dc071c01370635004dc05f40137000f004dc0d640137063b004dc02ec013700b5004dc02e401370543004dc15040137009b006cc00cc01b30cbf05db4026e17b2009b80118026e0d76009b84328026e0c72009b82aa8026e0056009b809f8026e0c82009b80e38026e0112009b84588026e1686009b80078026e0012009b806d8026e0c76009b805d8026e016a009b805b8026e0a9e009b829d8026e0c6e009b831a8026e08ba009b85068026e013e009b80b28026e046e009b80d98026e0372009b854b8026e0ef2009b80528026e11ee086e8036c2f6400db002b0036c022400db00230036c003c00db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b82aa8026e0a9e009b82a18026e0a76009b831a8026e0c52009b83168026e0d76009b809f8026e1162009b84328026e0c82009b86368026e1686009b80be8026e038e009b804d80366063e00d9802d8036608ba00d9804f8036602ca00d9811b80366037200d980e18036618d200d982f280366101200d9842080366067200d984218036604fe) (ReplayFast.packedGroup 1 0x9b85ec8026e0056009b80448026e0046009b81a68026e001e009b81ac8026e0012009b806d8026e0c76009b831c8026e0176009b805a8026e016e))))
def a12 : List (Nat × Nat) := [(21,0xe201fc0c203d), (54,0x1c405601fc0be03d), (77,0xcbe1c406f02b80fe03d), (151,0x7100ee03d01800a4040019), (153,0x35807101dc0de057813807a01e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d805a801b60176006d8004801b6001e006d8002801b602fa006d8011801b6038e006d80368026e0f66009b80dc8026e0112009b82a78026e01b6009b84228026e016e009b82a88026e0aaa009b81978026e0d9a009b831b8026e1686009b82268026e1426009b82288026e08f2009b830d8026e004a009b830f8026e0cce009b83308026e013e009b80b28026e18d2009b804d8036608de00d98565803660b3600d982ea8270a00db00330036c016c0cfd000585ec8001600560005801180016001e000581ac80016001200058188800160c72000582a78001601b600058422800160c4200058659800160c760005805d80016016a0005805c800160a86000582a0800160c6a0005806c80016000a006d8036804260cc60109841d80426093a0109822680426186201098593804260c3e0109857a804260cc201098251804260c52010980be80426038e010985db80426197e062c8036c008c00db000f0036c002400db053f0036c14ec00db06350036c002c00db00a10036c01b4021301490084c03fc0213018d03ca401b617b2006d806d801b60012006d8084801b615ea006d831a801b60a7e006d831c801b60c76006d805b801b6016a006d8011801b6001e006d8005801b6023e006d8050801b6000a006d8036804b60112012d82a7804b6106e012d8313804b60c56012d8342804b60172012d82aa804b60a82012d829d804b6065e012d8266804b60c82012d823b804b60a0e012d8526804b6043e012d8432804b617b6012d802d804b6025a013585f9804d605460135835d804d6025e01358662804d60cb60135802b804d600ea013580d9804d6068a013580a1804d615520135840c804d60f26013584d7804d6122a01358187804d60646013581ad804d60d5a013584fc804d617fe01358537804d6059e013582d281cfa02130bd90084c008c021300090084c02840213000f0084c002c021300050084c00ac021300890084c0d64021306390084c153c021300db0084c20dc021306270084c18ac0213063b0084c02d4021305550084c15040213053f0084c14ec021306370084c18d4021304fb0084c11c4021309570084c00cc0213005b0084c332402130bf30084c0cdc0213098d0084c04bc02130cc50084c13e4021301b30084c050c0213014b0084c174402130ccb0084c13640213035b0084c29140213082d055c4001617b20005806c8001600da0005819f80016005600058044800160046000580078001600120005806d800160c760005831c80016016a0005805b800160aaa000582a7800160a7e0005831a80016063a000585a18001603f20005845880016093a0005827d800160c5a00058005800160c520005833080016023e0005841a80016043e000585448001616960005809580016031a0005807f8001609f200058002804260696010980b1804ca01ff0543007fc14ec01ff017d007fc071c01ff014903c64001617b200058002803fe067200ff8036803fe011200ff85a1803fe01b600ff8015803fe0c7200ff82a7803fe01b200ff824e803fe0c7600ff80fc803fe116200ff8316803fe0c5200ff8330803fe0c6a00ff829f803fe016e00ff805a803fe001200ff8011803fe001e00ff8005803fe023e00ff841a803fe151200ff82aa803fe09f600ff810f803fe169600ff8095803fe02ee00ff8050803fe147200ff819f803fe106e00ff8313803fe0c5600ff82a9803fe0c6e00ff82db803fe0ba200ff8094803fe09b200ff8084803fe01fe013580a5804d6115a013583c0804d609d6013581ad804d6146a0135812381cda000b0bd90002c01b4000b00890002c2d0c000b00db0002c00ac000b06390002c153c000b00d90002c1274000b063b0002c07e4000b08b10002c18b4000b06290002c1984000b06350002c14fc000b00b70002c02d4000b00090002c008c000b000f0002c002c000b011f0002c20d4000b0a890002c1554000b04fb0002c087c000b0b4b0002c04ac000b00750002c0e94000b048d0002c187c000b061b0002c280c000b06190002c2b04000b0a390002c0cfc000b05410002c14ec000b0005009ac1dc4026b0315009ac0c7c0bad012b85ec804ae0046012b8004804ae0142012b8007804ae0016012b831c804ae0aaa012b806d804ae0a9e012b8015804ae09f6012b829f804ae0a76012b83ca804ae12fe012b80a4804ae09b2012b827c804ae0252012b814d804ae053e0ab88094c1744025306370094c16dc0253095106154047e02ca011f845c8047e01260a7e806cc2f6401b3006d006cc0cfc01b3002b006cc022401b30023006cc0d3401b3000f006cc002401b300db006cc18ec01b30639006cc02d401b300b7006cc02e401b3054f006cc0cbc01b30635006cc009401b3009b006cc198401b3061f006cc20d401b3061b006cc027c01b30165006cc0364023f0125008fc284c023f0b43008fc047c02530be30094c071c02530107027c40496003a012583bc8049601220818808fc2f64023f0023008fc0594023f0009008fc027c023f002b008fc0224023f000f008fc18e4023f054f008fc036c023f0837008fc189c023f062b008fc1a14023f063b008fc02ec023f00b5008fc02dc023f0555008fc14ec023f032f008fc18dc023f0635008fc2d0c023f048d008fc13ec023f03a5008fc197c023f0a03008fc2194023f0619008fc2b04023f0107008fc1904023f0237008fc06cc023f01b9008fc2a5c023f0779008fc0294023f08f704374041e0b3a0107831b8041e0b6a010783668041e0c76010782e88041e150e010780b68041e0b32010782cd8041e0b8a010782e38041e05ca0107815b8041e00e6010780b881cd201b30bd9006cc0cfc01b3009b006cc01b401b3002b006cc022401b30009006cc0c4401b300db006cc32cc01b30639006cc155401b3054f006cc18ec01b30637006cc0c7c01b30bf7006cc21ec01b30a39006cc2d0c01b301f9006cc2e3c01b30b91006cc13ec01b307d1006cc2a3401b305d7006cc1d5c01b301f3006cc2ea41571) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbd90036c001400db002b0036c022400db00230036c003c00db00090036c18e400db054f0036c036c00db08370036c189c00db062b0036c1a1400db063b0036c02ec00db00b50036c02dc00db05510036c155400db05430036c14ec00db032f0036c18dc00db06350036c05f400db01c70036c29a400db07b30036c044400db01b90036c070400db01c30036c1e3400db06df0036c1f1400db03450036c01b40137049d004dc13dc013704fb004dc12cc0137065f004dc136401370a99004dc16d40137063d004dc00940137059d004dc228c01370347004dc131c0137009f004dc2a5c0137088f004dc0c8c013704e5004dc1bf40137022705fa401b617b2006d831a801b60c72006d831d801b60172) (ReplayFast.packedGroup 2 0x9b80368026e0056009b80448026e0046009b80078026e0012009b806d8026e0c76009b831c8026e016a009b805b8026e0172009b82a88026e0aaa009b82a78026e065e009b831a8026e093a009b827d8026e0966009b827c8026e004a009b80838026e098e009b82388026e013e009b80b28049200db))))
def a13 : List (Nat × Nat) := [(2,0xe201fc0be03d), (54,0x1c403f81e407a028), (77,0x1c407001fc07a028), (127,0x5e00fe07903880f406e029), (131,0xe203f41f20bc05682a413e09d), (143,0xfe07101f00dc05e02a0148090022008), (146,0xdc03e01b80c005e02a00f8068032011), (148,0x7101fa0fb07c83601920ad), (149,0x1c409403ec1c00da05681fc07a029)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb8052802ee015200bb82f2802ee031200bb80c7802ee0ee200bb84888227a01130bd90044c036c011300090044c0c4401130cb30044c01b4011306390044c153c0113000f0044c11c401130b5f0044c1554011304790044c00140113047b0044c2c44011304730044c0754011303c50044c040401130cf50044c0cfc0113010f0044c00ac0113044d0044c1544011304510044c00940113045d0044c18ec011302ef0044c28dc011300b50044c02dc011305430044c15040113053b0044c18dc011306350044c2edc0113076f0044c0d44011300a70044c0234011307310044c0d2c152d006d85ec801b60056006d8002801b60012006d8188801b601b6006d8659801b60c76006d831c801b6016a006d805c801b60aa2006d82a9801b60aaa006d82a7801b60a82006d829d801b60c6e006d831a801b600da008985f4802260c5a00898314802260cc20089845f8022617ee0089830f80226029e0089830d80226107a0089841d80226003a0089850c8022618620089859980226192a008982ce802261032008982818022600ae00898177802260046008983e38022612c6008981848022609b600898087802260fc20089827a80226145e008981518022605fa06ee8036c2f6400db002b0036c002400db03110036c18e400db054f0036c036c00db08370036c189c00db0cb30036c18ec00db00b50036c02dc00db00b90036c154400db05550036c150c00db05410036c14ec00db032f0036c18dc00db06350036c01b40113062d0044c18a4011306610044c2fdc0113061f0044c053c0113061b0044c20f40113083b0044c027c0113001d0044c286401130c310044c1674011305b50044c2064011308c50044c0494011300570044c01540113018b0044c0c8c011300a70044c008c011307c70044c0c24011306450044c1d14011307e10044c297c011303450044c088c0113078d0044c05bc011307730044c0c34011306f70044c281c011302c70044c194401130a77064c401b60056006d8002801b60012006d8188801b601b6006d8659801b60c72006d82a8801b60aaa006d82a7801b60a86006d82a0801b60c76006d831a801b60d76006d8432801b60c62006d8319801b6146e006d8177801b614b6006d8458801b616be006d8080801b603aa006d803680226013e008980a780226011200bb8330802ee006600bb8087802ee19ea00bb8314802ee176e00bb819f802ee024e00bb81a8802ee108200bb862181cc200db0bd90036c18e400db05550036c1aec00db08650036c18c400db00050036c18cc00db0a5b0036c22c400db01d50036c002400db01010036c18ec00db02ef0036c28dc00db034d0036c0d4c00db00db0036c154400db054f0036c150c00db05410036c18d400db006d005dc053c01770661005dc18a401770089005dc00cc0177010f005dc33d401770bb7005dc258c0177033f005dc049c01770351005dc062401770841005dc1cc40177034b005dc0b84017709fb005dc0b7c01770c57005dc316409290089806d8022619660089831c802260aa2008982a78022607ae008981e880226004a03e28036c18e400db05550036c1aec00db08650036c18c400db00050036c18cc00db0a5b0036c22c400db08d70036c002400db063b0036c02d400db00b70036c02e400db05430036c14ec00db06370036c18d400db001d0036c327c00db077d0036c215c00db082b0036c029400db00a90036c217400db077b0036c041400db018f02f2400ae17b2002b8002800ae0012002b831c800ae0a9e002b806d800ae108a002b8310800ae0c3a002b8659800ae0aaa002b8015801b61432006d856a801b607e6006d81fa801b6126e006d830d801b61622006d830f801b607da006d8330801b60142006d8314801b60c5a006d852d801b61162006d80ea832c2005700050015c0024005703110015c18e40057054f0015c036c005708370015c189c00570cb30015c18ec005700b50015c02e4005705510015c1554005705410015c14fc0057053b0015c18dc005706350015c002c0057002b0036c2fa400db062d0036c18a400db06610036c2fdc00db061f0036c186c00db083d0036c284c00db0c310036c2fcc00db009b0036c015c00db00750036c0cfc00db08190036c181c00db0a7f0036c0c3c00db065b0036c20d400db08750036c293400db021f0036c140400db05030036c0bbc00db02e10036c1cc400db02450356400ae0012002b8005800ae01b6002b831c800ae0a9e002b82a0800ae0a7e002b829d800ae0c6a002b8050800ae0292002b83ca800ae00ea002b8011800ae001e002b8238800ae03aa0a7a8011c016c17e5000f80028003e01b6000f831c8003e0aaa000f82a78003e08f6000f823c8003e1426000f852d8003e0c36000f83168003e0c3e000f831481982000b00090002c14fc000b053b0002c18d4000b000f0002c008c000b006d0002c002c000b00a10002c0014005700d90015c0524005700ff0015c06340f29000585ec800160c6a0005829f800160c720005831d80016016e0005805a800160012000580118001600da000580078001600160005808f80016014200058002800ae005600898044802ee01b600bb805d804260aa2010982aa804260a9e0109831b804261472010985a18042603f20109827d8042609660109826380426151201098179804260256010980db804260f660109809780426063e0109843d804260fa20109856c8042617220109855c804260b860700806cc2f6401b30635006cc14ec01b30541006cc18e401b3063b006cc02e401b300b5006cc002401b3000f006cc001401b3006d006cc026c01b3002b006cc036c01b3054f006cc11c401b30af5023b4026e00b60cba8036c2f6400db00890036c008c00db000f0036c002400db00db0036c18ec00db06390036c02d400db00b70036c02e400db05510036c153c00db06350036c01b40137009b006cc2bd401b30b43006cc12e401b304a3006cc11dc01b30025006cc133401b3009f006cc05940249) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3090015c18d4005706370015c02a40057000f0015c28e4005700050015c18e40057054f0015c036c005708370015c1544005705530015c1554005705430015c14ec0057032f0015c1b340057063b0015c00ac00db018f0036c179400db07910036c2fa400db03450036c18b400db06290036c191400db06610036c22fc00db061f0036c07e400db083d0036c20ec00db0c950036c167400db05b50036c0bbc00db07430036c096400db02230113400ae0c6a002b831b800ae014a002b8002800ae01b6002b831c800ae0aa2002b82aa800ae0a9e002b8015801b617d2006d8316801b60c52006d8330801b60c3e006d841e801b61076006d85998020a00570bd90015c18d4005706370015c0294005706390015c18ec005700b70015c0024005700b50015c2a5c005700a90015c0c540057000f0015c28e4005700db0015c154c0057054f0015c150c0057053b0015c179400570a9f0015c059c005701950015c0c3c0057086f0015c00b400570a0f0015c2d0c005701f90015c3124005707b50015c0cfc005705df02754003e17b2000f80028003e0012000f81888003e01b6000f86598003e0c76000f831c8003e016a000f82a88003e0aaa000f82a78003e0a86000f82a08003e0a76000f831b8003e0c6a000f80158003e00da000f81e28003e08f6000f82268003e08a2000f823c8003e141a000f8007802261622008980128022608e2008982398022608ba008985af80226021e0089804f802260112) (ReplayFast.packedGroup 0 0x57))))
def a14 : List (Nat × Nat) := [(2,0x7100fe03d), (7,0xe202780f203d), (17,0x8c00e006e01f00c8050022008), (21,0x1c407f81e40b004801e80bc05002000b802400c004), (77,0xbc03e01c00dc05201f00d0064028011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4290044c0ac418a5008385ec8020e00da0083801b8020e14720083806d8020e0c72008382aa8020e0a9e008381978020e0d9a0083831d8020e0c6e008385a18020e03f20083827d8020e093a0083826c8020e05de008382ce8020e00e60083812c8020e0b32008380ec8020e0446008384e18020e0fc2008382e9827da00db0bd90036c036c00db06390036c154400db054f0036c2d4400db0b4302594010617b2004180158010600120041806d801060c760041831c80106016a0041805b801060aa2004182aa801060a9e004182a1801060a820041829d801060c6e0041831a801060ede0041804680106031200418020801b60112006d80368020e096e0083825d8020e16220083825a8020e013e008382f28020e1316008381a88020e014e00828044c00ac0113053b0044c15040113076f0044c0104011301890044c02b40113008d0044c0cac011300050044c0024011303110044c036c0113063b0044c18e4011300b50044c15540113054f0044c18d4011305390044c0224017700ab005dc161c01770351005dc05fc01770083005dc2fa40177062d005dc18a401770661005dc187c01770b39005dc04bc1075008985ec8022601b60089831c802260aaa008982a7802260a860089829d802260c6e0089831a80226014e00898033802260bca00898252802261622049e8036c00ac00db053b0036c150400db076f0036c010400db01890036c02b400db008d0036c01d400db000f0036c002400db00db0036c18e400db063b0036c02dc00db054f0036c150c00db06370036c18d400db03250036c16d400db0b330036c167400db00890036c0c8c00db00a70036c01ac00db0bb70036c179400db07910036c325400db03a70036c0d1400db006d005dc1bf40177034b005dc316c0177032d005dc31a409d9008985ec8022616660089819280226001e0089851c8022600120089806d802260c760089831c80226016a0089805b802260aa6008982a7802260a7600898197802260c6a0089829c802260d9a0089831b8022601560089854b802260b0e008981a88022602fe008981a58022601060089864a802260856008981778022600e600898398802260b320089855f802260baa09c28041c18e40107063b0041c02dc010700090041c02d401070a970041c0d2c0107000f0041c28e4010700db0041c15540107054f0041c027c010708e50041c059c010700830044c0d6c0113072d0044c1c1c011302ef0044c0ad409e1008380078020e1472008381a98020e0c72008382a78020e01b60083841b8020e0c4e008383158020e0aaa008382a18020e0a760083831d8020e0c6a008383c78020e02820083842f8020e1802008383188020e0cb6008381778020e056a07308020c06240083008d0020c003c008300050020c0024008306390020c153c008300db0020c20dc008306270020c18ac0083063b0020c02d4008300b70020c1544008305430020c14ec008306370020c18d4008304bd0020c00dc008300350020c2ccc008305030020c1794008301d50020c029c0083078f0020c2a5c0083014104d6400d6075600358248800d60c6600358432800d60d7600358316800d60c5200358330800d60c3e0035830d800d614060035830c800d6158200358046800d600ea00358195800d6062200358253800d616720035845b800d61206099e8015c003c005700050015c0024005700db0015c18ec005706390015c02d4005700b70015c1544005705550015c153c005705430015c14ec005706370015c18d4005705250015c0294005700a90015c00d4005700410015c00ac010700750041c0234010701890041c2a5c010705e50041c1ea40107034b0041c2fa40107062d0041c18a4010706610041c187c0107061b0041c20f40107006d0041c1244010705030041c280c01070b330041c1864010704a70041c2b041755006d85ec801b60c72006d82a8801b601b6006d82a7801b60aaa006d8002801b617d2006d8316801b60c52006d8330801b60c3e006d841e801b60c36006d82a9801b6117e006d85a1801b606b6006d851c801b60012006d8197801b60d9a006d831d801b60c6e006d80368020e184e008385018020e0c32008385608020e17560083841d8020e192a008382da8020e0b3a008381778020e0e0a0083855f8020e0b36008382ea8020e054e008384fa8020e17da075a8036c2f6400db00db0036c18e400db05550036c153c00db04fb0036c2c4409e9004180078010601b60041831c801060aa6004182aa801060a9e0041808780106021600418020801b6006e006d80368020e117e008382188020e0852008383148020e14b6062c8036c2f6400db00370036c18d400db06370036c029400db03150036c28e400db00090036c18e400db054f0036c036c00db08370036c189c00db062b0036c1a1400db063b0036c02d400db00b70036c154400db05550036c0cbc00db06cd0036c2d0c00db01f90036c22c400db04b30036c197c00db0a1f0036c13ec00db0b110036c0bbc00db0a6d0036c096400db009f0036c2e7c00db02210036c196c00db02b50036c1ed400db0c3f0036c0c3c00db03070036c166400db01e70036c1dec00db07590036c022c00db02a90036c29e400db00fd0328400de17b200378002800de01b60037831c800de0aa6003782a7800de0866003785a1813f200570bd90015c18d4005700350015c00dc005706370015c02a40057000f0015c0d4c005700050015c0024005706390015c153c005700db0015c20dc005706270015c18ac005706850015c220c005705510015c154c005705550015c150c005705410015c14ec0057063b0015c1dc4005708730015c0c240057000b0015c001c0057002b0036c10cc00db04bd0036c129c00db04e30036c251400db06330036c2d0c00db0b330036c167400db08650036c13f400db07510036c140c00db07e10036c1aec00db01010036c075400db05e50036c28bc00db01950036c302400db0bad0036c1e6c00db06510036c04541051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xad819d802b6157200ad82cd802b60baa09c2804cc036c01330639004cc154c01330555004cc153c013308bf004cc10c401330429004cc18a401330a5b0316400f617b2003d8036800f6006e003d8004800f601b6003d831c800f60aa6003d82a7800f60132003d804f800f6192a003d801e802b6162200ad85a1810aa011300090044c18ec011306390044c02d4011305410044c14ec011306350044c14e4011300890056c02ac015b00ad0059c02cc01b3076d006cc2444113d00bb85ec802ee01b600bb831c802ee0aa600bb82a7802ee141e00bb85a18287a011300370044c28e4011300db0044c18e4011305530044c15540113054f0044c18ec011303510044c04bc011300830044c10c40113) (ReplayFast.packedGroup 2 0xae17b2002b8007800ae0c72002b82a7800ae01b6002b841b800ae0c4e002b8315800ae0aaa002b8197800ae0d9a002b831b800ae0c6a002b8015800f60082003d8087800f60222003d8085800f6006e003d8036800f60176003d801e8020e0112008380338020e0132008385a18020e010600ad85ba802b609f600ad824e802b605d6))))
def a15 : List (Nat × Nat) := [(21,0x38807901e80bc040019), (26,0x8c83f81800a803f010007c03801b80bc054011), (27,0x1c407f027c0c003d), (54,0x1c4056027c0c003d), (76,0x1c407f82700c003d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41831d801060c6a00418509801060e9a004183e880106007a00418195801061512004180a78010605e6004186628010602960041855c80106068a004182718010605ce0041814d81cd2007b0bd9001ec18d4007b00db001ec18e4007b054f001ec0014007b0633001ec2194007b06bb001ec18b4007b0629001ec1984007b061f001ec186c007b0cb3001ec30c4007b0a13001ec0eac007b0491001ec280c007b0619001ec2b04007b0009001ec1554007b0837001ec189c007b062b001ec1a14007b0883001ec003c007b0509001ec2c14007b0aeb001ec0404007b03f5001ec018c007b0637001ec16dc007b0553001ec10cc007b063b001ec02d4007b00b7001ec02e4007b0541001ec0cbc007b0835001ec324c007b009f001ec129c007b09a3001ec32ac007b059d001ec05b4007b0309001ec0c8c007b02b703a2400ae17b2002b8007800ae0012002b8188800ae0c72002b82a7800ae01b6002b841b800ae0c4e002b8315800ae0d0a002b8441800ae0c5e002b8659800ae0c76002b805a800ae016e002b805c800ae0a82002b8197800ae0d9a002b831b800ae0c6a002b851b800ae16b6002b8588800ae05de002b81f8800ae16a6002b8320800ae04b2002b8544800ae10ca002b85ed800ae0446002b8266800ae0d76002b804f800ae0c5a002b8314800ae0cc2002b830f800ae0c36002b8015800f608ee003d85fb800f61862003d800e800f6024a003d8656800f61956003d840c800f60696003d82bd800f602ba003d841d800f600ae003d832b800f614a2003d8174800f612be04de8015c2f640057063b0015c28dc005706cd0015c0cbc005702ef0015c0964005702210015c036c0057000f0015c18e40057054f0015c154c00570b5b0015c10bc005706370015c0ad400570c3f0015c1664005705a30015c079c005707590015c0a84005702a70015c2ae400570c810015c0bac005705b10015c315c0e61000f80028003e01b6000f86598003e0c72000f82a88003e0aa6000f82aa8003e0a9e000f81978003e0d9a000f831d8003e0c6e000f8007800ae1472002b8015800f6076a003d81f9800f607ae003d81fa800f603f2003d8177800f604b2003d8110800f6007a004181f4801060082006d815a830fa00830bd90020c18e40083054f0020c036c00830cb30020c00ac0083003d0020c0fa4008305510020c0f5c0083063b0020c0014008303f50020c1554008303f30020c0bbc0083000f0020c154c008303b50020c07e400830a890020c0f8c008300090020c2c44008303ed0020c027c00830ad50020c2864008308450020c1884008300b50020c02dc0083053f0020c0cbc008306cd0020c18dc008306350020c0c1c008305990020c079c0083086f0020c1d64008300410036c0a9c00db06630036c32041385004180a4826d2007b0bd9001ec18ec007b000f001ec28e4007b0cb3001ec18e4007b0553001ec153c007b00db001ec00ac007b03b5001ec1554007b03f3001ec1544007b03d7001ec0014007b03f5001ec07e4007b06cd001ec0cbc007b02ef001ec0964007b0221001ec00dc007b031f001ec088c007b0b43001ec0fac007b0b11001ec0fb4007b01d5001ec0024007b0101001ec2a24007b03e3001ec027c007b0a19001ec2114007b0621001ec02d4007b00b7001ec18dc007b0635001ec059c007b0b9f001ec31a4007b0309001ec05e4007b05ff001ec293c007b09e5001ec0d14007b03e7001ec198c007b05f3001ec089c1391003785ec800de03f20037843d800de0fa20037855b800de157e0a8c8015c2f640057000f0015c28e4005700090015c036c005706390015c15540057054f0015c0cbc0057063b0015c00ac006f031f001bc018c006f0037001ec01b4007b0099001ec2d0c007b01f9001ec21ec007b04fb001ec1f44007b02ef001ec2e74007b0abf001ec2904007b0a8d055b400ae17b2002b8007800ae0012002b806d800ae0c72002b82a9800ae0a9e002b82a1800ae0c76002b8015800f6007a0041808780106015a0041805980106008200bb8588802ee03f200bb85a8802ee083a00bb8215802ee004a00bb80ea802ee011204068059c2f640167000f0059c00ac0167003d0059c043c016700050059c0024016700db0059c18e4016705510059c153c016705430059c1344016704bd0059c2bfc016700250059c140c016704a70059c0754011100ad85ec802b6001e00ad8015802b6007a00ad8087802b6001200ad806d802b60c7200ad82a8802b60aaa00ad82a7802b60a8600ad825d802b6099e00ad857f802b6004a00ad8280802b6094a00ad80ea8022601420c128020c2f640083000f0020c00ac0083003d0020c043c00830a390020c0024008306390020c153c008300db0020c2114008306210020c1544008305430020c0cbc008306cd0020c18ec00830b110020c0bbc008302590020c0104011304ab0044c12d4011301010044c075401130cf50044c0cfc011300830044c31dc011304930044c277418250083851c8020e0c6e0083831a8020e0456008381148020e0e620083812381ca200830bd90020c18ec0083000f0020c28e4008306cd0020c0cbc008302590020c00ac0083003d0020c043c008300090020c036c008306390020c153c008305410020c14ec008306370020c18d400830a890020c088c008304c90020c20d4008301010020c0754008306610020c18a40083062d0020c0104010701890041c0654010707c10041c1dc4010708730041c2eb4010703090041c002c010704c10041c2174010704950041c22440107059d0041c20fc010707e10041c250c13ed0041800780106007a004180ea801060c76004181108010604460041806d801060c72004182a7801060a860041829d80106065e004183c78010612ca004181a28010602920041826080106092a004181138051a007b0bd9001ec036c007b0639001ec1554007b054f001ec18ec007b0037001ec01b4007b0099001ec2d0c007b01f9001ec13ec007b04c7001ec0bbc1511) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa030036c186400db0ac10036c2bac00db01010036c018c00db05d10036c18dc00db05b70036c150400db053f0036c14ec00db06350036c1ce400db07350036c0be400db02f70036c0ce400db07710036c011c00db00750036c1dac00db097f0036c25e400db030d0036c222c00db04e30036c13a400db089b05134010617b20041806d801060c72004182a780106000a004183198010610ca0041835d801060c5a00418314801060cc20041830f801060c3600418004801061966004181fa80106106e00418313801060c5600418342801060aaa00418007801060a12004185758010600c60041844180106160a004182e88010615ea0041831b801060b6e004182a980106086600418188801060aa2) (ReplayFast.packedGroup 2 0x36c2f6400db00db0036c18e400db05550036c001400db054f0036c20dc00db06270036c18ac00db06850036c220c00db000f0036c142400db0b050036c002400db00a10036c32cc00db03f50036c002c00db03ab0036c124400db06330036c219400db06bb0036c18b400db06290036c198400db061f0036c186c00db))))
def a16 : List (Nat × Nat) := [(7,0x7100f203d), (21,0x7101fe0fd06782b413403d), (27,0xff07e82f81760ad050027c13a08a), (30,0x7101fc0fd05702b413c03d), (32,0x7101fc0fd056827813403d), (54,0x3880fe07e83ec1ec0e806782bc07a029), (65,0x1c407f83e81bc0b105782ac13e09a), (68,0x38808003c81d00e20580148080032011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9f0015c20d40057021f0015c2a24005702f50015c00ac006b06a9001ac1db4006b0771001ac1384006b0315001ac0ce4006b0249001ac1d94006b021904fb400ae17b2002b8005800ae00c6002b8318800ae10ca002b835d800ae14ee002b841b800ae0c4e002b8023800ae00ea002b848b800ae111a002b84bf800ae0f26002b8187800ae0ca2002b8270800ae0646002b8454800ae141206ac800fc2f64003f000f000fc0014003f00db000fc18e4003f0551000fc153c003f001f0015c12f400570b5b025c4007e17b2001f80078007e000a001f80048007e0c72001f82a78007e01b6001f841b8007e0c4e001f83158007e0d0a001f84418007e1966001f831d8007e016a001f805b8007e0aa6001f82aa8007e0a7e001f829d8007e065e001f80158007e003e0035801a800f60866003d81fa800f60a12003d8020800f609e6003d8575800f6160a003d8083800f600c6003d8253800f60016003d85cf800f609a2003d810f800f61512003d85a5800f60132003d803a800f612fe003d8271800f60252003d814d800f6053e0ab8801ac2f64006b001f001ac00ac006b000f001ac0024006b0639001ac153c006b00db001ac20dc006b0627001ac18ac006b0685001ac220c006b0cb3001ac18ec006b00b5001ac02dc006b00b9001ac154c006b0541001ac14ec006b032f001ac1b34006b0637001ac18d4006b0a37001ac2d6c006b0b11001ac0bbc006b03f1001ac10bc006b0b53001ac13bc006b0259001ac2a24006b00f7001ac088c006b0221001ac1334006b009f001ac059c006b0021001ac0494006b0c69001ac11dc006b008d001ac022c006b0b43001ac00dc006b04f9001ac0c7c006b0917001ac1aa4006b0bc5001ac0c24006b04df001ac128c006b05b5001ac1674006b0147001ac297c006b021d01134007e17b2001f80158007e001e001f80048007e0c72001f82a78007e01b6001f841b8007e0c4e001f83158007e0d0a001f84418007e1966001f831d8007e016a001f805b8007e0172001f82a88007e0aa6001f831a8007e006a001f85ad8007e1622001f81f88007e085e001f85a98007e0c82001f82778007e03f2001f84328007e01ee001f823b8007e0d76001f80198007e00b6001f83038007e003e003d8316800f600aa003d8314800f6138e003d8330800f6029e003d804f800f602ce01248015c2f640057000f0015c0024005706390015c153c005700db0015c20dc005706270015c18ac005706850015c220c00570cb30015c18ec005700b50015c02dc005700b90015c1544005705530015c18d40057002b001ec094c007b024f001ec00d4007b0b5b001ec2c44007b03f1001ec10bc007b0b53001ec1904007b03a9001ec123c007b01f9001ec2194007b0477001ec1aec007b005b001ec18b4007b0629001ec1984007b061f001ec186c007b0a03001ec1864007b0ac1001ec00f400db014f0036c20ec00db009f0036c007400db059d0036c206400db0bf50036c139c00db00fd064c400f601b6003d8007800f60c72003d82a7800f60752003d8247800f60c82003d8432800f60d76003d8316800f60c52003d8330800f60c3e003d830d800f61406003d830c800f61582003d8659800f607e2003d8004800f600b6003d831a800f60066003d831d800f6016a003d82a0800f60a7e003d829d800f60016003d8050800f6025e003d84c4800f60046003d85e0800f6099a003d803a800f6133a003d85e1800f605c2003d8191800f6157a06ac801ac2f64006b000f001ac0014006b0009001ac0c44006b0639001ac153c006b00db001ac20dc006b0627001ac18ac006b0685001ac220c006b0513001ac32cc006b063b001ac02d4006b00b9001ac154c006b0555001ac1504006b053b001ac18dc006b0635001ac10cc006b03f5001ac1424006b0633001ac07e4006b01fd001ac16dc006b0aeb001ac1744006b0b05001ac2194006b047b001ac2d7c006b003d001ac2654006b0025001ac129c006b009b001ac3314006b0121001ac0d14006b014b001ac209c006b04e3001ac2ae4006b02e7001ac0a6c0e69002b85ec800ae001e002b8002800ae0012002b831c800ae0a9e002b806d800ae106e002b8313800ae0c56002b8342800ae1106002b8317800ae1966002b831d800ae016a002b805b800ae0aa6002b82aa800ae0a82002b829f800ae0a76002b8197800ae0d9a002b831b800ae0c6a002b8015800d60866003581fa800d60a1200358319800d615d6003582e8800d6160a00358432800d617b600358031800d60d7600358316800d60c5200358330800d600820035851c800d6020e00358253800d6001600358050800d600da0035812c800d6151200358111800d6106a0035801a802b614fe00ad83b8802b60d5200ad8049802b6067200ad8271802b6131600ad85b0802b612a206568036c2f6400db00db0036c00ac00db06390036c155400db00050036c153c00db08370036c189c00db062b0036c1a1400db08830036c003c00db05090036c2c1400db00090036c0cbc00db05530036c10cc00db00410036c041c00db04a70036c028400db0cb30036c0fd400db000b0036c18ec00db00b50036c02dc00db053f0036c14ec00db06350036c026400db00750036c00d400db07950036c134400db034500364026617b20099800480266000a0099831c802660a9e0099806d802661966009981fa80266106e00998313802660c5600998342802660aaa00998007802660a12009985758026600c6009982a0802660a76009983b8802660d520099819c80266025204e28036c2f6400db002b0036c010400db01ef0036c18e400db063b0036c095400db00050036c153c00db00db0036c0cbc00db05530036c10cc00db000f0036c142400db01070036c129c00db0a390036c174400db00090036c2bd400db06370036c16dc00db03110036c32cc00db06cd0036c18d400db006d004cc091c01330245004cc0b9401330701004cc28b401330a2f004cc30a401330beb004cc16940e7d) (ReplayFast.packedGroup 3 0x2180a780086094a002181958008602ce00218010800d6173e00358669800d60b3a00358634800d6061200358006800d6113e0035823c800d6011600358079800d609c200358185800d616c6003583b9800d61796003584a4800d60eae0035819f800d604860c488015c2f640057001f0015c18dc005706390015c153c005700db0015c003c005705550015c141c005705b70015c002400570b6b0015c1404005706310015c2194005706bb0015c18b4005706290015c1984005709710015c32cc005703f30015c2bd4005704fb0015c018c005700050015c142c005702e30015c28dc005705510015c12ec0057063b0015c02d4005700b70015c15040057053f0015c14ec005706cd0015c002c0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x218007800860a0e002182db800860012002185b5800860a02002183188008610ca0021835d800860c5a00218314800860cc2002184b88008615ea0021827d800860202002186598008607e60021803180086000a002182858008605c6002182a88008609760021853b8008606220021831d80086016a0021805b8008601720021831a800860056) (ReplayFast.packedGroup 0 0x2185ec800860c72002182aa8008601b6002182a780086003e00218278800860c6e))))
def a17 : List (Nat × Nat) := [(15,0x7101fa03d), (16,0xe2033813403d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61f0007c186c001f0a130007c0074001f000f000cc0c9c00330531000cc02fc003300bd000cc01ec00330a03000cc20640033089f000cc186400330055000cc0244003301a5000cc2d1400330ac1000cc1dcc00330559000cc156c0033055d000cc157c003303ab000cc21a40033030d000cc18f400330a37000cc2194003306f7000cc2f2400330349000cc0d0c0033058d000cc1a64003309f7000cc2324003301cd000cc0bd40033086d000cc2b340c81000f83168003e0c52000f83308003e0c3e000f830d8003e1426000f800e8003e1676000f85998003e0b3a000f80038003e0022000f80008003e0612000f831a8003e0a9a000f8007800661242001984328006614060019830c80066189a00198048800660316001985368004e16760013831b8004e0b6a0013831a8004e153e001381918004e014e001384a48004e0e8a001383208004e068a001380e681b2a001f062d0007c18a4001f06610007c187c001f061b0007c284c001f001d0007c18d4001f03170007c30c4001f0b3b0007c20dc001f06270007c18ac001f063b0007c16ec001f00110007c1534001f03110007c0014001f06390007c14e4001f08690007c003c002703190009c01340027004f0009c01240027089f0009c22fc00270ac10009c186400270a030009c14b40027052f0009c2a440027091d0009c30bc002700910009c0c34002709070009c31c4002705690009c0c4c002708290009c163c0cd9000f85ec8003e003a000f859d8003e0c6e000f81848003e0b3a000f83f08003e0b6a000f831d8003e0b76000f80088003e0c6a000f840c8003e118a000f802a8003e0646000f82978003e0ee6000f852f8003e1406000f81868003e0446000f830c8003e0dee000f85608003e140e000f864c81942001308370004c189c0013062b0004c1a140013062f0004c001c0013000d0004c002c001300110004c0c240013063b0004c18e4001306370004c18d4001306310004c29dc001304a50004c1384001304790004c219400130bdb0004c227c001306eb0004c167400130b330004c0094001307e10004c031400130b8b0004c1aec0013004d0004c1404001304cf0004c02440013007b0004c027c001301250004c262c0013090d0004c059c001309ab0004c195c0013065b0004c251c001306510004c03f41931000585ec800160c760005831c800160c6e0005831a800160a82000582a7800160aaa000582a88001601720005805b80016016a000586598001601b60005800480016001e0005800f8001607e600058318800160976000582838001610ca000582db8001616d60005857a800160d76000582808001609f6000583168001600c600058080800160c5200058330800160c3e000584b8800160c360005801580016029e00058252800160b3a000580028004e1426001386188004e1346001386558004e0612001380068004e0646001384a481382000b0bd90002c18e4000b054f0002c1554000b05510002c036c000b001f0002c12ec000b002b0002c1294000b059d0002c0084000b00050009c142c002706370009c003c002705070009c0b8c002705b70009c29dc002705530009c10c400270cb30009c0fcc002700090009c0cbc002706cd0009c0ad400270b630009c004c00330309000cc00040033000d000cc001c003304e1000cc185c003307e1000cc166400330c8d04734004e17b20013831b8004e0c72001382a78004e01b6001380078004e0aaa0013800f8004e0a0e001382db8004e000a001382858004e05c6001380158004e094a001385b18004e0aa2001383188004e10ca0013835d8004e0c5a001383148004e0cc2001380a78004e0042001380048004e16d6001382808004e12e20013857a8004e09f6001380808004e1966001381f98004e00c60013851b8004e09760013853b8004e0aa6001382188004e106e001383138004e0c760013805a8004e016e001382a08004e0a760013831a8004e002600198465800660eee00198052800660116077a8009c07e40027030f0009c006c002700190009c21bc002707b50009c191c002703150009c1b3c0027076d0009c09cc002700470009c19440027001303b5400ae17b2002b8010800ae003e002b831b800ae0c72002b82a7800ae01b6002b8007800ae0aaa002b8283800ae0b6e002b8004800ae16d6002b8280800ae0c62002b8432800ae0d76002b8316800ae0c52002b8330800ae12e2002b857a800ae09f6002b8080800ae1966002b81f9800ae00c6002b8002800ae0a16002b851b800ae14ee002b82a9800ae0862002b841b800ae0c76002b805a800ae016e002b82a0800ae0a7e002b831a800ae064a002b8005800ae005600358267800d6116e00358649800d6165a0035853f800d608f200358187800d600320035803a800d603f2003583da800d6062a0bc68015c2f64005700210015c1f3c005700db0015c18e40057054f0015c15540057001f0015c18c4005708650015c1aec0057062d0015c18a4005706610015c187c0057061b0015c18dc0057000f0015c141c005705b70015c002400570b6b0015c1404005709710015c2bd4005704fb0015c040400570cb30015c0fcc005700630015c00140057050b0015c28dc005705510015c12ec005705410015c14fc0057053b0015c18ec005706350015c087c005702e10015c00ac006b031d001ac0ad40265002b8005800ae1426002b8618800ae0046002b8465800ae00ea002b8187800ae0f26002b819181ab200430bd90010c036c004306390010c153c004305550010c007c004306310010c2194004306bb0010c18b4004306290010c19840043061f0010c186c004306370010c003c004305070010c16dc004300090010c2dac004305010010c25c400430af50010c13ec004301010010c32cc004303f30010c018c004305530010c10c40043063b0010c02d4004300b70010c02e4004305510010c1504004306350010c13c4004300210015c07e400570a130015c334c00570bbd0015c002c029d) (ReplayFast.packedGroup 3 0x21859d80086000a0021831d800860c720021831b800860c6a002184c5800860ef2002185e48008600260021846680086069600218346800860b1a002180d780086174a002181ad81e92003f0091000fc062c00250019846b800660d760019859d80066002200198002800660c760019831c800660c6a0019805f80066017a0019803d80066113e0019850680066003a0019840c800660122001980d2800661792001982c68006602aa0019834c800661192001980e6829f2001f0bd90007c2cec001f06370007c0c24001f059d0007c1f84001f0b330007c0044001f08c30007c20dc001f06270007c18ac001f063b0007c16ec001f00050007c18e4001f06350007c18b4001f06290007c1984001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb3b000ec001c003b0011000ec0004003b0309000ec18d4003b054d000ec18ec003b0639000ec00cc003b001d0010c007c004308190010c2de4004309070010c31d4004300c10010c19c40043033f0010c00840057008b0015c05e4005701a70015c1dcc0057079f0015c256c00570a7d0015c073418290021835d8008610ca0021828a8008611ae) (ReplayFast.packedGroup 0 0xec1aec003b0865000ec235c003b08d5000ec234c003b))))
def a18 : List (Nat × Nat) := [(2,0x38803d), (4,0x3880fc06002b413c07c0200064022009), (7,0x1ac03880c906002b415209e03e81400800300178064022009), (9,0xed61c40bc04b81920a905202200fa07101c00bc05400e), (12,0x6b10e2030013c07d038810006002f0158064022009), (14,0x6b10e203fc1920a905201f40e205001800bc05802a00f8064022009), (15,0x76b0e2047c1920a905202200fa07101c00bc05400e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd3000ec045c0f15001985ec8006600160019841d800660c3e00198330800660c5200198316800660d760019828a80066143a001985c58006603160019806180066015e0019802b800660c720019844f80066009a00198250800660c7a0019831a8006600660019806280066001a0019824b8006600220019846180066094e001982a680066062200198002800660c76001981958006600f600198308800660336001980ce800660032001d81968007616d2001d83698007616d6001d8326800760946001d82c480076137a001d84e28007610ba001d8480800760302001d85ae80076119e001d81ad800760f22001d824e800760caa001d81a280076051e001d816a81c2a00330bd9000cc18e400330635000cc03140033000b000cc28740033089f000cc013400330005000cc2e2c003300c3000cc01ec00330611000cc06740033019b000cc20ec0033061f000cc198400330629000cc18b4003306bb000cc062c003300af000cc0244003304a1000cc18f400330007000cc1bac00330033000cc003400330497000cc00440033054d000cc18dc00330ba1000cc2444003308d1000cc0d2c00330323000cc029c00330a59000cc0d0c0033058d000cc0064003b08ed000ec2dac003b04a3000ec2714003b07a9000ec1e44003b0a81000ec0d6c003b0345000ec1274003b028f03f54006617b2001981a580066065600198316800660d76001984328006600aa0019831a800660a9a00198188800660c760019831c800660c6e001981a68006602ce0019854e800660e8e001984208006614fa001983208006611320019808080066142e00198449820fa001f0bd90007c0024001f08370007c0034001f00110007c0c24001f06350007c1534001f06390007c18dc001f05b50007c1674001f0b330007c0094001f000f000cc136c003304c1000cc11ac00330645000cc288c003304dd000cc027c00330b3b000cc00cc0033062d000cc227c00330b8b000cc18f400330ba1000cc0064003b06bb000ec0134003b0175000ec0584003b0cab000ec2334003b0323000ec029c003b0745000ec2a74003b0345000ec29f4003b01d105974003e004a000f85998003e0b3a000f831b8003e0b6a000f80088003e0012000f84618003e000e000f80008003e0612000f80028003e0c76000f83f08003e001e001d826880076106a001d826480076125e001d856e8007608ba001d833080076114a001d844f800760dd6001d85c5800760c52001d835a800760616001d802a800760026001d8196800760042001d819a800760202001d807b8007601fa001d826380076098a001d826180076128e00348009c2f640027059d0009c18dc002705b50009c18ec002706ff0009c30dc002702130009c1a5c002706170009c088c002701e704d94003e17b2000f85998003e0b3a000f831b8003e0b6a000f80038003e0002000f81848003e062e000f81888003e000a000f831d8003e001e001381968004e013e001383a18004e0dfe001386378004e168a0013815f8004e04260013834b8004e0c2e001381118004e03ce09b28007c2cec001f06370007c0c24001f059d0007c1f84001f0b330007c16d4001f00110007c0024001f08c30007c20dc001f06270007c18ac001f06850007c220c001f06350007c1534001f00050007c18e4001f000f0009c00b400270013000ec00cc003b001d000fc29b4003f0941000fc2d14003f089f000fc2e2c003f004d000fc01ec003f0ba1000fc030c003f018b000fc1844003f0cab000fc15ec003f0585000fc0674003f0323000fc029c003f06bd000fc2524003f0745000fc1634003f0b53000fc0d14003f085503c84007617b2001d8008800760012001d8599800760c6e001d8184800760b3a001d83f080076001e001d801680076003a001f83148007e0cc2001f830f8007e0c36001f84618007e0026001f819a8007e106e001f83138007e0c56001f83428007e000e001f80008007e000a001f831d8007e0202001f807b8007e01fa001f80158007e0ca2001f832d8007e140e001f800f800f610d2003d832f800f6006a003d84a3800f604e2003d8248800f610c2003d8501800f61422003d830c800f6158208a4801ac2f64006b059d001ac1f84006b0a07001ac16d4006b0a5f001ac27dc006b0213001ac0afc006b0261001ac2b14006b071b001ac1cf4006b029705724007e17b2001f831b8007e0b3a001f83f08007e140e001f859d8007e0b6a001f831d8007e0b76001f831a8007e0a9a001f84908007e10ca001f85018007e167a001f830c8007e128e001f86268007e14be001f800f800d6042600358193800d6158a06f68015c2cec005700070015c0044005700010015c0c24005706350015c1534005706bb0015c2354005700190015c219400570a030015c007c0057061906264007617b2001d859d800760c76001d8316800760d76001d846b8007611da001d8432800760202001d807b8007601fa001d859e800761162001d853e800761082001d841f8007615ea001d80e6800760b12001d84a380076189e001d81a1827da00270bd90009c2cec0027063b0009c11ec002704750009c284c002704730009c18f40027061b0009c0404002700f70009c03f40027061f0009c11c40027046f0009c11b4002706610009c2bd4002709470009c18a4002704770009c27dc0027062d0009c0734002705890009c0d0c189d000f831b8003e0612000f82ce8003e0fc2000f85998003e0b6a000f80048003e108a000f83108003e0c3a000f81948003e000e000f80088003e0c6a000f82a68003e0c76000f831c8003e001e0013835d8004e11aa001384768004e10ca0013859e8004e00320013800e8004e1426001384ff8004e141a0013830d8004e113e001384378004e0c3e001381858004e174e001383308004e0d6a001383148004e0042001380458004e030e00128010c2f640043059d0010c16ec004307730010c224c0043030d0010c20fc00430ac70010c281c004309f70010c088c0ded) (ReplayFast.packedGroup 4 0x330bd9000cc002c0033083b000cc187c00330661000cc18a40033044d000cc287400330b8b000cc06940033018b000cc05d4003300f1000cc03ac00330055000cc227c0033030b000cc211400330621000cc198c00330005000cc229400330a11000cc001c003306eb000cc0044003308c3000cc129c00330a37000cc003400330497000cc000400330309000cc0064003b0667000ec2bfc003b049f000ec0074003f001f0010c00840057083f0015c03f41125002185ec8008615fe0021824f800860c760021810f80086146e002182dd800860c6e002180f4800860dee002181a480086140e0021810c8008605d200218356800860042002b855e800ae0b32002b813181d2a0043083b0010c187c004306610010c18a4004303110010c1b34004306370010c21040043060b0010c03dc0043026b0010c1654004307410010c2274004303450010c128c004301cd02ed4007e17b2001f80058007e15fe001f824f8007e1076001f830f8007e0cc2001f83148007e0c5a001f835d8007e10ca001f80068007e092e001f850e8007e0022001f84618007e094e001f81708007e1412001f84208007e0686001f84468007e1762001f824c8007e11520640800ec18ec003b021f000ec18b4003b05bb000ec18dc003b032d000ec00c4003b002f000ec2dcc003b0b31000ec22ac003b0349000ec079c003b083f000ec185c003b0217000ec1a94003b0723000ec2104003b034b000ec0374003b))
def a19 : List (Nat × Nat) := [(7,0x3880fc06002b415209e0200064022009), (9,0x15503880c905802b415209d045022000c004), (12,0x7101800ad054029013c07d0200064022009), (26,0xea070834019a0c905b82b4152088)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x603003cc284c00f3061b003cc187c00f30623003cc189c00f3062b003cc1a1400f305e1003cc17ac00f30079003ec297400fb060d003ec26fc00fb0a55003ec2fec00fb0485003ec0d6c00fb0633003ec121c00fb063d003ec193c17710079807e801e601f600798021801e6124600798040801e60bd6007982f0801e6065a0079831a801e60c6e00798301801e6007e0079818f801e6041a00798025801e6077e0079811f80f22009706390025c01e400970b3b0025c0014009706350025c005c0097007d0025c27c40097007f0025c1b7400970a330025c1c74009706ab0025c21bc009700e10025c012c0fe9007d8293801f60c72007d831a801f6002e007d85ea801f612d2007d8072801f601c6007d838e801f600fa008583df80216113e00858355802160a6e08028040c2d1c0103023f05a0401d6002e0075803b801d60102007585ea801d601ca071c8036c18e400db06350036c005c00db054b0036c019c00db00630036c0f0400db084b0036c112400db0a2b0036c149c00db000b0036c011c00db05350036c240c00db00770036c200400db00e305ea4011e0636004780028011e0c720047831a8011e10de004783ba8011e10a600478023801b600960c328031c18e400c706350031c2e3400c707d50031c24e400c7008104bb4010e0c76004382dc8010e14260043830d8010e0c3e004383118010e0c4e004383158010e0d0a004384588010e14420043832f8010e08fe004383168010e10ca0043852e8010e0c520043818f8010e0c4a0043859b8010e16f6004383108010e065a004381198010e047e004383328010e0cce004385c68198a007f00fb001fc03f4007f005b001fc248c007f032d001fc00fc00870a1b0021c24d4008704010021c18740087023b0021c24ac0087023f0021c212c008708470021c2e341091003f8491800fe0c6a003f82a6800fe0c6e003f82d9800fe0d3a003f831c800fe0a72003f8002800fe1426003f830d800fe0c3e003f8311800fe0c4e003f8315800fe0416003f8493800fe14ba003f84df800fe14aa003f81ad800fe0bfa003f8536800fe17f6003f8319800fe0c62003f859e800fe018e003f80be800fe0b12003f80cc800fe120a003f80e2800fe0352003f80d5800fe035e003f8489800fe0bba003f847f800fe12ce003f842a800fe007e004380218018e0ae2006380558018e0cde006383088018e00de006380428178200b70bd9002dc17d400b70a5d002dc11fc00b703c9002dc2d3c08010015800a8016e0ed6005b828c8295a00af051b002bc14740ee9005583e68015601ce06a08027c0a34009f01e303884013604620c768024c1aec009300050024c18e4009306370024c18d4009309670024c1ea400930be90024c028c009301810024c15d40093085d0024c0674009307a30024c1e94009308810024c15bc0093068f0024c160c0c210045831a801160a9a0045831c801160a7200458002801160a52004582c5819aa0083058b03d4400360a9a000d80068010610fe0041845082172007b009f001ec059413d90033851d800ce1112085c8018c18ec006306390018c18dc006306350018c02740063016505e8400be1432002f8618800be0a9a002f84cb800be17de085c8016c2f64005b063b0016c0bbc005b0a370016c18dc005b02fd0016c314c005b02a30016c1c14005b02e90016c1bbc005b0c5f0016c173c13ed002b835d800ae10ca002b831a800ae129e002b84de800ae027e0640800ec1aec003b0865000ec0d5c003b001d059e4007e02020886800ec074c003b01ad000ec04ec003b0005000ec18e4003b08bd000ec0564003b08c7000ec2174003b0b15000ec25f411610011807e8224a001f0bd90007c18ec001f021f0007c2bfc001f0a4d0007c16ec001f06370007c208c001f0b730007c2cc4001f09550007c1ac4001f01e70007c085c156d000985ec800261412000985ec80026149a0009831d800260c6e00098357800260e460009810c80026042e000984fb800260c160009817a82caa000f0bb304764000617b20001819480006000e00018006800060016000180088000600020009831a800260a9a0009818880026000a0009831c80026108a00098310800260012000f84618003e001e001d825380076089a001d850e800761076001d824b80076018a001d844f800761716001d830f80076009a001d802b800760186001d80c5800760cc2001d8314800760c5a001d800c800760b4e001d8190800760b4a001d84dd800760c2e001d800f800760042001d800e800ae092a002b85b4800ae00f6002b85b5800ae0c22002b8251800ae033a002b82c4800ae137a002b84e2800ae10ba002b80c0800ae1202002b85ae800ae0f22002b81ad800ae093a002b81a2800ae051e07ea8010c2f64004309fd0010c282416d1001f85ec8007e0016001f850e8007e113e001f80088007e1186001f82538007e003e002181a5800861412002185d081252003f0bd9000fc002c003f083b000fc187c003f0661000fc18a4003f062d000fc1aec003f0a1d000fc2e2c003f018b000fc030c003f00af000fc0244003f0639000fc227c003f004d000fc1284003f063d000fc18d4003f0033000fc0314003f000d000fc125c003f0011000fc230c003f04a7000fc1534003f0311000fc0014003f0539000fc18dc003f001d000fc1254003f007b000fc2444003f0611000fc2344003f00a7000fc0674003f0c5d000fc1634003f0669000fc14a4003f0045000fc2174003f001f0010c23b400430b6b0010c128c00430bf10010c1e44004307a90010c1274004303450010c0d6c0043028f03e54007e0d76001f809b8007e0c72001f854e8007e14fa001f80808007e03a2001f809181e72003b0bd9000ec20ec003b061f000ec1984003b0629000ec18b4003b06bb000ec1284003b063d000ec28dc003b06cd000ec18ec003b0639000ec18dc003b0aff000ec087c003b0217000ec127c003b06ad000ec1654003b0249000ec0d44003b02e3000ec2a740945) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x75803e801d6063e00758106801d600da0075803a801fe0786007f849580f2200eb0533003ac18d400eb054b003ac18ec00eb0639003ac18dc00eb0017003ac149c00eb000b003ac22bc00eb076d003ac029400eb0793003ac01dc00eb0075003fc02f414e1007d8491801f6065a007d831b801f60b66007d834e801f60c76007d82dc801f60c6a007d8301801f60c72007d8199801f61426007d830d801f60c3e007d8311801f60c4e007d8315801f614ba007d8306801f6137e007d852a801f617f6007d81ad801f60c66007d8243801f618e6007d80cc82eea00f30bd9003cc03ec00f300fd003cc010c00f30923003cc0cb400f30637003cc16cc00f3069d003cc18ec00f305b9003cc18d400f3) (ReplayFast.packedGroup 2 0xdb00fb0036c03f400db00430036c083400db031f0036c01d400db00790036c248c00db032d0036c18d400db06370036c180c00db003f0036c24ac00db023b0036c01b4089d0075803c801d601f60075807e801d6008600758491801d6065a0075831a801d60c6e00758301801d6007e00758194801d60a66))))
def a20 : List (Nat × Nat) := [(0,0x1c407e030015a09e0200064022009), (3,0x35887102820f003e81e40a8041), (4,0x7101fe0e406702f01600af055027813a090), (6,0x35884600b404901b8080032011), (7,0xe203f01c80b005782b414809d), (8,0x55408801c409a030010006402200e), (10,0x88014009a0300168080022007), (14,0x358871028207d0388134082020), (15,0x16004001f40e206102a8080032011), (16,0x3fc1de0e406002a0120031), (21,0x358871023007c02a808003e019), (22,0x3880ff07e83841bc09d), (23,0x6b12e8027813008003081780b405001b808003e014), (24,0xe2030010007f038817808202f), (25,0xd6216004001fc0c205e02d0140040019), (30,0xb802000fe071032814005e011), (31,0x3880e106082780a204d0200078038011), (32,0x5e010007903b01600aa038), (33,0xe2038018209e038018003c011), (34,0x38816103c8154048019), (35,0x5d22aa071013c09801c00c005e022010007803a0140088030010004), (36,0xeac6b10e205f02f013a04001e40e807003481600a8038), (37,0x155038805102680c005e02d0100074032011), (38,0xe203c415e0a9), (39,0x3c419a0b00500244110085), (42,0x10007903b01d00c205e02c0134070020), (43,0x44006002000b8044018007), (45,0x1c406082780e00600200078038018), (49,0x38809e04c00c005e02d014807802200c), (54,0x1c4078830414209e028813403c011), (58,0xe2030413c05102680b403c011), (60,0xe2030413c05102680a003c011), (64,0x15541820b104f01c005001e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2780658009e019a0027835f8009e0c6a002782a48009e000a0027831c8009e0c6e002782ab8009e033a002784c38009e17ae002785b28009e000e002784108009e00fa002781a48009e06020027819e8009e0ade002782b68009e0c22002782c18009e00f20027841f8009e0c52002783128009e0c420027830e8009e004e007b803f801ee0f1a007b81a8801ee014e007b8054801ee02fe007b8383801ee0c02007b8371801ee0562007b8509801ee13fe007b849a801ee08aa007b801f801ee0c32007b85a7801ee1666007b857f801ee00f60085856080216126e0085833180216152a0c4a803fc0c0400ff01ad003fc01f400ff00f5003fc0d1400ff0881003fc299c00ff0721003fc252c00ff08e3003fc0cd400ff028f003fc15cc00ff0577003fc03bc0a19002785ec8009e0602002780c98009e01ea002780678009e0a92002781a58009e13fa0027816c8009e05b6002781a18009e11c6002780bf8009e0d96002784028009e129a002781a28009e0aee0027819c8009e004e007f83a9801fe066a007f8147801fe01de050c8013c2f64004f02b10013c2b4c004f0a490013c0994004f04d30013c11f4004f050d0013c009c0f09007985ec801e6035a007985b2801e60d7e0079831c801e601ae00798002801e6033a00798587801e61042007982b7801e60c22007982c1801e6067a0079835d801e610ca007981ab801e6167a0079803b801e61162007982ab801e6000e00798180801e60692007980c9801e60c6a007982a4801e605160079803a801e613fa007981a1801e611c6007980bf801e60d96007984a6801e6068a0079819c801e60ea600798569801e604ce0a48803bc06b400ef0639003bc18d400ef09610531401b617b2006d831c801b60c76006d812a801b60496006d8476801b6000a006d80d6801b6161e006d8410801b6067a006d83d2801b60d76006d8432801b60c66006d846b801b60326006d806b801b601a6006d8065801b60d7e006d831a801b60a92006d831b801b60602006d8036801de05160077803a801de13fa0077816c801de05f6007781a1801de108200778364801de0ea60077819c801de03ee007783d4801de0f1e00778024801de014e00778054801de0aea007781a2801de147e0077808c801de0dc600778471801de1632007782c1801de065a00778407801de0766007781ea801de03d207e2803ac0a2c00eb0301003ac001400eb01ad003ac2c3c00eb0821003ac0cf400eb07a5003ac0d2400eb0a37003ac064c00eb00d7003ac033c00eb00cd003ac205400eb06bf003ac18d400eb0549003ac18e400eb0637003ac1c8400eb0345003ac1e3400eb09cb003ac276400eb0351003ac02a400eb017f003ac158400eb0707003ac217400eb033f003ac0ac400eb0601003ac261c00eb056f003ac2c2c00eb05830308401b60d76006d8432801b60c66006d8180801b60682006d851b801b6069a006d85f4801b60b12006d8587801b6035a006d80c9801b6019e006d835f801b60c6a006d82a4801b60c72006d831b801b6009a006d816d801b600f2006d841f801b60516006d803a801b60c12006d8386801b6068a006d8196801b60f1a006d81a8801b60152006d8396801b60e0e006d81aa801b6067e006d8158801b600da00778300801de00ee0a12803cc2f6400f306bb003cc219400f30633003cc28dc00f30be9003cc162400f30b0f003cc06b400f30193003cc035400f300cf003cc1afc00f30635003cc152400f30005003cc18ec00f30639003cc01e400ff06cb003fc253400ff007d003fc0d5400ff00c1003fc067400ff09c1003fc1c1400ff0841003fc0cfc00ff02b1003fc2b4c00ff0337003fc2c4c00ff085d003fc189400ff07c3003fc181400ff0621003fc2a8400ff0a13003fc198c00ff01450023401f60b12007d83d2801f601d20820803cc28dc00f30589003cc001400f30635003cc0d4400f3017f003cc1cb400f308e1003cc0d540f49007785ec801de0d7600778432801de0c660077816d801de065600778458801de06020077851b801de069a007785f4801de0b1200778587801de11ae007780d6801de03260077831a801de0a9200778145801de00ea00778304801de068a007783c6801de1396007781a8801de02fe0077819c801de0e0e007784d0801de162e00778569801de007e0077819b801de161a0624803ac2f6400eb0a37003ac001400eb0637003ac0d2400eb02c5003ac0b2c00eb07a5003ac27dc00eb0355003ac0ba40e59006d8587801b6035a006d80c9801b6069a006d8002801b600da00758458801d605160075803a801de17d200778319801de0b12007783d2801de104200778180801de069200778304801de068a007784e5801de13b2007782b08217200eb063b003ac18d400eb0359003ac2cf400eb07e7003ac1f9400eb034f003ac0d1411fd006d80de801b60326006d835f801b60c6a006d8531801b617d2006d80be801b60bba006d85ca8216a008f08e30023c1aec008f06390023c3174008f019f05f4400fe17b2003f830d800fe0c42003f8333800fe15fe0664800dc199400370aa3036a4005e000a0017831c8005e138a001784178238a00070bab0001c006c0007000303ba4002e0c76000b831b8002e0c6a000b807e8002e01f6000b83018002e0b72000b834e8002e0b66000b80218002e1246000b801f8002e065a000b803c8002e064a000b803a8002e00160017852e8005e0c1a0017852a8005e08ae001781ad8005e0bfa001782438005e0f720017808d83062001700750005c18d4001700790005c152c001700fb0005c03f4001700430005c248c0017032d0005c18dc001706030005c00fc001705b30005c1a74001706390005c005c0017031f0005c08340017006d0005c23b400170b470005c112c001703c90005c115c0017062d0005c149c0017000b0023c1ee4008f06290023c1194008f06250023c019c008f06210023c1874008f0047003bc14d400ef0903003bc200400ef0077003ec038c17a9) (ReplayFast.packedGroup 3 0x7580d6801d6161e007583d2801d60c6a007582a4801d6032600758013801d610420075803c801d611020075806a801d60d7e0075842e801d60f8600758550801d611c6007582bf801d60b020075806b801d611ae007585fc801d6009200758081801d60ace00758340801d60d7600758432801d606ae0075859e801d600ee00758458801d60692007581a2801d611da007584a5801d606020075803e801d601ea0075803a801ee0e42007b819a801ee051e007b80778143200f309cb003cc276400f30561042e4009e17b20027835d8009e10ca002781ab8009e167a0027851b8009e161e0027803b8009e11620027846b8009e11aa002784698009e035a002780c98009e01ae002780688009e019e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298180800a6067a0029846a800a611a60029807a800a601de00298076800a6066a00298014801460a420051828f801460ea6005183d58014615a60051808e8014602a200518339801461492005183d0801460bb20051835c8014600a200538029801be00de0071803881fc200f70635003dc135400f704bf003dc019c00f70b330254401d6000a) (ReplayFast.packedGroup 0 0xa617b200298458800a6068a00298476800a61296))))
def a21 : List (Nat × Nat) := [(1,0x155038812e094044006002f014808002200c), (5,0x71018209e028813403c011), (11,0xd621c409d01e40cc06402c80f803200b), (13,0x5fa2e884b01580a802680f006002a), (19,0x6b10e205040fa07903a016c082020), (20,0x35887102820ff07603941b007003701a40cc06403001780ba05a02a013c09804a024011804e01b), (31,0xc6c5d10e203c405c02c), (35,0xd621c403d81c00cc064), (54,0x1ac4d121c40a083ec1c20cd03f01f40f407903a01c0082020), (58,0x1ac438814107701f40f407903a0150082020), (59,0x6b10e2050410007d03c81d00c2041), (60,0x6b10bc02000fa07903401740b4038), (61,0x1c407883381980ae0270130058027), (62,0x5f010007d03d01e409a03c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x865003fc18c400ff0a5b003fc22c400ff0121003fc1aec00ff0865003fc18c400ff0635003fc0d6400ff0a5b003fc2fa400ff08b1003fc207c00ff0123003fc162c10b9007b815c801ee0b4206fc803ac18e400eb01a1003ac067417d1006f80c8801be00de0071831c801c60c6a0071829c801c60afa007182b5802aa00df06370037c18d400df07fb0037c02940ffd0049802481e3a00cb02eb0032c0ab40e05006180308019600ca09368036c2f6400db08d50036c22cc00db06190036c01b400df0a930037c2c7400df09ff0037c2d3c00df00610458401b617b2006d818f801b6102a006d831b801b61726006d858d801b613a6006d85a1822c200a70bd90029c18ec00a706370029c2a4c00a70b1d0029c2efc00a70b4f0458401460c3a0051842380146012a0051804b801461096005185998212200530bdd0014c2ccc1529002785ec8009e05a60027816c8009e13fa002781808009e039e0027840a8009e0d7e0027831a8009e0a92002780028009e0516002781658009e0052002781968009e0e1e002784e88009e068a002780288009e13960027819c8009e004e0053858b8014e063e00c88028c073c00a301930028c06bc00a300c90028c208400a3031f0028c0cf400a307550028c1cec00a3073d0028c0aac00a30597033d400a617b200298180800a6146e002981ac800a6069a002982c4800a6039e0029846b800a6102a0029831a800a60a9200298002800a60c7200298405800a601ae002980c9800a6035a002983d2800a610420029819e800a6004e002983d4800a60f1e00298024800a60052005181a880146066e005183128014615a600518314801460d920051838180146063e006c8013c2f64004f00050013c073c004f01ad0013c2084004f05890013c0ce4004f05610013c2c5c004f031f0013400a617b20029819e800a6039e0029831c800a60c6a0029840a800a61016002980d6800a603260029806b800a601a600298065800a60516002984fe800a60686002981a5800a60602002981a6800a60b120029846b800a60d760029835f800a60a920029831b800a60f52002983c7800a6009200298053800a60152002982ba800a6066e002982b2800a60dc600298471800a615a6002982c1800a60d92002983a9800a60be20029818f800a603ee0029801f800a60ede0a188013c2f64004f06bb0013c2194004f03570013c2cf4004f0b0f0013c01dc004f08b10013c0014004f01ad0013c1e94004f03490013c18d4004f05490013c064c004f00270014c2084005300790014c0d14005308810014c2fe4005308ed0014c252c005303010014c0cf40053007d0014c235c005300d70014c0354005306bf0014c18e40053085d0014c0124005306810014c1f0c005306d70014c159c005303390014c040c00530aa10014c1b8c005308e30014c16040053057f0014c160c005306110014c01d4005309fd0014c0b6c005300290028c01ec00a3028b0028c1d4c00a30ad30028c099c1491) (ReplayFast.packedGroup 4 0x6490034c0784102d003b85ec800ee0a5e003b8501800ee0c32003b85a7800ee1432003b85a1800ee1426003b831b800ee0b66003b834e800ee0c6a003b8301800ee0c3e003b801d801a610760069845b801a600d2006b8484801ae0d56006b85bc822ca0077052f001dc280c00770619001dc284c00770a53001dc286400770635001dc18dc00770603001dc18ec00770c0d001dc1f6c007708b3001dc2c9c00770835001dc1bac0077006b0626400e617b200398491800e6065a0039831b800e60b660039834e800e60c6a00398301800e60626003982a3800e60a8a00398291800e60a7a003980c7800e6012600398509800e60c760039818a800e6014a00398054800e600760039801c802561862009585a7802560ec2009583db80256041a00958494802561422009581848025606b600958368802560a56009583c98025606720095814c80256053a009583d4802561572009583208025606760095843280256142a00958414802560c32009583158025615820095831380256130a00958311802560c3e083a8048c0014012306230048c20dc01230b210048c2d54151d008f8047802460c720091831a802460a720091800280246153600918336802460fde009183de802460346009182b1802460cee068a8046c2864011b0c310046c1534011b08f7040d4022e000a008b85878032200b30bd9002cc016401170b270045c2d3c14210085850c8021611660085859380216113e098e803fc1aec00ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbfd002fc2f6400bf0c07002fc2c9400bf0b1f002fc28a400bf0afb002fc017c1425006782a28019e0a7a0067803381e4a00d30a530034c1df400d30b830034c0c6400d3) (ReplayFast.packedGroup 0 0xd706250035c188400d7083b0035c198c00d7061f0035c198400d7))))
def a22 : List (Nat × Nat) := [(19,0x1ac43880ff07883bc1c20cd03e81e80f2041), (20,0x18d8ba21c407882b8082031), (28,0x2e8071025e0e1060827802e015), (29,0xc685d02aa071023c0e1060827404e004), (36,0x75635887102f817809d02000f207403801600a8038), (40,0xba61c407882b8082031), (41,0x6b12e9071017809e04d0240082021), (44,0x2e807101c209e048008403e011), (47,0x5d00e20300082021), (48,0xba409e04c0184082021), (50,0x4001fe0fa070835c17c0b7), (51,0x4a006e03001780a402a008), (52,0x155038811e07082f013a094048822804001f00c805801c004), (53,0x197838814006002a0060028), (54,0x35897483880be0480104042010), (55,0x7102f207603701a00ce05e02c015c07c038), (56,0xe204d80ec06702b811c07c038), (58,0x6b10e201ec0e005b), (61,0x1e20e505c02c01520a6), (63,0xd621c40bc03fc0f807903b017c0b001f), (66,0xba057e2aa046013c098048016006e00a), (69,0x35887102800c002080f8070020), (70,0x2e8155023c11804f026007c037010007c034011), (71,0x1c409781ec0e406002b00e004802000f8074028012), (72,0x32e174038814006002a013c09c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1660 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1660 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1660 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1660 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1660 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1660 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1660 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1660 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1660 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1660 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1660 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1660 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1660 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1660 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1660 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1660 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1660 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1660 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1660 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1660 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1660 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1660 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1660 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1660 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1660 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1660 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1660 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1660 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1660 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1660 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1660 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1660 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1660 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1660 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1660 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1660 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1660 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1660 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1660 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1660 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1660 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1660 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1660 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1660 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1660 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1660 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1660 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1660 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1660 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1660 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1660 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1660 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1660 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1660 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1660 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1660 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1660 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1660 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1660 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1660 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1660 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1660 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1660 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1660 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1660 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1660 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1660 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1660 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1660 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1660 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1660 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1660 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1660 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1660 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1660 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1660 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1660 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1660 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1660 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1660 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1660 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1660 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1660 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1660 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1660 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1660 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1660 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1660 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1660 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1660 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1660 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1660 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1660 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1660 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1660 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1660 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1660 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1660 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1660 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1660 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1660 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1660 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1660 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1660 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1660 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1660 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1660 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1660 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1660 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1660 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1660 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1660 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1660 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1660 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1660 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1660 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1660 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1660 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1660 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1660 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1660 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1660 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1660 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1660 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1660 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1660 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1660 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1660 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1660 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1660 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1660 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1660 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1660 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1660 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1660 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1660 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1660 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1660 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1660 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1660 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1660 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1660 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 60, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1660 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9148) : outRef i%2≠0 → outRef i/2<1660 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9148 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9148 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9148 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9148 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9148 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9148 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9148 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9148 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9148 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9148 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9148 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9148 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9148 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9148 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9148 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9148 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9148 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9148 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9148 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9148 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9148 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9148 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9148 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9148 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9148 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 60, newAt (1600+i.val)<9148 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1660) : newAt i<9148 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
