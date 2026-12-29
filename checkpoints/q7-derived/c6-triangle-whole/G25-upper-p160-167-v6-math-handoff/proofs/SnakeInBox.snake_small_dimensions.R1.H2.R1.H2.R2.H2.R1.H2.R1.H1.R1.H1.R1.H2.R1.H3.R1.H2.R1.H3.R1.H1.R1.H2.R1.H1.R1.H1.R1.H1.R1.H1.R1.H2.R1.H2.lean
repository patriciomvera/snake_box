import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1bbcd151c9c7262bb0e051d18b16337a932a47a90926e291d1074c040d8035f2ffc35d2fec35c0b6c1dd27001db07681d826c01d71df841a0b082c10b202c610302bf15485600cf0550151c54606c41b00cd43340ccc41b1058410103c110043c10e0ca43250c902d40b3c2ce04101a0 else 0x7da8e805558eda60e97da5ce968a566945a4e2924a43ce973a614103b78e275660e245704e265b14c0f4994c0a5b20c0ea4da92225e097927390f027155c41f9d1fa1ecd3051f247d01ea91d3a596956a50a90c15ae90b109525c0dc2940a4ce90a421a8e607b50ec43881e8437c77f) else (if page < 3 then 0x3ea0fa96ade9c1a3e0e473910e5a3919a7b3959b1969d8e58a6f29a9a682996a58e904a3de8ec34e4d4534e0d3e6be0d436cecba42e4596d2e74b9c6bd0b9f6c5a8eb202c7fb1fe87fe1ff595e2010801658c7fc66fa98ea44853814e453a14ec57666118f610cd9c1660037ba6302ee else 0xa64a988a606979a5be95fa53293ea45a9c45bb96e05bb56f2a71e991a602978a57a94ba4f5b2f6cc5b2e6cc15d557515df578a9c6a64295d6b11ac26b0e9c34f913fb6a3d3f66fc53f86a2e9ab4c799d14c6932a675d31d67413276755c0a6ff921d487122a488d226489698fa49dab8)) else (if page < 6 then (if page < 5 then 0x93aa4e986ea1668616184851e1968bde2f685ea29383f20f681ae3758dd9fd68dc636d7f4e29a7ade28d8a31eb67d220f083f60ee816e06d77de05c7ec5f5f7d55f507d3ddee77b1deb779de907a3de8b616d85d61ad85e61b18726eb29d4a74e9d1a726993a626982a45e9d2a7429c8 else 0x9fde7c1642190f64327a79e998c9922e491909642d97fe42190c260490ae60790b25fd980e6828d6d6fc5be627855ad5ec57bd5e993dd5f157a95ed99361d887c61d097de1fd87525b094765f8842210793ce10481c2073960dfef9631fee9621fec9615feb96124f493d5ecf93b9ecd) else (if page < 7 then 0xdf02f507e01609e2a8a19e36791a28a8a8a2727639c2a7169c267189a626a09a8e8d29862615985a61d985e61ea0fa5d697565e6975282595a27ee959a7f1911e445913a446a0d23ed8faa816a06e8158fe63eb8d163448d2e3419f8e7db9f6a22988a22229f7a2256aa5aa57fddff4 else 0x28b8a1322ec8b922ac8a5228088d221c88321e8874217485a213065617798339e718e172adca87289c8d7225c7071b1c5870a9c187041c046fd9bdc6ec5b6a6d49b466ccdb016b2597864980015d3d64454494f8500d32c49b122c43f909a3ee8e603520c162ea49d6253081415f4435))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x4d513514d4134f4b3d2cb4af52b54abd2ae4aad2aa4aa128049fd27e49f527c49ed27646491914619184459d13b44e913944e113544c911b4469119445d11540b502940890214020fdf3f68d8235c8d55330ccc032f0cb432a8c9c325cc8831f0c6e310cc402aa8a892a04a7c292ca41 else 0x5190853ff4fe43f64fd824f013124d813024d0855211c8460d8c3610cdc32e0cac3280c8c1de06f81ba06d01a50688114044410c21c434f07941cf06a014504b410da84aa0fa805c3770d5b896e21b856e11b7f6df9b7d67a594a65257e45f7d7ce54e93934e493864e0d3814df5376) else (if page < 11 then 0x7789aff6f51c68717dc5c43e10fa6fb190264059006f39bcc40ad02670390254091bcf6f2cc116d01b3a27489d4274d9216c5494963e5af322e88b26d108b16c79b1822c1afd6bddaf203c00f45cecd304c416ad5ab16382e192065654b7c47f5593252d0992500946424950b422d087 else 0x42dd77751fd482658285ca17a8b6a17659696527cea2f67bba2d27baa2ca8ae8e162a79ede2669eda86ba1628548f863ca9cde3e09b9e3d596fe6e68c6a55999f2325954a67b8922268933625d9cea4c99992662997e4c578e24c078de4be8972258785e2557f61ebb7a45e3977d9def)) else (if page < 14 then (if page < 13 then 0x560d3994b7519660b96a56e81ad7695cccb2af1be36fadbc86ce1aef66e9c51701c05d6569c8072198319d95a3f9b916a999e158c729dc9da83aa09a822a00a7fe9fea7f29fba7ea9f9a7e29f7a7da9f5a7d003f0e160cb9c40bd38331818a08e7f03afc95e2f855c806483a33d00101 else 0x3330abd6e365fe7edde12835e2ad8320f5843300390844cf03b7417880d1c7c9d6a3125c8d2303efc9906a1199f3ff0d1c2edd9e077c6a024f9d802050400c4ae197c000c04c37e1f88a1988293f3cfcd3f10fc30040841210083e20dc83020bc025008c016005001d247c9202470915) else (if page < 15 then 0x9d622b77bf83120a628048269edc831a0c7936263e0fddeff7bb1eda91f64819b0df049d4e757825a0977a0df179f5203a80d9f0fa229411794e578023d5b55af1326a8315de41901cc5c901c2432d5f388b53ec7ed531268e26675c0d62c1381fd98754a7a13f684f5e8dbb8a815910 else (if page < 16 then 0x3d24f3c0a3503d41683e20a4028c0fb162a0818614127c4bc13d1481521148512544f2143422b0814388094424a8214a8b0e948f0084defa97066b49c5e6ba7c01f07826e25188ea01280465eaa0fc257844e76680427679da289e8aaa1227c65f24938e4b97e7a0358491b479d4a72f else 0x24c48f55d8c3388da27b306ee7005b95fc858a60415fe9f267b0e3297f14eed486670191c18216cd430c063652f9601e71a149aab9c3c2103ae149205c8b4c51d07294f614775858f3906fce3e0d4608f0ec6099371016705a19df372c6550ac96235de17250e999ee13e80053cf9aac))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x69b63090849b2713510b60f7496f2e8896592002a97b75ad16db9ba14e6982f656da5866ed9bc4b7d19869658305a9d5854e6d95c6f91b0a44851226dc42760dd86f93800bbc1a89acf6c25adb9c6895092e0be2634c3655c710b442910a55bac8ed5bb17fd04ad0390484aca0e18321 else 0x8b79b9e0ae473d92a65cd78b25066b787220ae13258c619386e55a8322f26b578720a8113828b1b9d6cc05f085400bd034407cae4a82882d7f2875967502ba024439f0e81bb664a88c46a200906b2844c40c8349046c8be71841c6a8346a91ebd0713991acc1ec07726b41adf9acda72) else (if page < 20 then 0x12e04e2243171b09ac2ad478104f26ec22c1fa4d225b0434d1fc8d12121c4c524044702400327480c1290d31065418e4da4f99be708886e38c9de2b249c11e5da93f29bf5c4d52b89c88e590bb6edd056a81903322fd6e26fa571d2368f4f6b8e00b0a688f443d10f34999ad46671289 else 0x433438e13386f21cf013f1d7c7571c901fb11c89832508d0148d40d700c026a1e29e863c9872d1ce594c07f90460f383421a7c2261aa96db12d65534c4d9cf872a3177f846c539301b642a89526c6d1b03504bb29702555036e561711867e1944c3128057cc71010365be098e503403c)) else (if page < 23 then (if page < 22 then 0x37acccd2060fd63f5cd4b72f422f5dc51cd5201c6311982305358e6e8f388705fecf30390848c6ee959a91867d06f74808a2e8162795d61f3b703cc6c1224aa254b0b7dc492524a1bd80d2a671a180e4369156bb0a05dff47d93e847dce4e6b8044d6ef9a823b7d03e33d40b60c00aef else 0x237a45d0f4e120011c75c713e86c99022525714f3f056c74d9181bb3020ce3b23444679a7618733f473098200a3a2e0246048209d1fac2d733ed84d0ebd92b03a53e04d38817398c9e090d9ada9d927d144f0c714f8486d137c3f69aa673c7315f5a710ccc766c46883794abe6b399b9) else (if page < 24 then 0x5a8c05b7d09d5d6e3913e379005a86b0a02689caae4a1cd6e749d53c7995f4174a26867d0de66744884574a9cb23b6d75a5da545b4dea7548b050f92b55f320890d3b08a4766489d09b2420999878c96e6db54d43e820163abc4734c807188d7a24756dd5d6091e0b06ab657b6dd5720 else (if page < 25 then 0x2b641c961bd8524c8e54679f5fe58345ec98ba879d0d115dc47715d26e0dc845369c3989ed66d70ea41d6e1cf118325eee618cf614f5962507c54f321b1ee523f11e294dc3047c6a0381e507933e5a02c859215e3e25ccd3e4e2343e34f053c2d8d7558222a76d233176aa0c2756284e else 0x1e9cb42264cf102e24ed70c04d2a03407401b30f2342f87020a386a35ad15ae1c440a91b3418305e9213380d3ae2eb0ceb38341b91ac0ba823c4bb0758c74f070d5ce573070411ad1ef76003972428dd71e6c2cb1eb89691ee074b1b4033104d10a97f8d8660d15eaa2e864ae80de23b)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x5b9e6e525a86c71eecf6c82614f973858802d20d18624e0b3622c9d06c2d4c38cb87972c3a76c75254210a3e1db5b095dd96ba3c81b21c4e7131bc6048824c72e09de004c175893db770251b021d29dc91c3dc3d146425d5d25471a80e8ad5aae30101c40b0519c06e4e7422e1b84518 else 0x945e52a94ade3696ad28f2e804119365049881dda22300d232eacfe31ab87283f888f7720c7454911dcc5138fa3094db4358015ff617171a6eed28a48f039d071e5495854b578f09751974110b94923c3412e26c893a350761c9fc94ec499a25c55362bd86e1ee8d003e2a3438b5e70c) else (if page < 29 then 0x8ec4df020562f076e9dcb978227c76ce418a05e1eb814634e6850034997a851986e61a744e0b1763dc2e974e8397169c5970c68aba0ba56ca0ea8649852443a1368aa2f9d12604b01281fbe6993b046a18d7e5711b75eca74d9513a840e80a28e5af53965ac73cdda68301e2989da5d7 else 0x4c9108d1e101ca00d805f48923a434b849888cdc49002418b498434e5861ae57dd89cf1cacfa4781de64851a0e973d208226594028cecf975108e660264685746668f8ab07916f087321c6a1f53ebcf84835a8e2a3726a598da1567c61cb776265b876f88167460f4d8b8e2ce8c122f4)) else (if page < 32 then (if page < 31 then 0x37b264e1ea5b936c00b0d875988f2425bdb39209640e89b817cce19825583aa67ee5c66191897622988e6261f03624189460f5a2c5e0dd708e319fd777e1da5374e4d96d95b49d5a41a16a0e2c309890630e82fe40aa796133c7bf845a9f344ac953a7c938e40dc9f90e7928834bce67 else 0x438e0aa388dc297141110201956698a00ad1c2cf4816749c61361617588854d1a25bab39566810aec1f94f4c77a621674f5659dca1abe76a534971244fc7d937e9c641ace41e2dc11421f4c8fd1af016a51f5ae46b656de40c474203fd1fc2cb9c9839d188c7abdda5791c4a07875b0e) else (if page < 33 then 0x480a4287a72181658808240d40af85a971002b9b8a681d1e65e460d25d28abb214c51568d844b06cdda47495e0f7f918ae7480b54240c9896a51c4293467d25edc6ab5ec920448158fe57a17ba5e595236c4885f718846f1a408191a3a0d44140e611e1889483100ac6c0d74202e6680 else (if page < 34 then 0x8bd43071ae0e88346535c1dc44e161455db0bd9e031a5e38962265e111766020ad987661de3286e0009f02d18791d88efa1b906e51e68f980c1870c059655697c54cd37852d81fa83d21c78cc470fdb9c71fdb9d1ad9d4d7a756cb85514408e094151f6e308820dcf74a09c992ec4be8 else 0xa84c1ad1e014051e04a040a826110ea00024804a273c3076407a82fd33fa5623adcf175904f85145a7e79ac86ca134d9a2381a17e8b514231691ba26e90755))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1df5d403e6142426d974d1e86a6b391978a000080b8a94cdc3f2e3750ce14616d54064211da0752f949f1e45f7b4e163762d1c74b20454a89a1c95e1d3c79e1890621138809d010074315c92c0474cf9c207c81d1d3871a107095d1d1c79062d87759a3c35831c081e1c64d591f180c2 else 0x6326a6ba9aea6b0d5ea6ba9aea6ba9aea6ba9aea6b00f87ff452aa6ba9aea6b60fcb91767ea6b3fd0ac5838567c980416aa9ad9837a4cb92752606052a8d509be61295c198890170820543a6e01d7174e76047ee52b98ca21f8927002200b79618b563a21e00b14495762d1f97629eef) else (if page < 3 then 0xa9aea6b1b2a34ea9aea6b67d2a6ba9aea6b3525bd7a9ace9e44dc41777d89151c8c0591fdd2aa0c1aa6b0168d29a9ac71ea9aea6ba9aea6b5c351f029d8043a9aea6ba9ac77aa9ac14702caa6b02cea6ba9ac699a9ac9902bbc4af34e01861b62a6ba9acafba9ac78fa9ac77e221c781 else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9ad8baa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b1ddaa6b31bea6ba9aea6b98d6a6ba9aea6b906c95091cd8c8a9acc1ba9adfb80c146b9a9aea6ba9aea6ba9aea6ba9ac99f4f5ea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9ad8d4)) else (if page < 6 then (if page < 5 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9ae832a9ad736a9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9ac770154aa6b1cc6a6ba9ae4a1a9ac28a20faa6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b7e22a6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9ac7d0a9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b) else (if page < 7 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9adf7fa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b) else (if page < 11 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b)) else (if page < 14 then (if page < 13 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b) else (if page < 15 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else (if page < 16 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b) else (if page < 20 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b)) else (if page < 23 then (if page < 22 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b) else (if page < 24 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else (if page < 25 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b) else (if page < 29 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b)) else (if page < 32 then (if page < 31 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b) else (if page < 33 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else (if page < 34 then 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b else 0xa9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6ba9aea6b))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x104042019008e1020808403b8404201d008c101080740238404201d00ce1020808403f0404201f008c1010807c0330404201f00ec7c23b1f08cc7c2237c03e01b00bc742330807402a00db603b00f806ed807c03600bec03e01b005db01d8074037d807403600bec03e01d00dfc03a01b005e402e015004d701b805c00f5c06e01f00bd700f805c00fb807c02e007dc032017003ee01f00c805fe01900b801e080c4042011a203100880368804401a009c402200d004d1008803c0130804401e009a20110078036200f00680268813c02200f9e02f00f803e780bc01e00b9e02f008803e7807c02200fbc03e011007de011007801fe011007801e7804401e00bbc02200f005fc02200f005d1026804401b3405a011006cd00e804401b6807402200d9a0110068016d008803400bd008803400b6807401a00bb402200d005f402200d005c9014804401324032011004d201900880269008802400b48044012007,0xafd0acf0aa10a730a450a1709e909bb098d095f09490933091d08ef08d908ac087e0850082307f507c8079b076f0743071506e706b9068c065f0632060605d805aa057c054f052104f404c6049a046c043e041003e203b40387035a032e030002d302a70279024b021d01f001c201950169013c010f00e300b50087005a002d0000) else (0x15c09e047003d142138a0490228017140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e0041fc07e03700fff01f80ec06ff80ec06e01ffe04101f80de080fc06e01ffe04101f80eeec0f603b00ddd81ec07602bbb01d80ac0377607b01f80eeec07e03b00dcdc23b3708ccd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805edc0ee03f01bf102080c4023c4082031014c101880a4023c4082031016c101880b40230406202f008e202f0148046080c405e0299784b65e12997847e5e111de031017803e5a111b4056025006eb01d80bc057d80bc05600b94847e5211d948447480c4052025938427380dc04e007ce037017809f380dc052027dc052027003ee02f014809f08104042011,0xad10aa30a8d0a5e0a2f0a190a0309ed09d709c109ab0995097f0969090508a1083d07d907ab077d0750072206f406c6069706680639060a05db05c505af054b04e704b80489045a042b03fd03cf03a103730345031702ea02bc02a60290027a02640236022001f301c501980182016c01560128011200e400b60088005b002e0000)) else (if page < 3 then (0xc205d02c80870817c0b2021c205f02e8146be15daf8437f817c09e01fbe057027807ff81840be01fc205f027807ff81840be04fc205f02b807ff81840be057c205f02b813f0817c0b601fae8566ba14bae851eba145ae84aeba10fae8436ba109fa05d0268077e81840ba01dc205d0268077081740aa01dfa06102e8157081740b601dfa06102e816fc81840b2019c20590248067c81840b2049f205902a8067081640aa019f206102c8157c81640ae019f206102c815ea2109e2061028804788144092011c205102480478814409a011c205102680470814409a049e205102780470814409e011c205102781268813c09a011e205102781369e141a784469c06e02f014009e04a023003a9c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce037017809e04a023003b7814409e00fde051027812f6817409a045da0510268037681740a204dda051026812f5813c09600ba48506c812408a009,0xb080ada0aac0a7e0a680a520a2409f609c8099a096c093e091008e208b4089e08880872085c08460830081a080407d607a8077a074c071e06f006c2069406660638060a05dc05ae05800552053c050e04e004b204840456042803fa03cc039e03700342032c031602b2024e01ea01860158012a00fc00ce00a000720044002e0000) else (0x17d0a0df42777d09bdf425f7d096df42537d08fdf423b7d088dec2bbfc0f606b01dfd03d816c077f40f606b01dff03e81ec077790b0de42837909bde425f79094de423f7908ec081e40d20598103c81d40b3e40ee06902cf903b81d40b3fc0ee05701bf903b815c06fe40ee06701bff03c81dc06f710b0dc428371094c081c40d2051e206d0348147881bc0d2051b78577881bc09e02ffe07103780bff81c40de04fe206f03380bff81c40de067e206f03580bf881bc0d604fb6852fe81b40ca02dfa06d0328137881b409a02dfa07103680b7e81c40da04de206d03280b7881b40ca04de206d03580b7881b40d604dfa07103681ae040f2071034f90348124053c40d2049014f903881a4053e40d2065014f9034819c053c40d2067014d842836108cc081840ba051,0x945092f0919090308ed08d708c108ab0895087f0869083b080d07df07b1079b0785076f07590743072d071706e806b9068b065d062f060105d305a5058f057905630534050604d804c2049404660438040a03dc03ae0380036a033c030e02e002b202840256022801fa01cc019e016f0141011300e500b70089005b0045002f0000))) else (if page < 6 then (if page < 5 then (0x1ce0af054829edc15e0a9053f08304142091c10508264123c20a104e82470414209d048d08274132091c1050827c123c20a104f82670414209f04cd0827c13a091bf04f826c12fbe0a104f823e8413e09b047ee827413608dbf05d827c137b60bb04f826eec13e09b045ed82ec13a09bbb04f82741373e09d04d822f5c16e09f04bdb826412e087d704f826412f6e09f04c825e7c132097043e8824411a089d1067824411f9e0af04f823f3c15e091047d0827412208dcd056827411b5a09d0468216b413a091046e682b411a08bc90548264113920a9048822724132091044d48264122089c9054822410b920990448216a4132089042cc8244112085c904c822410f52099044821e64122089043c081c40c20418103c8184083020790388106040fa061020c081f40e20418103e81e40830207d03c8186fe17dbf85e6fe171bf8586fe141bf84eefe137bf8446fa179be85c6fa161,0xaad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a023b020c01dd01ae017f0150012100f200dc00c600b0009a0084006e00580042002c00160000) else (0x1d60cf066832f9c1ae0c9063f2831410a045e506a831408baa0c906281179419a0c9062ea83341920c58083041620418083041620a180830417e0a1ff05f82bc13ffe0bf05b827ffc17e0b7057df82dc15e09fff05f82ec13ffe0bf05d82befc1760b704fff830417e0afc105f82dc13f820bf05b82bf0417e0bb057e082fc1760b7fa05f02f01760b2055026bec17609b01ddd82ac13603bf605f02e016e0b2053025bd817c0b805b82c812c036f705b825c06fee0b705380dedc14e09701bdf82dc1660a7f705c82dc06f720b704b80dee416e0a701bc041e20c1058e082c4152091f105882b4123620ad0548247c41820b1057e082c415e091b105782a4123820b105782b6c415e0ad054f883bc1620afef05882bc11f7e0b1057823fbc1620af053d882bc15608fb1056829411b620ad0558236c415e0ad055f582bc15608beb05d82bc157760af055822fac1760ad055dd82b415608beb05782b41575e0ad055822eec15e0ad055df82dc15e0a7e705b82bc14f6e0af053821f9c16e0a9053db82a414e087,0xc390c0a0bdb0bac0b7d0b4e0b1f0af00ac00a900a600a310a0209d309a409750946091708e808b9088a085b082c07d607a70778072206cc069d066e063f061005e105b205830553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x11600b89004c3801e1400b0107883841830107e83c41c30107f83841830107f83c41830107f83c41c30107f83f41c30107f83dc1bf0107f83ec17ffe0fb06d82effc1f60eb05dfe83ec1b60bbff07e83ec177fe0f706b82dffc1ee0e705bff83e41ee0b78083fc1e20efff077833c15fde0e706782bfbc1d60cf057ff83bc1d60aff1077833c15ffe0f107782bffc1e20ef067fe83b419a0adf1076833415bfa0f107682b7b41d60cd056fe83b41d60cdf90748324153e20e90728327a41ce0c9054f883a41ce0c9ff06f833c13fbe0db067827ffc1c20df04ff0837c19e09fff070837c19ffa0dd0668277741aa0cd04efe83741aa0cdfd070837419bc20dd06a8337f41ba0db04eee836c19a09df906c8324133c20d90648267e41b20d504cec8354192099f906c8354193e20d10668327841a20cd064f8834419e091e1068833c123a20cf0648247c41a20cf064e8833c19a091ef068833c09fa20cf065813f6c19e0cb045e7833419608b,0xb610b4c0b370b220b0d0add0aad0a7d0a4d0a1d09ed09bd098d095e092f090008d108a208730844081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x198098026008c0318009e04c010003c018fe07c01f80f0013fe07801f80e0013e00660180098013cc0640130090013f006001c0080013c0057010005c013f805601e0058013c00560100058013f805401e0050013ac05400b0050013f804e01e0038013cc04e0130038013cc04c0130030013cc064024009804800860027812004000f00433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3aa055d1028e481271c08f7e03fbd01edc80e6cc06762031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d,0x83507f907b00774073806fc06c006840648060c05d005940558051c04e004a4045b041203c903b3039d03870372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x30015c07302000bb381800ae027010005d980c0057013008002ec806002b80900400177802b00e60700167e038015807c03000b3f01980ac03e0130059f80c805601f009002ccc06402b00980480167f030015807e02000b30015807302000b3c01800ac03801000599c0c0056013808002cfe05702b00fc02e0167e02b815807c01700b3e015c0ac03c00b80595c0ac03980b8059e00ae05601c005c02ce005702b00c002e0166002b815804001700b3f81f00a803f01e0051f80f805401f00f0028fc07002a00f80600147c038015007803000a3301900a80260120051fc0ae05401f805c028fc05702a00f802e0147c02b815007801700a2b815007301700a38015c0a803000b8051980ae054013005c028fe05602a00fc02c0147e02b015007c01600a3e01580a803c00b0051580a803980b0051c00ac0540180058028fe07c01f80f0023fe07801f80e0023fc07001f00c0023f807001e00c0023cc05d0130074023f805401e0050023ac05400b0050023c0057027808002e00f6002b013c040016007b3013c04c011807bf81f009c03f01e0039f009c03c01cc039f00f004e01e00e001cf807002700f006000e7c03381380780270073e019009c03c0120039980c804e013009001cf805d02700f003a00e7c02d813807801b0073e015c09c03c00b8039f009c03c008c0399809c026008c039e009803981c0031980c804c0130090018f006002600e004000c64030013004802000630015809802000b0031e00a804c01c0050018,0x1156111a10d11088103f10030fba0f710f280edf0e960e5a0e110dc80d7f0d360ced0cb10c680c1f0bd60b8d0b440afb0ab20a690a2009d7098e0952090908c00877082e07e507a90760072406e806ac0670063405f805bc0573052a04ee04a50469042003d7038e034502fc02b3026a022101e501a9016d012400db009200490000) else (0x52025002da029012e6023ac0473808e5011d500e8057a015002d500c80572015002f4032015d804ee013a804e5806c0175806c017b007802e5803401758034017b006802fc01a00b8e017003c7007801e7007801ee00f003ce009003dc0120079401a005a803400b140120058c0273005c60079801ec00f180166005b002f6a3abf40396ec2357ff03e01e007e03c01c3f01f00f003e01e00e1fc0f807001f80f0060fc07c03800f80780307e03800f80730307c03800f00730307f03c01c007e0380183f01e00e003e01c00c1f00f007001e00e0060fc07003380f80600277f038019007e0300123f01c00c803e0180091e00c003981c0081f80e006001f00c0040f006703000e004e0207e033016c07c02600dbf81f00ae03f01e005df80f805701f00f002ef005701cc0e002efc07002b80f80600177c038015c07803000bbc01c00ae038018005df00ce05701e009c02e,0xa930a730a530a400a2d0a1a0a0709e609c709a609870968095609440932091108f108d208b10891087208540833081207f207d307b307940774075507340721070f06fc06ea06d906c606b406a3068b0673065b061205c90580053704fb04bf0476042d03e4039b0352030902cd0284023b01f201a90160012400db009200490000)) else (if page < 11 then (0x21c10bf40ea055f2075032fd03c81d7d81cfb81cf3811c04fa40ce027de069033f503281176819408ba40ca045ea069032ed03481979808f5808f981af3808f2808f5819738196d812c037ec0be05bbe05d02dd7023805ef815c02f640ae017b2057023df02c815ec815402b640aa045ba05902af3009db009f302dd7009f302bdb02bd5009f302adb02ad702ad100c8054026012008a004a203100c80540260114009f408203d8203d00ec101e80b7e80f40770407a03bf204101cc101c8066080e4053e4072037e406e019e406e0298203901bf500af5012ca015f402bc8097b01b80cf280b404b94052025,0x762074d072c070b06ea06d606c206a10680065f063e061d05fc05db05ba05a60592057e056a05560542052e050d04ec04cb04aa0489046804470426040503e403c303af039b03870373035f034b03370323030f02fb02a4024d022c020b01ea01c901a80187016601450124010400e400c300af009b008800750062004200210000) else (0x12e03700f806002f015009afc07f03d01d80e206e03080fae007503881b80ca0500185c010007103601a00a0030e28134093ea0e506afe83d41abfa0f5072fc83d41abf60eb055f683ac157ee0e7063fb83a41cfda0e5062fa83b41cbd20e5062f583979c1cbba0db04dec835c12fba0d5062ec835412bb20d5062ed835f6c1abae0d5fd05e8276f415a09dfd06082f70417a09dfd05e82eef417609dbd05d82b70417a0bbb90548267041720a9f905c82dee416e099b905b82a7041720b7f405e02e01640a404a7a8257d414b4a095f505ede8296f4167720b3bb05b82cf9415a0a5ad0528217941520a5a90528216b41520a5d504e8257541320959904a821674132095ab04d822e9c12e087a7044821f1414a08595046821714112085,0x8ed0896083207db07840761073f071d06fb06d906b7069506730651062f060d05eb05d605c1059f057d055b05390517050204ed04d804b6049404720450042e040c03ea03c803a6038403620340031e02fc02b3029e02890274025f024a0235022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000))) else (if page < 14 then (if page < 13 then (0xc6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63506001032f18d417403ae046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018e8071507503980d4066e58717073019b8b1bb41c8064e046d906d016b6c1abc1a8054d606870660133ab1d041e0070e8071707501aaaa022810800a00268832e8320091da41f80f803e01e3b583e00f1c506701038a0ce06071418004ee202eb8803ae202db88036ed60fe03f76b07e01f39f1c5f8a1bb7811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746e816a6d315feaa02181080060024400e204d017808002200e0067702ec1600af053023a000fd07d03e41b80bb9d01e807c03c01d80a8035dc0be05802bc14c08e80030417c0bc05b8280081c507283378a0e5064d0018008002080f80600208f013c07c02000f806802d3a07f83ec1d603e01e00ec06401ac105b810406f4603301580900470035e01f00ec04001f00e805802800cb002000c205e02e01400417008803c012005,0xc3c0c0a0bd80ba60b740b420b100ade0a920a600a2e09fc09b0097e094c091a08e808b608840852081307e107a2077d075a0737071406fe06e806d206bc06970672065a0642062a061205fa05e205ca05b2059a0582056a0552053a0522050a04cb0467041e03d4037d033402dd02ba0297024001e90178014900ff009000390000) else (0xb4c09c00e5a604c00638a0fc070033019007c0306702fc16e0afbb05b82c015e0a6047022edc15e0a90488217b817c0b005782a811de20d1067830014209c04c7702f815e0aa053023b801bc0c005f027c13809a04c0258041c409b017c0ae0410135540050018009c4027810406002000880300111c030815407601f00ed0018007102080f8078038010554042802800d780b005682a814808ced610106081f00f1c406082fff41aa0bc05c02c8148099be02000fa07403601700792c038819407803001680abf01c80de06a033019009c02e0114d80de06701f00e006e03200b75638181c40de064027d700f806002e81680a804c9701b807c030017808e8207902a80f007003201200778813608f015c070026010007c0355e03f01800be05d02b013b341920a404c823010bbb0d5fd00e2e06f02780be000c105f02f01700910205e40e803c01c00c805201d002f903901a80d202901100480140060025b00e006d035019009802ca501a80b404e026012e1004800c004001200600243009802c0080034014004a0030010004101e00dc04001fda05d027813608afe07c03dc1cc0d6e406a03301900b405602a00880255d03901a80cc0640115440e406a03301900450d03901a80cc0640114240e406a0330190045c80b405602a008802400a0030012de07202d01580a8012b681c80b405602a004abe07202d01580a80129881c80b405602a004a1a07202d01580a80128481c80b405602a004ada022009002800c004af808802400a00300121e022009002800c00484808802400a00300128a022009002800c004bc81d007803801900900297d03a00f007003201200528207401e00e006402400a4740e803c01c00c8048014,0x13b4138f136a131312e4128e1252120911b3116a10ed10a31071100d0fc30f5f0f2d0ee40ea50e820e2c0dd50d7e0d0f0cab0c5f0c080bbe0b5a0ae90a920a490a3109f2099b093708bb0864081a07c3076c070806cc0690062105d7058d054304f9048a044003f603ac0362031802ce0284023a01f001a6015c010500ae00570000)) else (if page < 15 then (0x2000ff07d03d81dc0bee006c83581a80c804c5c028013209604a02229406a02d013009600a9401a00600290130023f01c00dd06d0350199bc0be04f826812c08ed0058024411c08c0445f02c015e0aa053023bb81600af055029811ddc0be05802bc1540a6f107703b01d00d00584b00d803001680a8019b00b804c8258128088d0058028012208e04458028012208e0460223841bc0dc06c03401410007083781b00d00504001f20f40740360171b00b805002641280888003fc1ec0ee06f02fa000ff07d03d81bc0bebe050027c1340960476f028013e09a04b023b1814c096047022010f700b00548298148088f807803a41cc0e40647602f01600ad0520233b01780ad0550290119b00c104e82641110007e83e81d80dccbc6350a0030010003e01e00e0061c506482179c19e0be05b82c015e0aaaa801f008803c0097e04001fc0f406102b80f806f7e04001fc0ec06102d80f8077d58e0607d036819805bd00e077804001e40e807103380de000fa07403580ec06002d0124b807c03701800bc054011003df010007d03981700791e01f00dc04001f00d004400fc409b01640ae04101371416e037d805c028013209604a74037681c40de064017e502ec15a09d047022fab1c0c2e00e404001c40dc050024810405bc5058828409dc4059f1417603bbc02000fa07903b01a00718004101f00f007003001780a804c0200077702f81600af04d822fb819e0be05b82bc152091cc06402e813003a00c4b807c03701800bc0540290076d835783581a9c402080ffa01bb40d4066032702358f1018a045,0x122611dc1193114a110010b6106d10240fdb0f920f490f000eb70e6d0e240ddb0d920d490cff0cb50c6c0c220bd80b8f0b460afd0ab40a6b0a2209d9099d096008ed08ca0874083507d1076d0721070906b2064f05eb05a1053d04f304d00487043b03f203650335031f02fc02a5021b01d2017c013300cf009d007a003b00230000) else (if page < 16 then (0x58010006102f01700b0020b002000c205c02c01400412803400e005202601200225006801c00c00520260124b00d803c01800b40540249600f006002d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc02000f207603a01a007110028008002200e00600226007002000c405c02c0084780bc03e010007c02c00e8f017807c02000f806801d2e03700f805e02a013003ae007103701b00d00500185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c03e01800bc0540260074b80dc03e01800bc05400e880140060020008803801110018008002200e006002220050018008002200e0064600b003801000640280088c00e004001900b00500119e0c905802801320910475600c005902b01500900188e00f004001d00d00500191c02e00f004001d00d005220050018008002200c0045b82bc1520a40488222000fd07a03ac1760adf907b03941b00c905c4001fa0fa07a03b01770007c83d81e80c905c7082e013209604a0222e014009d04c8258111c20be04f826812c08ef406e03601aa0c404a6e02f014009d04d02537017809d04d0250119b80a004e826812808cf007783a81cc0ce0574001c20de06e03601a11802c008003201600470030014209c04c0242020fc07c03c01c00c0bc05002741340940464041fc0f807803801810107f03f01e00e00604041fc0fc07c03c01c1c00c00508278138098f005882b81580a80487402e01520a60520223a01700b00548290111ec0ee074039c18c0a6f407603a01ca0c40526502a813408e046022fb01600ad0550290119e00c005882b0150090be02000fa07a0360173fc1f40f6077037817dfa0fa07a03b01b80bc,0x13fb13a4134d12f6129f124811f1119a114310ec1095103e0fe70f900f390ee20e8b0e340ddd0d860d2f0cd80c810c2a0bd30b7c0b250acf0a780a2109ca0973092a08e00897084d080307ba0771072806df0696064d060405bb0571052704de0494044b040103b7036d032402db02920249020001b7016e012500dc009200490000) else (0x5f40e805c02c01540880148e017007602000f80740297e03f81d80e206102780fa38025010007401e00bfa070836c19e0cd04d7f83c41c20d506783165006801800a401e007fd07a03c41c20cd05ddf00fe07d03c8170077760b0056829012208bbc02000f207303400e39419a0bc05682a8119820be0548274122040e706482dc1520a40445b82c01520a404c821e000ff07c835416e099bb0500274128091045d0017608002080ec0417803e81e40c2049014c001fe0fd072833417700070836c19e0cd0504001820bb05782a40817a03f01f00f606a02d4a80d402e01600ac0152603300b805002700378839c16e0ad054f502e815c0ac055eb02d813c0970437e03e01ea0e406a71019e04f8003fc1fa0f406e02ef000a004101f00f00700300100044018008c004001840bc05c028010407c0300104001e20ee07403401800ae0540240061c80b4056011007402a00a00358010006102f013c09202000cdc019e08003881b00be04f0184b008202d015009003a011b801c40d0061027810405f7004001c40d806802780c2f008003c81d80ba05501c58010006102e015c0a00208c00dc04001900a004400f6003e818409e04d020807e3805c01e008003a014005e803241820a9050024411d1c03e818404001d00a0033fc19e0be04f826812c08eaf01f80be05a02b013803d0e027007802000f005001a1c04e017004001e00a0035780fc06002f81680ac04eaf01f80c005f02d015803d50038014409c04c024004290068028012408c0440045e010007903b01d00b0038bf02000fe07a034819c07d7c04001f40f407402e00f23805c01e00740340140065b80fc07003781a80cc04e9701b807c030017809801d0802400a00300090030012c008003081780b005001058010006102f01700b0050,0x148f143813e1138a134012f712ae1264121b11d11188113e10f510ac1063101a0fd00f870f3d0ef30ea90e5f0e150dcb0d810d370cfb0cbf0c830c470c240bda0b500ad30a5509f3098f092b08d4087d082607cf0778072106ca0673061d05c60570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then (0x1c08d5e06102f815009fc20de06e033c1920a004cc4009e0300100044018008e046af03c81840b40598f01840b603e01d808003e00eb704b80fc070035019807c03001780a804dc40a082000fa06101000740191e030816c07c03b010007c02dc08d5e07902d01640331e02f00f807602000f807402dfa0e106f03601a00a09401c40ca03801800a4011c20b00488238118088dd805a02b0153a003800d406603201838a03800c17ec15c02ec6e0c002065f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04ecb80c002065c05d00eb1a02d806d8d015c02ed0c0c802473e07503980d4066dd80da06b01680ad7441580a801600a2fd02b015002c01471607203800c8060dd8118030816806e02000c80227406b02d80f807803b005f1025011802c0104052019008f102fc11e04001fc0ae02000fc780c205701f00dc04001f00d4600b002900f806402c011e046af02d01580a9c08d860d502d015b811abc1ae05a02a7f03f41f40f807a03801b80c005e4600b00370100074032016e203641aa0c105271427407a01f00f007603700d710182041a080ec06002d01000740177c04001f40d806102a80f25c04f01f00c005e02a0134a00d006501c00c00520269401c40ca03801800a404d7c04001f40f206c03580ee3804d01e008003a01a00a5f010007d03a01c40d603bc105f02ec1520a004881025803c01800b4054011002ca009203801800a404c0248e00f004001d00d004400b1e027810406e01f00d006620049018008002200e0065e409402a00d003801800b,0x121911cd1177112010d410700fe50f810f1d0ed10e6d0e240dcd0d840d520d060ce10cbc0c970c720c4d0c280c030bde0bb90b940b6f0b4a0b250b000adb0a9c0a5d0a1e09df09a0093a08e3087f081b07b70760072106e206a3063305dc059f053b051804c1046a041303bc0365030e02b70260020a01b3015c010500ae00570000) else (0x7101b60c10550274133ac41c0060aa8029008802801355022005002480c005a02000f8047341780b005682a8149f20e5066832415b9a0c9056826410b0007c83d01e00e406c03201700a8e046af03f81840be054aa8110027812406002000e8046aa006402200a004f4037681f40da066016f101f20c905782a4133ac0cba1c50260123811abc1d80d606a033c19a08c03076a35781c40de064027d54009c001f20e506c0324171b00c905c026412c085de05d82dc13e09a04c823aaa04400a004d01800800320110074a0070030014808c01155022004f02680c0040019008f4035785f80fe07d032015009e04101dd54026804401a0068c016007002000c804fa001c80b405602a0048014006002740376808fb501680ac054011c700fa05b01d808003a019e7c6edf007203001680b205602a0120025760ad050027412808baa8110028013405e0290100047ab1c0c0fa06d0330136aa012402200a004d54027804401e004aa8110028012406002f010004401955022005002781140600200088033b51abc0d40660326603200d406603201300910006102f01600a0038010006402c014e806ed03f81bc0c804faa802f008803c009abc1c006002d01580a910027812406002000c804401dda8d5e02388014009e030016808002200b880140060020008803800bc08d5e013e046af039c400a004f01800a4040011003f6a381c780bc04f01f008003e016008ca00ce04901b80c0052011a081740aa03c01c00c80494104001840bc05501e00e006402401076a03901a80cc06402d01580a92803281240700300148046c008003081700aa04901000475881680ac054d6207f030817c0a9f20f607403541920b8e046af03f817c0a804f,0x13c313791354131512a21259121d11e11170112410be107f10330fe90faa0f370eeb0ed30e890e400dea0d770d2d0cc70c470c080bbe0b4b0b260ae70a900a780a0909c0095a090e08cf0890081d07aa076b07150698064c060d05c1055d053804d4047d0458043303cf03b7035302fc02a5022701c1016a010600d40095004c0000)) else (if page < 20 then (0x4b823c0b703700dc06002f010007c03400ec004001b808203e01800bc04c0200077403400f007003201800a404c02400a4001f40f407403881b80d806802800f25011805b81a006e0300148080032008bc04a010007903b01a00600290045e02500b704001e40ca03701800a6000fa07903380dc06002901258010007d030815c04001d00bc400e2061018008002200e0045f807602f015a08c02080c40230007d03a016c07c03b0150076fc08003f81d80dc06b01f00ee5c03e01d80c005e026008802e800bb040010407c03b01c0046c008003e81840bc05801000765c06e02080f805e02a008803a3c05e01f00ec04001f00e803a000fa07402d80ec04001d00a44009e04901800a40400110074700c205b01d808003a0148f00f804001f00b00340177804001f40f206701b80a65003801800a404c011002cb0076030016809002200b9601f40d603b01800b40492c03881ac0760300168093c41dc0be05d82bc15a0a6e7c715037813c05fcf8e2a06a0336e02800f806002f013008002200e00444009e04901800bc040019008fc83d01ce0c905b8267d01780b805902b4132085a081a40ca03c01c00c80291801c00800320160088017811abc38817e04001fc0dc05e02a00fba01bb40fe06f03200bff41e80eb06e0334177ac41e0070bf40ac05401c4082031e2050410007f03880c005e017e203fc1fa0f907002725c07103580f8076030017809b5881a80cc0649401c40ce04101b80a4049d5cd63ac4047ac4027d58e0617c04001f40e206602e00efab1c0c0fa071036819af808003e81e80c205501e710282057020809804001900a7100fe07d01070234383380fe05f02a5d82bc15a0a40488232fd17442500ac05400dc0600260044001f40f407402e00ec04001f00e80531a02b8150037013e362e882b8150037013e3405702b007602bdb46af070836413205602a68707883841a204e02663406082c405c02c,0x160f15841507148b140e1390131f12ae124b11e71183111d10ba10560ff20f8e0f2a0ec60e620dff0d9b0d440ced0c960c3f0be80b910b3a0ae40aa50a7309f70993094a08f4089d084607c6077a0731070c06c0065c061205ae057c0525050d04f504dd046a041e03c70363033302e7029e022b01ae016f012300e4008b003f0000) else (0x10007903b01b80d006702c011804db807c03b01800bc05a0240070032dc0bc04101b80c005e02000f803b0008203e01e00a404c02400c80462004f02480c005202000f80478812c08e00c005a02000e8016aa044009e04901800b4040011aa8110028013c05a02901000478814104001f409a02000e8046aa04600b0037010006401400888013c092041014808002200ee202000f207403380f8052016a082ec0fa07102080ec05a015be047010007d02d80ec04001dbe04b00fa07a038810405a02ae406a03301900580280128012a008803801800a802800c00497816006002901300800320089401c409203801480900239e0c905b82bc12c088043d800fe07d030813c09a0209601b006002d01200740236004001840aa04900e8047c019007003501980c80488800bc05a020008802c0112802480dc06002f01480923805c01d808003e01d00647007602000e805002200b8e01f409a02000e80500231002800b404001100700223c06102780f803e016008df010007d03601840b603b8f017808203700f806401dec0ee073833c1920b7054dc00fa071034014008202dbe01f40f40710308137c419e0bb0578298123c407c832415a0a904cdd82c015a0a404e822e3807d0268074032011e046af030817c0a801f8c0094040019007801e5007903280c00520268c016008201d00c805af007f03c81a00c20579401a006e02f01680a6f808003e81e80aa01d8e01f40aa02000e806bfc1d60cf06682ec15b0007f83e41ca0b7054d740c802c0140094009fa0e50668324153cfc1fc0f003f01c3a083c012007000865e0600240080010ba409e04e007803974813809800e0062aa833018004c02073f07e03c00f8070e0602380030417609101ddb02000fe076037017807c03801b80c802d8008003881b80d805002080f8078038018460210038014008003a01900b004000c004,0x1585151514a6143613c6136212fe1298123211ce1168110410a0103c0fd80f740f120eb00e4c0df50d9f0d480cf10c9a0c440bed0b960b3f0ae80a910a3a09e3098c093508df0888083e07f507ab0762071806cc0682063805ee05a4055a051004c6047d043303e903ad036e032f02f002b10272023301f401dc019f0115008b0000))) else (if page < 23 then (if page < 22 then (0xba009e00f5d004e0073f81f80f90600046e8169c045748b52022ba45a704f008803d7609f04d821810974822009c04c01400820300088038011abc38817e07f03e01aa08003c01b80bc03e9701fc0d603b01b80c005e029b802000e206e0328140061ac40e710027813406002000e804401d7807c038010007c03201600a00380117e01580a802080c6c012c04001840bc04d02280f006002d0148082000fd07a033415a09d8f017807c02000f804e000c10548274122040b002000c205c02c013c041c08d5e05f02a013c03f1e01f008003e01300773e03501980c9c509b017c0ae04101d80df88100060828358197438a0cc0646b032e87140cbac0cba1c5028813c023ab838a0e5d6065d0e2801758197438a085bc02000fa07903401600718008003f81d80dc05e02080f80780380104700b802000e8068019ac0cba1c502afa02f016e0b205682a4129c408003fc1f40ee06f4600f205501b808003e019dc06d034019c0cd06202301156e08003c819407803701900c0052014a081b40ca03c01c00c8029ac038a085032cb007602f016809002200b8003f81f20f407403981c00d6064031416dac0cba1c506aeb102f815009e01fee07303781ac0d0067832819004ee8070235785f810007f03701900bc05401f00ee000d004101f00f00600290130080011a00c5058024411c085ed46af0b802000fa0710370140060029e800e003881bc0c8060017f5638185c010007d03881b80a0030014eec030817c0a801fdd807f030817c0a910038812406002000c804401dda8d5e07f03881bc0c9abc1fc071037819009f8007d03081780a004d02080f8070020c004001a008203e01e00c00520260127102f811c04001f40c20250100076aa04b807c03701780a805201100255409400e0060029013009002200ac003a010407c032018009003a019,0x152014fb14d6149a14751450141113d5135512c81264120d11f51191111510d6103e0ff40faa0f600f090ebd0e730e410dea0dba0d7b0d490cfd0cd80ca60c740c1d0b930b490b170ac10a770a2009bd094008e908b7086007d507a3076406f4065a05dd0594051404bb043b03fc03bd0359030d02c1024401c7015600e300700000) else (0x2fa0b704001e40e805801e00dc06402000c8053880fe07e03e01c00c10504700c205b01d808003a00ce2030415c0ac0540280121550220050018008002e0110040013581974aa81c5088013c06002901000478183c00e1c408003fc1fa0de06bfe83c41dc0e806802c3f41e80d806a8334192094d6214103e81e40c205a02080df5885801f008003081780b405001071409a005aa81c402080bc05a01f008f101e20c105070303901a80cc064ed46af2aa04b80e406e03200f80760300178038009c401f807e3004901b808003e01900a440092041016807402200e8003fc1f40ee06f02df901a80cf066032418a0af0548274123f40f2071030812407002000ecb008202d01500a403a011e202fc15f740aa811e05d827413603e0100058022004d6065d0e28397581974aa81c5088013c06002000880225011805b80dc0600290100064022005e2037813e09a04b023afd02b0150041018804743035c16e09904a00a4022009e20504100079030815407803801000770017e06102a81063805c020808003a01400668833c1220700260123b51abcaa812e039019009e03e01d80c005e004ed46af037819009e02fcb80bf04f80e805dfc0f907a83000234104001840aa05001e00e00640240105f805802b414009104700a0038018e202fc13fac41f006102d01640a9c407f82ff2f87141980c8c6c5d1077033c17c0aa04f80b80518d01bc0cf05f027c12c02e00e75638181bc0c804f017e0013c08203e01e00e006002000f804f0008203e01e00e006002f011808001d0007103701b00a003c01680a40190007c83941ae0c505c7f83f01f40f807b03801bc0cf06002fb401980b805802ac1520a60488238110084d604f026012e089d6210106081f80e15541fc09c03f0072aa83c01980700265d00480042aa83f813c07e00f5d004c0063b5169c0b405602a55507f03300fc04c,0x158614ee1497144013e9137612f612d11287123e11e81182110f10ec1093106310240f7d0f5a0f030eac0e620de50d830d2c0d090c7c0c4a0bca0b4c0b020ab60a5009d20996093f08f6085c081007d10795071706a406810635061205e0056d050704bb043e03c103510307028a020001c401850146010700e200a3007e003f0000)) else (if page < 24 then (0x1dc0c505f02ec1600af05680eae8026006e02200b80280099209104502273c19a0b00568280122084aaa0fc07001f00c155415c0a801700a2aa83f013c07c00f57e01b806402e00a0027101e20cf05782801237401820a100e0063b81d80de06e036c1a00cf066824009d748aaa0f004c01c003155415c0ac01700b35707101dc0a602700b805801eaf04f823c1098d8aaa0cc05b013006d5a091046821b1415209104502273c13e08f0424001fe0e406a033c17c0b7c905482281139a0ad046821bb817c0af05682a411c084afc5550096782bc11e0848a0430212800c004001fc08203b01c00835885f81a808003f81f40dc06402a013c07dac42fc08003f81f40dc06402f015007dd58e0617004001f40e20640278124061f00ae04e01e00c205d02b015005dfe0fa07c83b81bc0befd0708274134099bc02000f206702c009ef012407603700f8074033ce0c905c02c015e0a90444400a002f014808002200e00458010006102f01600a001dc0040014008203e018008002200e0047f03f01f20f002080c0040011e806ed03881a80d2029bf45d105602a004bc08d5e1c408e82000fa07903901b40d406102e01680ac0250110080029c409b01a40ce03e01c005bfc19e0be05802bc1540918003e81d00c205b01f00ec04001f00b6af07001a80cc0640307141e00e505602a0082031e283941c009e04e0104043b60bc050027412808ce2050008203c0180082200500248104052020008803bb51abc0e4071036819805bc08d5e55408f04700c203e01d807c03a011e203e815e0ad04d7e83e41760b805902901297e03f81e80f206102f00f806f7803e81e40ec06102c00de5003701780a40480110046f02dc14009f04d023b5885801ba0d604e82000bc0580287e83b81d80eb06502ec155c00cc05601f40e206d0305f010007d03881940b803c,0x152514c21469143a13e413a51366132712db1291125211d51189114a10e410b51069103a0ffe0fcf0f780f490f1a0ec40e9f0e700e4e0dea0d5d0cdd0c5d0bed0ba40b680b1e0ac90a730a0f09b8093b08d8088c084d0765070e06b8063b05ef0598054104f804ae044a03f10364032702d1026d021601bf0176010300ad00570000) else (if page < 25 then (0x11c02e00ec03e01d00cca00d002f014804400ffc0fc07c02040e2041be01f40f206c02d81075783f00e206d03300b7d81ce0cf06482bc153e20cd05d82c015a086cd05d82c015a0a4045f7030416e0af054823b880f605c02a413e087e203701b00c104e82678814101780b40520118e00ec03a019008802ef007f03e81e40b0037e204b80e206b01780a6f007d03c81840ae037e820f007001c00c1cfc1fc0f803f01e31a0710150041018d5507c03c00f0070e203d815e0a904b66032017406501d73f07c03c00f0070e203f41b60aa04feaf07001cc0c1c08d5e16006a02000fa06102f01400920450107882f815e0aa053023b0016e09e04e026412c0940480223b483f01f00810308107b587101fc0fc01071007e02fbc02000f20760368194071c409701b809e030017801f1a02b8150090018db017807c03801b809804001f009f8833c15e09104602238816104001f40e806101c008003a014bc04a010007903380dc060029e203c415a0a9aa80c0042810407c03701800a403a0190057882e01520a60520222ec1600af056829011955038812c09400b4052026008d5409604a007603801680a404c011ba009c0480104043aa0c505e028013a08c8003e41e00d50500264123ac0cba1c506782c0140099048fc82700c2041010f203301900c505c02801320880425d204f0270120041010ec03241520a004c8252e9027013009002080872f81780a804f020808358871010204101065f0e28107e41dc0e706782dc1600a90530278122036cbe1c5068833c123dc0cf05f02c015e0a60427e83ec1f20d905d8267880ee05802bc13e084e203f81e00ce05802bc15a09f04772035019e0c505802a41400910427d837c1ac0d4,0x13b5136b132112d8128e124211f911b01167111e10d4108a10400ff60fac0f620f180ed90e9a0e5b0e1c0ddf0da30d640d270cf50c5b0c120ba20b560b170af40a9d0a460a070997094e08d0086c083c07af0766071d06b70644060505bc056504ff04c30453040703be0372032602e702c2023801f901a3015a0110009f002f0000) else (0xaa812e094019407c03b01b80c005e029008e002000f205702080f80780370100066d80fe07903881b80bc03e01b80c802dac42c007f03e81840a8050024811404180080030817809e04902080f8078019c003f81e40dc05e02080f006e020aa812804280dc06002901200440150007d03d01e40ec06803080e003b55038814101e00c005e02000f80138812e08f01dc06002f010007c0232808c00dc060029013007c032011d6216004001f40c205e0280124041c408f82000fe06e02f00c005e02696047008203c01680a803a01a008c001e40ec07403400a404c0240044a0230030014809804001900b0046fc08003f81c40b604f01f00eefc08003f81c40ae04f01f00de3c07f02780ec04001f00e8046aa071023c05b00f80640220049b80dc060029013007c032011aa81c409704a005e029008801aaa04b00d803b01800b4018006b803c00e206e0308124082029e205f823c08003f816c04001fe205f825c08003f819c06002fdd81c40a081840b401f00e806adc0fe07d03080ec06e01f00ef1026c07902b80e004c01f9400dc060029012003c00fc4060010403e01d00c8046f008003c81d80e806100cc700fa06101000740340148e01840aa03c0100074035fe0e406082bc1520910425b8178082037017807c023c408f008003e01d008801ef008003f81e40c205501bde010007f03c81600aa0378e01f40c202d00e806802310030813406001d008803b8808003c8194082030014f101aa0c104e826813208488014008202900c8044019c403f81e40ca0410100053c013c07003501980c801eaa81c401800bc05a029008d540e2047803e01900880265c07f02780dc05e029008c780fe06101d807c03a016b801e40e206c03080a4023c409701ac05e02900f80478807601780a403e019008f1023c02000f806401c00bc0052026010006402c0058003c81d80ca030014809b880fa05e02bc13e08bbc01e40ec07103281078811e00f806402200bb804f8274132091043eaf07001e40b405900cf602ec1600af0568293f419a0ad0550290119b80cd0568274134094,0x17e8175b16de166115e1156414f414811411139e132d12bc124911d8116710f7108610220fbe0f5a0ef40e900e2a0dc40d600cfc0c980c320bcf0b780b210aca0a730a1c09c5096f091908c2086b081407bd0766070f06b80661060a05b4055b050204ab045403fd03a6034f02f802a4024e020401ba0170012700db009200490000))))) else (if page < 30 then (if page < 28 then (if page < 27 then (0xe0607d03d81980c803bff07e83d01d80dc05e02ee3c0bb01f00ec05e02b013808003e016afc5540e204a023c11801f00c005202000f80640232e037013c07c03001780a8023c00cc064030017409801d0087fc1bc0bb04f826812c08eff077833c063bc0cf05f02dc13e09a04502139f83fc1f00f007303941760ad0408107880b0054829010007902c0104040019ba00c005f02dc13806101080779f83f01f00f00408107fc1a80c1050027c13408eed46ed0780380102041ba009e04c00dc02fc08cba1c502d015b1b02b815809002080c6000f907b03541700999401c40ca03801480980236003e818409e049010007c0338dc38a0c0dc06783141600ad05002741220848003e81d00e20680308134078030e8012807001c40d406001c00dc0600290120023880c10548246fc08003f81d80e206b01f00ef5885e01f008003a01c40d406401bf101ea0ef05802bc15bc407a83bc15e0ad04ec600aa03801b80a404001f00c8047b51bb41e0070ed46af07801c35887102e207d03c81c40c91c01d808003e01d00880163003801b808003e01900a0023880cf060028413809804b024010c084cbc57f050810004401c00c7b03681980c8022009002800c004aa81c40940460070030014808003200a0037283141780b805902538a0f0072838015c06f0305d2060828409e02f011007802400f00265d0e283940ab2e037010407c02f013007c023c80cf05f02dc1600af0424700b804d01d808003e01d008eb10e201f80f8070bf04b81760b704001fc0dc03e01d80dc06002f0075d008c027013003801000580119781740ac02080f6fd05c01f80c805602a0100071037019c0a004f01876a3a09abf8b1ac0cba1c50725f010007d03c817c0b603c01dfe83841bc0d0064827c13355023c05e01d80dc04001f0070012aa04780bc04f01d80dc04001f0088012e007903881b80d80500278134061d0023c07202f015007c037010007c03a00e0026002ec16e08003f81b80bc04101d80dc06002fc0030814008203e01d80e00600110070022aa0440108050027811406002d0100064023d58e0612e038819007c03b01b80c005e00e,0x1884183817e2176416bd165915f615a01571150e148e141013aa135e130812bc127d123e11f211a8115110ed10c810580fe80f4e0f1e0eba0e470dfd0db30d420d100cde0c850c2e0bca0b4c0af30a8409f709ae095708d708a5084107eb0787074806a3063d05fe0557053204f3048f043903c6034602d5023b01a4011a008d0000) else (0x1c407c82c015a0ab054f101f20ec05802b4153c407e83e41600ad054dd82c015e0ad04e8217880ff06682c015e0ade2030406202ced45a703081680b2019d6068707e82c015a0aa00e804401bdc0be05d82c015e0ad0536af09403f81f007e035019006002f0148093f41f20f106782bc123c407f833c14009f0426ec009f1027407f02d80a803b1e030815c07c03700f8074035c407f830416207d03c80a40471c01e00b404001d00d00640232c01e00c005a02300e80465007903880e0060029011f100fa079030808c04001d00a76b0e203040fc0788f016c09e03e01d808003e011e204e80ba05b01f00ab880ee06782c015e084ba01c40a00300082030ba01c406001040432801b80c005e02900a80235887100f607002df102f207603701a00ce05e02c015c07c038e204d80ec06702b811c07c038d621c40a082000fa07903a01840837c04001f40f407902680f35887100f607003301931b17443880f101700b2fd17442580ac05401340780300155540e204b825011001800bc05202000880322005002680c005a020008801f880f105782a6f008003c81d80b005501c6b10b002000fe06102f01680a002000cf101f80e405802bc15a0a404ef1007bc407e83ec1f20d806482b71a071005c02c01471015e0ad054f101fa0f907302f015a0a904ee362e882b815007903a01c40c205801c00dc05e0290126c030413a09904b7c83941780b805902b4129c408003fc1f20ee04cf6b0e203f41800bc05782b413a0990425d206a8254038018e202c015e0a98f00f807602000f807402c00ef807b83bc1cc0dfd5c0ce04f004401f7403880c004f0270130090020fe03e01c008103881065c06e02780dc06002f0150046820b804c8258110080030816c0a003b0100076e807100c2041010ed0364192099e203341920a004e8266000ff07e83941b80bb,0x153914ef14a5145b141213c81398134c12d9128311f611ad1163114b1101109d10390fd50f7e0f270ec30e840e200dd60d8c0d400d010caa0c6b0be00b7c0b090ab20a660a1a09a7091a08b60886082f07af074b073506de069f066f060b0557051b04c5047b03fb03bc038c032802ec02ad024701fe019a010200c30094004a0000)) else (if page < 29 then (0x3880e104f8276e803fc1be0d400f7101f20e10600047880e104e82679019e0c105f02bc152084e406782f81760b00578213f41da0e6056f101f20ea07202f8152096e406782f815e0aa05302139019e0be05782a814c09fe106e835819bc405782b4123d80e606e033c19a0c90467c83681b2099ee06a033c19a0c904f823809dabc0e406a033019004400a0030012e816c0b3ff070837c1a9fe0ef07202bfc41de0e4057f7039017c0b005782a411c084d406782f814009f04d023b5019e0be050027c13a084e8210106081f80e4070ed073033415be20ef072033fab81cbb51d040e5da8e7e0f003901c3fc1e20ef0727f837c1a80cf8003e41ec0ea06c02a7fc1de0e4067fe83841ba0d6ef072033c15fbe0d4067827f681ac0d4ea07303938813a03681ac07c01abf45d10e202bc058028aa812c03600ec06002d00880165003701800a404c011002f100e2031008ff83e41e80e806c02df881700b004e810007103581840b605001f00c0041c40a082000e206503080e0060014008f101fe0eb05e02bc135f20ea07482a78814107c83d81e80300148080032011e203d817c0b805802a4148087e203fc1c80bc05802bc15409e04e8240109c4019f6839ff6b0e203fc1fa0ad01880b0041c407f83f41ec0e1e203fc1fa0b005782b7c01c00c005402400e0060018f101fa0cf05802bc15bc407702c015e0ad04f024011a084e202e01600af056827c109c405c02c015e0ad04f823b880f807802c015a0a904c8217880e705f02e01600a9052025b880ff07e83d419e0ad,0x11ce119e115f112210f2109c104610170fc00f6a0f140ee50eb50e5f0e300dcd0d5a0d380d090cda0cab0c480bf20b9c0b500b210af20ada0ab50a760a470a1809ce099f09700941091208f008ce0884083807d2077b074b0702065d05df0595056604e8048403f903e303cb0365032802de027b023101c00169011200ae004a0000) else (0x702357840418207e03e81b40cc02dc6c5d106082c415002e012dd00e20384120021008ca00d003701800a4022007ed455503501980c8022005001800955023c03e01d808003e016008802c009abc1f007103501a40cc029e2030415e09f04ef5638185f010007d03881980c203b00ec780c203e00f806802c00ee2035c1820a60500264129d04d5e1c406082b40e12006a03301900440100050018009c40bc82000f207403701a00ce05e02d01600a804e02400f80520260035c010007103581a006002b9600ec06002d01480440177804001e40ec06102a80e35887102f817803e81e40c2054d80608280132094046822ae803601820a004f025006e0179601ac082030016809003a011c102080878a0c805e02e014009d04c824410b8a09d048823410daa0c505e02e014009d04c82473c18a0b0050024411fa20b805b828013a0990488234109c80d406883141820b005002741320910477f03d01b80b0057027811807c03700b76a32e871419c06f017eb032e87142000e106a033c182099ba009e0480104043c40a00200082030a0030008203e018009404155009e01f0078013589748aaa09000878839017c0b705802bc11c0848003fc1c80d4067830416fc4080038018209e04e02625807102680f006002d01200475883f80e206f0324700c205b01d80b403a011ed66870e204781e00c104001e40e006100f8074023c406082b412374813c09c048018404374813c0900308104043fe0e405f02c015e0aa0477101fe0fd07cf101fe0fd078c001fa0f906f83501780b88003fc1e20e80680334161c4060027c132091ea06482e016e0a90530290111b40d4067827c13a0990470218109a80cf05f028013e0990427101e20af056c001e20ee06a034018a0b00548213880f90788300023dc0e405f02dc1600af0470213b587102020c103c0083880e105c0274133c404f8274133c4070827c133800be05b828013e099,0x160b1598153f14f3149c142913a9135013131293123c11e51199112910430fec0f950f3e0ed80e820e1c0db80d960d250ce90c860c3d0bcd0b430ac70a7b0a0809c9098c093508f608b7085407fd07a60742070306ac060505d50589053d04e704b70487043003d9039c033902c90273024301d20195013200e600a9007900490000))) else (if page < 32 then (if page < 31 then (0xba01c407f83e41ec0ee06a02c415e01ee2840419c0b1e801c409704a01c006001800bc052011e820fe07001f80c1ac438817807001e40ec055d621c408f0384180079020808003e019e202bc152091dda1c407c0380102041ba011c04f027009a03b01000532e87141980c8032f0236183800be04f00fdb013c07c03b01c00dc04c02000f807402d1c01e008003a0130067141e00e006603200e0060e506282e01600a90446a034019e0c1054827c1231802a811407002000c805a000b804101f00e006002000e8050019c5040813a000f107703901a00c9062830415bf80f807803901c00810320107b583f01f0081020eed07f03c01c0081020eed07f03e01c0081020f6b07f03e0102041f807003501900b80500264128088d620f80700204083cfc1fc0f80780204083f80f8070033810204e020f1415e0910277141980c805d02780fe04101ff203501a20cf06282441090007e83941c00d4066031417809c8003f81dc0e4070833c18a0a004f023810804ee407083501a20cf0628212000fe07c83981920c105b02a41237441820ae02080c75881840be05400ff101fe0fd07a037819e0af056eb10bf02000fe07a03c81840a803e01bff83e81ec0f106f02fb880ff07c83941780af054827f880c004c010005c02c00c0042fa07d03581840b603e01d807f880c105001c003c01ce805d10e2030414009e04881f40f207003300780297403880e100f00737615503880c105780c005a022010006402200aed40f0038008f88179060f1025c11e03d80c005e02000f803ba01bb4aa81c409704b006002f0168047880fd060828013a0990486b12e81556fd17443880f101600a3b5871026c0c1030816404c02000c805bb51abcba0555bf61c406081c005dcf80477403880fc07003041620a8046007003110030812406002901000440198d8ba20c105880b80597c03e81e80f206101e0076e8871018207d03c81a80c803001600a404e020,0x164415c41594151414d5147c13fc13cc1380131a12db128f120511bb1164111b10c5106e0ff10fce0f5d0efa0ebb0e6f0e230de40d740d350ce90c930c630bff0ba90b380aa00a4a09d9099a095b08f70877082e07ca0766070206b8061105d20538050604e3047203f2039b0376032a02aa02780239022101a1013d00f1009a0000) else (0xe806ed31a030416207d03680dc052027e2830416e0a004f826411dc509d01fc0b603e01e00ec06e01fd6065d0e283f81e00ce037f6a39f83c00e17e8ba20c102080b005197438a0e0028813c0238d8bf20c105d829812c036e2030416174038812e08f00c005e026010007c022004c681c408f030415a06101780a404001f00e8047b587102020c103e01840aa020ba40c105082400380180087102f012804001e40e202900bf02357871023c06102a008003e00ebc02000f206803081540717804001e40e605801c5540e204b825002f014804401fd0038811e08e01c80c205e02e815004001f00e8048023d00e046af0e205f02f008003e81e40c3c08d5e0e002f815003f0007f83b81c80de05f02ec16f55008a0170050026e8155400ffc0cc06402e808203f017d8010006102f016009e020008f3f07e03c0182081020c001fe0fd07703b01d60d405f7030bf02000fe07203701900bc03e01d80df9019e0c105b82c015e084aa81c40a0808003a01a00c8046e807101f20e10606362e88710122041018e890e205f01fe0f1070834016008003e81e80f204101e6362e8871016002e0147030bc02000fa07903881a00cc06102e00ec070030008c001f40e806102d814007602000feec039f1025003001680a404001d00c8047880cf05c02c015e0ad04fdf80e205e025009004001e40e202900ce340e2030405c0288003e81e40e2065030817007802f008f1023208003e81e40c20380100074029740aa81c408e04600ae02000e8064023da823811807001800aa03c01c008003a019008802800dc0c2e008003f81e40e407103501900a0030e046af0e205f02f008003e81e40c2054ed46af0e205f810007f03901a40c806102b8152f808003e81e40c205b01dd54011f102520c103b80bc04001f008c6006e01f00c8044010005e201c4062029e205e023008003c818404a02000cf6b08083040fc07ce061c409403040fa07203881a80600290106ed0e203c41c0081020ec032417009904b025010fc407f83901780af055027c109e80d505e02e01640ad042f0235787102f811e04001f40c202000f805801df20c905c026412c085e046af03e81840ba056,0x18ec186c181517a4174b171916cd168116281605157814de1478141f13bb134812f112a71241118d110d10c1105d101e0ff90fa30f3f0ef30e8f0e020dac0d460d070cbb0c070bbb0b070a970a7f0a0e09b7093708f8087b07fd077d06c9063c05bc052204cb04b3044f03f803c803570318028b023f01e90185012f0095004c0000)) else (if page < 33 then (0xbc02000fe07903280dc053c407f83c419e0af04fe7832416e0a604c823810fc80d406783141600a004e82478a04e024f6a357955010007f03701900bc05401f00ec06002f0070013b51bb404755022206e02f010407c030017808003e0110026783301900c506082e0152099048eb10be05e01f80e004001fc0f205402080f2aa04400a004901800a404001f0088012e815541f00e003c0183901c20d4067833415e08402776a357830410007f03881900a004902080f0060029c6c0b6057027808203fe2830416e0af054823ae883b818a0c1057810407bda8d5e5d22aa82600311802480e0040019009e362fc871425c0d406082f81760b203700f806c030017803b8a09f027554096044009a04501800bc05a02000c804401d1801c0080032014007801f9019e0c105782a413e084c104e826411e084cf06282c0140091042f602f01760b00568290117fe0e406a030416e0af04f8238083e20e406082f816e0af04702135899742c00cc06402000fe06102f01500a002000cc700c2051026811407802000e80531b174426c0b605400f8070032017805bb819e0c105802bc13e091042013f9f83bc19e0af03f01c39418a0b805802a414dab838a0cc0646082bc10a03fba011804e026007002900b00471a02d813c07f01fde00f207603a01c40c2038014de010007d03c81d80e2038014e5d066032018a055022ff83dc1c80be05d82dc15e08e01be5c05d02d813c03fcbc0ba05b027808203fcbc5f90e2830417c0af04f80e806dac438a0cc06402e80fe07d03d815a3805c01e008003a013eac6af039ec028013407803001680a40400110076af0e200b4026011ed61c408003e41c2011ba01c406001e005c02d0098047880ff07c83b81bc0af054823a5007903380dc06002901276b0e204a01f80c103880c00520240107023769740388021008f102e013604001c40ce05001f00e0060013e204001fe0de06b82f813e08ec104001900c2054027013409004101f00c003a0110026b00e283940ab7e815809c02080f6fd1744aa811006082100a004902080bc0220048003fc1dc0de06a02f81760b7,0x183817e11797174116de16bb15fa15d5153b14cb143e13be1372130f1268121c11d21179112d10e310220fff0f650f0e0eb80e7c0e330ddd0d6d0d0a0c630bf20b720b020ab60a6d0a3b0a0c09a609670903089f085307e307a4075806e50672062806030587054804fc0496043203db035b030f02840220016f013d00fe00640000) else (if page < 34 then (0x3880c1050027c1337e8ba25540e2050415e07101c00b00400190055540e205041bc09f04700e004001d00c8046e807101fc0e106f030013e09c04c024011c04e02080b8041abc38813a03f81580a802300ee342e8155438812c08c0300138098048010405d7e838814007c030015e09002080800232e06001f80e4070033019009c04101f00f007603801800bc04c0200075f80e204a02300a804c02400b0041ed617807f03e010007402c00defc02a0130090004f603841b80cf066832411e0858c01e40920380100064028011e106e835c1a80d006783301920a004e6ed07e03c01c0081020c001fa0fa07a039815bac0cba1c5088014009e04101800a404001d008803a000ff07703901bc0d405b82beaa01b80bc04501f00c005e02000f803801a00a004c081fc0832008103f81077604001fa0f906d035016e099e283c01a20cf04881c00c16a0aa80f805702400f004f0078012aa044009e04d01800b404001100271010207f020dd02aa071023c11c08c04401c209d01f00e0060020008f6a31b15503880f8078827813809804801e008203e01076a31b1550388141078838413e09c01c00c0040019008f6a31b1744aa81c409704b025011807880e006002000c8047a018d8ba25540e204b82580f101800a00237483880e1048010404355038812808c00e0060029010006401555038814101800b404001f00e8046aa044009a04901800800220080034001f20f407382dc1530007883b01a00c905802bf1a0710120041018dd22d383e013c07800f5fa2aa83e015807801663605702a01200410188047b5155423805c02b010407803b0100074019c402e010406002d0100074023748aaa0f804e01e0039740aaa0fc07801f00e1abcba05550700182e815541f80f803e01e3b51740aaa0e0030554060016008203e01d80c004001d00c8047e41dc0e406783141740b005782b415209e0488213e41dc0b005782b415208e043f563819abc2fc0e004001fc0fa06402a013c08203bc005f02dc13e099048df90a003001740b60400104061ba0d6062826e820fe07c03c01c00cc06002d815e0a8050027c13a07102080f8070030e046af2aa030010006102a013c09a04502080f80600118003841a80cf0648280133a20b005682741320910476802c013a09904882381098d038809101700b3b587101e80e103f01f3880e103c81d40d406602d015809803e0100074035c40bf04e810007f03b01ac07c01a,0x1bea1bad1b131a8619c5195f18c51845175f16ec1686164715e41580150314b7146d13c6136212bb1299126a120411ad113a10c710970fe30f2f0e7b0dba0d2d0ce10c610bee0b7b0b310ada0a9b0a4f0a0309aa091d08b9086d082107e20796075706ca062605c3051c04d3046d043e035802a4024d01f701a10162011600710000) else (0xe7e63509b03e017e0b604f81e00ae04101b809802d4102300dc052016008803800ff009d03c0104042011e8071706002d810007f02f013c08203e01d80dc061f00e003c0104042011e203e0120078030010404201e00c4a00ca03801b80c005e0290047101e20c1057f1023802000f807402800c9002200c004802000a0048018009ac42f008003c81c40d006102d00dc0537403880c100f00631a07102800900208082e8155038811e08e04401c209c04c80f8060020008e340e200b004e007ba055408c0270130038010005802200ae046af0e2050410007d030814007002000efc83d81e80d806482a7811abc1e00c004001fc0c8061028013c08203e01800835785801fc08003081700a004f02280831b02d815004101cdd20e202400c2041010e362fc84b81a80c105f02ec16e06e01f00d806002f0074001fe0f9074035c193c407f83e41c80de06b033c1920b8e046af2aa071023c118030808003e019008c001f40f206102d80f807602000f803b811b64d0e0bb04e825011805a0267100c202100ff8833c1600a90500274123c406d83601700a004e8266000fa07403881b00d005c02800f0061c406082b815009e04801e40e00610108060021ac438817c0bc01f40f207003301875787102f80c105681f40f2070030f020e203040fa079038818403e011,0xf4c0ea50e410df80d510d080c970c330c030bac0b3d0abd0a7e0a32098b094c08cc083f07f6074206c2068306370583053904c8043b03be034b031b02c5026e01f1015900e600730000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2212 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10771 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000100000000000000804000008000000001000000008000020080004000400000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10772 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10772 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10772 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10772 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10772 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10772 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10772 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10772 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10772 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10772 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10772 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10772 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10772 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10772 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10772 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10772 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10772 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10772 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10772 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10772 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10772 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10772 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10772 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10772 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10772 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10772 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10772 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10772 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10772 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10772 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10772 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10772 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10772 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10772 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 36, refAt (2176+i.val)<10772 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2212) : refAt i<10772 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · by_cases he15_16 : i<1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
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
    · by_cases he26_30 : i<1920
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10772, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2212) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10772, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2212
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c1016dc3dc405b7064b016dc278c05b7011d016dc03bc05b700e7016dc1c6405b70673016dc093c05b705b5016dc250c05b70e49016dc106c05b70125016dc246405b70a71016dc19ec05b70dbd016dc0a2c05b705bf016dc107c05b70269016dc2f8c05b70115016dc008c05b70937016dc25ec05b709d1016dc1b9c05b708e9016dc0e5c05b70087016dc0e0405b7094f016dc1c1405b71123016dc0b3405b7065f016dc0f0c05b70c5d016dc0d7405b70869071a40456024a0115848f804561a0a011583e8804560dd2011583108045606fa0115826e80456050a011583a7804560dde011581d580456078e01148134c246404d306330134c18e404d303790134c24dc04d30b990134c1f4404d306570134c253c04d30973032f40986082202618325809860ca60261848b809860e060261831c809860c6a02618318809860c5a026183148098621520261857e809861f7602618130809a6083602698092809a614e20269833d809a61c1202698703809a60b36026981c1809a6185a026981c081f4204c30d970130c1c6404c3064b0130c192404c306450130c3ec404c302470130c19ec04c30bad0130c30a404c30ee10130c33cc04c303970130c374404c306f70130c0b3404c3076f0130c0d5404c30d930130c0b3c1add025181d080946015a0251805983eea049b0afd0126c189c049b062b0126c18bc049b06330126c18dc049b06c10126c194c049b09170126c19cc049b07030126c18e4049b06350126c18c4049b062d0126c18a4049b10a90126c01cc049b064d0126c193c049b0ac30126c2d2c049b0aa70126c3fcc049b00ff0126c0404049b03a10126c02b4049b0d250208404060c660101831b804060c9a010183818040615760101847f80406158a0101849b8040607b20101830780406211e010185d980406030a010184b28040602020802807fc0f5c01ff0bd907a8402060c4e00818315802060c5e00818319802060c6e0081848b802060e060081831c802060c6a00818318802061d020081844f802060c12008187fe8020607b2008181ed8020615860081856580206158a008185538020620ae008181c18020617c6008181ee802060cfa0081879b802061d8a0081803f8020601420081859b8020622360674803fc227c00ff0627003fc18ac00ff062f003fc2b2400ff0ac5003fc2b0c00ff03d9003fc18e400ff0635003fc18c400ff062d003fc400c00ff0b75003fc24cc00ff0965003fc006c1fe90079857e801e60c4e00798315801e60c5e00798319801e60c6e00798360801e60ca600798210801e61c920079848b801e60e060079831c801e60c6a00798318801e60c5a00798314801e6081e0079857b801e62152007981c2801e616560079816d801e605d20079816f801e605ca00798326801e6159600798562801e6157600798211801e6082a0079833e801e621a20079886b801e6125600798480801e6015a10748039c0e1400e706530039c245c00e707030039c18e400e706350039c18c400e7062d0039c18a400e703930039c020400e70073003cc010c00f3007f003cc3b5400f30079007fc44f401ff03db007fc193401ff064f007fc44fc01ff1143007fc309c01ff0c1b007fc305c01ff10a9007fc108401ff0627007fc0cc401ff0e49007fc18ac01ff062f007fc18cc01ff0ac3007fc2d2c01ff0acb007fc2b1401ff0abb007fc2a9c01ff0637007fc2f6c01ff0f3b007fc24dc01ff0e93007fc1b0401ff03a9007fc0c7401ff00ff0126c1d44049b02610126c1054049b024d0128c0ba404a302e50128c108c04a3067d0128c435c04a3092b0128c240420e9024d8327809360ca6024d848b809360e06024d8317809361586024d8553809361d26024d85ed809360662024d8326809361596024d8562809361576024d8319809360c6e024d81ed809361696024d879d8093601fe024d83a88093604c2024d820a809360a3e024d81c6809360752024d868a809360c7e024d870b809360c72024d831a809360c76024d8209809360a22024d8126809461abe025184c2809460eba025184758094607ae0251832a809460e82025180f48094601ee08a08126c104c049b05110126c147c049b03a90126c18bc049b06330126c18dc049b06530126c245c049b07030126c2a9c049b0abb0126c1984049b0b4b0126c3454049b063f0126c2b14049b0acb0126c1084049b0e490126c18e4049b06350126c18c4049b062d0126c18a4049b10a90126c193c049b064d0126c14d4049b06630126c215c049b03d70126c1d04049b00f30126c03d4049b0b370126c2b44049b04110126c4504049b02eb062e403fe1d2600ff81d4803fe0d8200ff8329803fe084200ff8724803fe066200ff848b803fe0e0600ff831c803fe0c6a00ff8318803fe0c5a00ff8314803fe215200ff831d803fe071200ff8127803fe049a00ff8128803fe04d200ff8209803fe0c4200ff871b803fe0ce200ff8735803fe10ee00ff807f80cee10ae033b83af80cee07a2033b81b480cee0766033b821180cee12560ec6818ec0e4c063b0385018ec194c063b0917018ec1c0c063b0639018ec18d4063b0631018ec18b4063b0629018ec450c063b0c17018ec3b54063b0081018ec01cc063b007f018ec44f4063b064f018ec309c063b0627018ec18ac063b062f018ec2b0c063b0c1b018ec2a9c063b0e93018ec0ea4063b0b4b018ec3454063b063f018ec385c063b064d018ec01e4063b10a9018ec2b14063b0937018ec0f6c063b113f018ec3cec063b0bdb018ec18cc063b0637018ec2aec063b0421018ec3924063b04b1018ec0cc4063b0043018ec18ec063b0acd018ec23f4063b031d019dc34440677108d019dc439406770655019dc0f5c06771093019dc19c406770527019dc2e2406770751019dc104c06770389019dc093406770511019dc188406770741019dc03fc067700f5019dc451406770679019dc16ec06770239019dc3064067705a9019dc451c06770397019dc022c06770793019dc0cec0ccd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x73018ec18b4063b0629018ec42a4063b0421018ec0204063b026d018ec09bc063b024d018ec0944063b0645018ec1444063b0649018ec189c063b062b018ec18bc063b0633018ec18dc063b06c1018ec3dc4063b064b018ec278c063b020d018ec070c063b0185018ec03dc063b00ef018ec039c063b0673018ec093c063b028b018ec16fc063b0e91018ec107c063b0133018ec0cec063b02df018ec0c7406ab0d0501aac2e6406ab037d01aac000406ab065701aac29640c41033b83e180cee1e0e033b81be80cee0006033b800080cee0cae033b852c81882063b0e91018ec107c063b0133018ec192c063b05bf018ec0a2c063b0247018ec1914063b0afd018ec189c063b062b018ec18bc063b0633018ec18dc063b06c1018ec12bc063b0653018ec1084063b0e49018ec245c063b0703018ec18e4063b0635018ec18c4063b062d018ec18a4063b10a9018ec135c063b02df018ec1ba4063b0659018ec3be4063b025d018ec323c063b0baf018ec2d14063b0821018ec0f44063b0e27018ec38e4063b0423018ec1ce4115502df81c080b7e13a202df800a80b7e072e02df832f80b7e10d20e6e816dc104405b70653016dc245c05b70703016dc18e405b70635016dc18c405b70afd016dc01e405b70073016dc18b405b70629016dc42a405b70421016dc020405b7026d016dc09bc05b7024d016dc094405b70645016dc144405b70649016dc189c05b7062b016dc18bc05b70633016dc18dc05b7) (ReplayFast.packedGroup 1 0x63b0653018ec245c063b0703018ec18e4063b0635018ec18c4063b0afd018ec01e4063b))))
def a0 : List (Nat × Nat) := [(57,0xf803c0104042011), (60,0x1f00bf05b827c13807802080f8038011), (63,0x1ac0ba2554088030409e04101800bc040011), (64,0x76a2e8955017c0b7050027c13207202080f8040011), (127,0xdda0f807203801a80cf05f02dc102041), (128,0x70232e955038a0c004001840a004101f00c0040011), (138,0x155029c110067030017c0b705782a812c08e042018409e04101f00ec070030010004401c006), (294,0xe283e01c00c005f02dc13807802080f8038011), (296,0xc6c5d10e20104062011), (304,0xe204b025011007c02f81700b7058027c13809603c01840700300170080038011), (308,0xd6065d2aa044015a099042814009e04101800a4040011), (365,0xf806702dc13e09c04c81e008203e01700a4038011), (367,0x3581a1c2500cf05f02f015e0ad0550210070030014804401a005), (398,0x3e019e0b705782b413e09c04c82100f004101f00a4038011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af8329806be122e01af8381806be0c7201af831a806be0c6201af8316806be0c5201af8040806be141e01af857e806be0c4e01af8315806be0c5e01af8319806be0c6e01af8854806be00e601af8056806be035e022785658089e158a0227882b8089e126e022785648089e166a022784038089e1386022780508089e000e022784a982592035f00ad00d7c0e5c035f065300d7c245c035f070300d7c18e4035f063500d7c18c4035f062d00d7c18a4035f008100d7c283c035f051b00d7c01e4035f0afd00d7c189c035f062b00d7c18bc035f063300d7c18dc035f042100d7c3924035f10a900d7c01cc035f038500d7c1914035f064900d7c192c035f0dad00d7c227c035f0b9b00d7c0b14035f02c700d7c03a4035f00ef00d7c03c4035f00f300d7c4314035f022d00d7c2794035f041f00d7c19e4035f09a900d7c0a04035f028300d7c099c035f080700d7c0e0c035f002d00d7c009c035f066f00d7c1b84035f0af300d7c34dc0ea50081803c8020615fa00818313802060c5600818317802060c660081831b802060d82008183298020608420081872480206122e00818381802060c720081831a802060c6200818316802060c52008188548020600e600818040806be04da01af8137806be0ce601af8126806be0c8a01af8324806be0c9601af86d6806be1ee201af8288806be13c601af8073806be01de01af8078806be01e601af807a806be038601af8128806be035e0227878c8089e0cf6022782df8089e045a0227833c8089e2186022782ca8089e083e022780998089e044e02a381cb80a8e058e02a3814180a8e135202a3813380a8e15d602a3850180a8e0fbe02a3840380a8e0bfe02a3849880a8e078a02a385d480a8e125202a381cd80a8e0c0202a383a380a8e070208408133c18dc04cf06c10133c250c04cf063d0133c194c04cf09170133c1c0c04cf03c70133c06dc04cf01b50133c06c404cf066f0133c317404cf06690133c0cdc04cf036503c14089e0e32022781278089e0b6a0227811380b32045b06450116c1444045b0dad0116c1924045b06c10116c3924045b00830116c3354045b0fdd0116c33fc045b08070116c3be4045b09b50116c2cd4045b07210116c15bc21e1022783298089e122e022783818089e0c720227831a8089e0c62022783168089e15fa022783138089e0c56022783178089e0c660227831b8089e0d82022781288089e0842022787248089e0c52022788548089e1e320227833d8089e0c96022782da8089e00e60227833c8089e2186022782ca8089e083e022780998089e03360227820c8089e044e022d83c9808b60782022d8132808b60fbe022d81de81c82044f01330113c24d4044f03810113c0df4044f022d0113c089c04cf09ed0133c2f3404cf0af30133c0e0c04cf002d0133c009c04cf02910133c1e2c04cf066f0133c42ec04cf0301032f409960bce074a80cdc1654033705b500cdc18dc033706c100cdc250c0337065300cdc245c0337070300cdc08e403370e9700cdc1e4c033703c100cdc1f7c033705f900cdc20cc033701b500cdc1c840337019b0132c19bc04cb0c5d0132c287c0cbd01af8329806be122e01af8381806be0c7201af831a806be0c6201af857e806be00f201af8039806be0c5a01af8314806be215201af8210806be010201af8136806be04de01af8126806be04a201af8322806be0a2201af8324806be0c4e01af8315806be0c5e01af8319806be0c6e01af8360806be1ee201af8325806be13c601af8106806be01e601af8078806be01ce01af8339806be049e01af82da806be128601af8724806be082201af80d7809960cf202658861809961c620265862b8099604fa0265820f80996079a026580998099605460265820d8099614e60265843d809960cae0265862e809960472026581ae8099605b60265818e8099620560265871a8099604ce0265813280cee1faa033b871180cee0b8607a0818ec177c063b0599074b40b6e04fa02db872d80b6e06a202db82cc83a5a054704110151c194c054709170151c1c0c054706390151c18d4054706310151c18b405470afd0151c19e405470c570151c0f340547041f0151c38c4054706450151c1444054706270151c18ac0547062f0151c18cc054706370151c1b0405470f710151c36b40547064b0151c1924054706730151c250c05470e170151c091c054702610151c108c0547079d0151c2654054706550151c0a8c05b70b23016dc39b405b703c7016dc17c405b70a03016dc17f405b703c5016dc0f440f7502a386d680a8e0c9602a3832480a8e0ca602a381cd80a8e059e02a3836a80a8e168a02a3854780a8e077202a38577838e204c302470130c0cdc04c303570130c35cc04c302cf0377406be00e601af803c806be0b6a01af8127806be15fa01af8313806be0c5601af8317806be0c6601af831b806be0d8201af8329806be122e01af8381806be0c7201af831a806be0c6201af8316806be0c5201af8854806be084201af8040806be04de01af8339806be04da01af8126806be0c8a01af8288806be0c9201af87b8806be0c9601af84f1806be01ce01af8077806be01e201af8128806be04c201af8208806be038601af86d6806be0e3201af84a1806be1c9201af8258806be05b601af8123806be055201af8145806be0b7e01af8748806be063a01af820f806be137a01af8099806be067601af81cb806be058e01af8143806be054601af844a806be06aa01af8332806be0cce01af80c3806be122601af83ef806be0cae01af80d780d9e12b60367862e80d9e1b0a0367819b80d9e1c02036781b382c5206ab064b01aac385c06ab05f101aac17d406ab065501aac1e8406ab0e3901aac265406ab1001062e40cee048e033b836080cee1286033b870b80cee0ca6033b837780cee1cda033b81e380cee0be2033b854d81952055303990154c0e140553067b0154c1e1c05530c290154c3b84055302a9019dc0e5c06770085019dc1bbc067706e9019dc0e6c1115) (ReplayFast.packedGroup 3 0x91803980246072e009180d78024608220091814280246050e0091813e802460cf20091805980246000a009180488089e0c96022786d68089e113e022785cd8089e14f2022780738089e01d2022780778089e01e2022780798089e09fe022782808089e175a022788628089e19c2022783bb8089e0516022782df8089e083e022785bb8089e030e022780968089e0cce0227832f8089e0cca022785ea821a2012300b30048c18cc012306370048c1b04012309430048c01cc012306530048c245c012307030048c2b0c01230b4b0048c3454012310570048c2f8c01230bcd0048c199c01230b750048c0dfc012300e70048c0244044f0a830113c1ddc044f0ebd0113c061c044f10470629406be072e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbf00d7c2ddc035f0baf00d7c049c035f01bf00d7c06ec035f09e700d7c19bc035f0261062e402460ca60091848b802460e060091831c802460c6a00918318802460c5a0091831480246010200918507802460a360091803c8024615fa00918313802460c5600918317802460c660091831b802460d8200918210802461c9200918258802462152) (ReplayFast.packedGroup 1 0x35f063700d7c1b04035f094300d7c194c035f091700d7c1c0c035f0ce100d7c2d1c035f077700d7c0e24035f))))
def a1 : List (Nat × Nat) := [(64,0x1f00b704f827013207802080f8038011), (72,0x1f00b7053827c13807802080f8038011), (205,0x1d00d0e17007c03241760b705682a414c09904001e00e2061028010406002f), (215,0xe806872aa05f825011808803e017c0bb05b82bc14c09f03c01c407c03b01b80c00520260100064022008), (278,0x1da8d5e5540e204b82500c0039010407c03001780a4040011), (304,0xff06782f81760af053027c12c03b), (306,0x1f00f707803a41c80c8), (340,0xbf45d12aa04b02500c005f02c415e0ac04700f007603801b80c0052011), (365,0x7f83bc1920b805b82bc152088), (398,0x3941920b805b82a414c088)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b88028022e01c6008b80738340a002700070009c2bf4002706270009c18ac0027062f0009c194c002709170009c1c0c002710570009c2b2400270b4b0009c2b0c002703db0009c0f64002700910009c18e4002706350009c18c40027062d0009c18a4002700810009c283c0027051b0009c01e4002710a90009c01cc0027051f0009c004c011703dd0045c39b401170d250045c0e840117029b0045c038c0117067b0045c039c1a050013857e8004e0c4e001383158004e0c5e001383298004e122e001383818004e000e001385618004e17c60013882b8004e154e0013855d8004e1596001385a58004e00f2001383198004e0c6e001383608004e1286001382108004e1c920013831c8004e0c6a001383188004e0c5a001383148004e2152001380398004e0c9e001388308004e208e001388248004e0cf2001382118004e1ff2001387a48004e0166001385ba8004e13260013810382a82000f00910003c194c000f09170003c1c0c000f06390003c18d4000f06310003c18b4000f06290003c0204000f0a0f0003c146c000f00790003c2bf4000f06270003c18ac000f062f0003c18cc000f06370003c1b04000f04210003c3924000f03e70003c42a4000f06ff0003c01cc000f06450003c1924000f064b0003c36b4000f02510003c2e6c000f00e70003c03a4000f00ef0003c03c4000f00f30003c03dc000f011d0003c0834000f10c50003c107c000f00070009c004c011700bd0045c02ec011709b90045c1f34011707a50045c142c011704ef0045c022c020b067b0082c38c4020b10fd0082c0a2c020b09f70082c23a4020b0a5b0082c2ebc020b08b70082c37cc020b09410082c151c020b05490082c06bc020b01bb0082c106c020b09370082c2584020b01050089406ee048e01bb81ab81bba035f041f00d7c2bf4035f062700d7c18ac035f062f00d7c18cc035f063700d7c1b04035f094300d7c108c035f0f4906a54022e0c6e008b848b8022e0e06008b831c8022e0c6a008b83188022e0c5a008b83148022e139e008b84e58022e0dd2008b82688022e011601af8578806be172e01af8498806be024e01af83fb806be077a01af8337806be07360e6c8003c192c000f06490003c2bf4000f06270003c18ac000f062f0003c194c000f09170003c1c0c000f06390003c18d4000f06310003c18b4000f06290003c42a4000f037d0003c0014000f096b0003c001c035f067900d7c38c4035f09cf00d7c195c035f05b300d7c0e54035f031d00d7c3a5c035f029700d7c39b4035f041b00d7c049c1241001383298004e122e001383818004e0c720013831a8004e0c620013857e8004e04a2001383168004e0c52001380408004e141e0013828d8004e00e6001388548004e1b5a001385cd8004e01e2001380798004e01de001380748004e218a0013820f8004e041a001380738004e1c32001383258004e0c92001383228004e01220013803c8004e0c4e001383158004e0c5e001383198004e0c6e001383608004e12860013870b8004e081e0013857b8004e0cda001382108004e1c92001380d78004e0cf2001387188004e0b66001380de8004e002601bb8098806ee025a01bb8099806ee024e01bb832b806ee0cbe01bb820e806ee0cde01bb8198806ee048e01bb80df806ee071201bb80dd8089e0ee6022780d08089e059e0227832a8089e14320e6c80dfc03d4037f00e900dfc146c037f07cd00dfc030c037f0a6700dfc0f34037f065500dfc31d4037f0a1900dfc38d4037f029707364004e0ca60013848b8004e0e060013831c8004e0c6a001383188004e15fa001381288004e0c5a001383148004e0102001385078004e0a36001380398004e2152001386d68004e1736001380788004e01e6001380778004e01d2001388628004e083e001380e18004e02060013807a8004e01ce0013870c8004e0e32001383228004e01220013803c8004e0c4e001383158004e0c5e001383198004e0c6e001383608004e12860013870b8004e0c76001383ea8004e0f860013851d8004e002601bf800d806fe001a01bf832a806fe16ee01bf832f806fe0dd201bf8536806fe0f9a01bf8061806fe09a601bf81d9806fe0e4e01bf81c3806fe09de01bf81e6806fe059a01bf812a806fe0ce201bf82f9806fe065201bf85b6806fe0f6201bf820c806fe0e02081280dec194c037b091700dec1c0c037b063900dec18d4037b063100dec18b4037b0afd00dec01cc037b062900dec42a4037b042100dec3924037b062700dec18ac037b062f00dec18cc037b007900dec0204037b0a0f00dec0244037b064500dec1924037b064b00dec0944037b0dad00dec2e6c037b00e700dec03a4037b00ef00dec0834037b051b00dec03c4037b00f300dec4314037b041f00dec06bc037b0e3100dec03d4037b063700dec06f4037f07d500dfc1f0c037f001300dfc0034037f0b7700dfc24dc037f06e900dfc2ea4037f066f00dfc28b4037f0b9700dfc272c037f07f700dfc24c4037f039b00dfc0ef41cd901bd8329806f6122e01bd8381806f60c7201bd831a806f60c6201bd8316806f615fa01bd8039806f60c5201bd8854806f6084201bd8724806f60c4e01bd8315806f60c5e01bd8319806f600f201bd8040806f6141e01bd8048806f60c8a01bd8324806f60c9601bd8128806f61b5a01bd85cd806f601ce01bd8074806f601de01bd8106806f60a3601bd8078806f601e601bd8862806f6083e01bd80d7806f60cf201bd82d9806f61c6201bd807a806f61c3201bd838c806f60c6e01bd8360806f6128601bd870b806f60c7a01bd8207806f615ee01bd8336806f6026201bd8096806f6026601bd8093806f6037a01bf832b806fe0cbe01bf820e806fe0cde01bf80dd806fe0f9a01bf8061806fe175201bf8285806fe14ce01bf81e6806fe139601bf83f7806fe0caa01bf8166806fe18ea01bf8334806fe070201bf8193806fe136601bf81a0806fe0be601bf812a8258a03770e2f00ddc012403770bf100ddc003419a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3db0045c1c9401170b4b0045c2b2c01170ac50045c2a9c011710570045c24a401170ac90045c2cd40117008b0082c193c020b007f0082c02842235008b80568022e00e6008b81ee8022e0026008b83078022e1766008b80738022e01e6008b84b58022e1266008b826d835da002703d70009c436400270bd9062e4001e0122000783298001e122e000783818001e0c720007831a8001e0c62000783168001e0c52000780408001e141e0007828d8001e00f20007857e8001e0c4e000783158001e0c5e000788548001e00e6000780038004e07b2001383928004e1586001385a58004e20ae001385648004e0026008b833a8022e204a008b83278022e1cda008b86928022e0516008b81d08022e0cf6) (ReplayFast.packedGroup 2 0x1058056804160c4e01058315804160c5e01058319804160c6e0105848b804160e060105844f8041600fe0105856580416158a0105805082cda011700ad0045c189c0117062b0045c18bc011706330045c18dc011706c10045c250c011700730045c194c011709170045c1c0c011706390045c18d4011706310045c1924011706750045c0f640117))))
def a2 : List (Nat × Nat) := [(3,0x1f00b7057827c13807802080f8038011), (9,0xe7e0f8072035019e0be05b82040f0041), (69,0x5d12aa03e017c0b704f81e008203e01d00bc032011), (130,0x3b51744aa80c1039013c08203e01d80bc040011), (221,0x3fc19e0be05782a814c09f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2950051c312c0147076f0051c39bc014707870051c08e4063900a181cb8028604fa00a18615819e201230afd0048c189c0123062b0048c18bc012306330048c194c012309170048c1c0c0123066f0048c104401230b4f0048c192c012306390048c18d4012306310048c18b4012306290048c103c01230af70048c19b4012310a90048c19ec01230dbd0048c38c40123028b0048c16fc0123041f0048c35e40123012d0048c04c4012301330048c283c0123065f0048c195c0123041d0048c25cc01230bcf0048c020401230bd50048c21a401230e6f0048c419c012302870048c0c9401230e4f073340206050a107a800ec194c003b0917000ec1c0c003b0639000ec18d4003b0631000ec18b4003b0629000ec001c003b0a11000ec2bf4003b0627000ec18ac003b062f000ec18cc003b0637000ec1b04003b0943000ec18f4003b0421000ec3924003b10a9000ec01cc003b00ad000ec00a4003b001d0040c1914010306490040c192c01030dad0040c227c01030b9b0040c2d94010300e70040c03b4010300ef0040c03c4010300f30040c33bc0103067b0040c08b40103091f0040c19e4010310c30040c107c010301270040c04b4010301310040c19bc0103065f0040c195c010301ad0040c27fc010300cd04ef400760ca6001d848b800760e06001d831c800760c6a001d8318800760c5a001d831480076000e001d8508800760052001d80568007615fa001d8313800760c56001d8317800760c66001d831b800760d82001d84a1800760842001d8724800762152001d80398007607b2001d81ed800760e4a001d85a5800761596001d8553800760102001d833a800760b3e001d8048800760cde001d83268007620ee001d803c8007605aa001d832b8007612ca001d882c800760142001d8053800760036001d830f800760fa2001d862980076075e001d8095800761c9a001d820e8007606ee001d87ac800761d86001d833d8007620aa0a0e800dc00740037001b0051c24f41fe900918381802461576009185628024616960091868a8024607b20091801480246015a00918319802460c6e0091856b8024615920091835f8024620e2009183ea802460fa2008b886d8022e09b2008b826d8022e0fca008b805181f5a010306530040c245c010307030040c189c0103062b0040c18bc01030abb0040c2b1401030acb0040c2d2c01030d150040c0f64010300290040c02b4010306330040c18dc01030e490040c01cc010300810045c193401170ad70045c2b24011706bf0045c2cdc011710710045c1f54011707d10045c028c011710db0045c13640fc90081828f802060c4e00818315802060c5e0081832980206122e0081838180206154e00818562802061596008185a580206015a00818319802060c6e00818360802061c9200818039802060c720081831a802060c620081831680206020a008183378020620ee008187ad8020612ca0081803c8020616be008180798020601ca00818283802060a32008187fa8020600360a7c803cc250c00f30721003cc26d400f30c53003cc317400f30371075a4001e15fa000783138001e0842000783298001e122e000783818001e0c720007831a8001e0c62000783168001e0c52000788548001e00e60007803c8001e0102000785078001e000e008b833e8022e0116009180488044e113e011380828415a01230afd0048c194c012309170048c1c0c012306390048c18d4012306310048c18b4012306290048c42a4012300790048c020401230a0f0048c189c012300070048c19f40123008b0048c147c012300ad0048c146c0123062b0048c18bc012306330048c18dc012304210048c01cc012300e30048c03cc012300910089c2b2c02270ac50089c2cdc20ad009180398024615fa0091832980246122e00918381802460c720091831a802460c6200918316802460c52009188548024600f20091804080246141e0091831380246000e0091833e8024601160091828f802460a36009180568024601c6009181068024601e6009180788024601de0091807480246022600918048806be0c5601af8317806be0c6601af831b806be0d8201af84a1806be0c7a01af8210806be1c9201af8322806be0c9601af870c806be218a01af8116806be1e3201af820f806be0cf201af833d806be0b6601af82ca806be035e01b58098806d6025a01b5832b806d60cbe01b580d6806d6036201b5874b806d6143e01b58211806d61e9201b5868f806d6135a01b584dc824a20363023100d8c2f5c03630bdb00d8c0a440363025d00d8c08ec0363030103c5406b6078e01ad80da806b6035a01b180d8806fe18ba01bf850f806fe0cd201bf81ae828f2035f05bf00d7c1654035f05b300d7c039c035f051f00d7c02b4035f051b00d7c18cc035f063700d7c1b04035f094300d7c01cc035f065300d7c245c035f070300d7c18e4035f01af00dfc0f1c037f01b500dfc1c84037f0c5d00dfc0ef4037f033700dfc3f54037f03d700dfc06f4037f04ed00dfc24a4037f095700dfc2a44037f07d500dfc197c037f065700dfc0df4037f0a1f074b406f6038601bd84dd806f6155e05f880d7c070c035f00f300d7c03a4035f00e700d7c147c035f00ad00d7c146c035f063700d7c1b04035f01af00dec0084037b002700dec24a4037b096b00dec13b4037b09b900dec1f0c037b00bb00dec0e04037b094f00dec1324037b05ff00dec26a4037b065f00dec1a0c037b039b00dec21a4037b05fb00dec1d1c037b066500dec0d0c0cb501af8079806be01ce01af8056806be0faa01af83e8806be13be01af826d825aa0227051f0089c02b40227051b0089c1084022706530089c245c022707030089c18e4022706350089c18c40227062d0089c18a4022710a90089c2bf4022700730089c106c0227002d0089c04140227064f0089c038c022706450089c039c022700e90089c03bc022700f10089c03cc022710c50089c107c022701270089c06dc022707d50089c1f4402270d8b0089c136c12d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6450053c001c014f0a110053c0e14014f05b50053c028c014f03790053c163c014f022f0053c1cec014f0c490053c0e24014f07db0053c3bd4014f00d10053c0334014f00a70089c19e402270bad06794029e0ca600a7848b8029e0e0600a7831c8029e0c6a00a783188029e0c5a00a7857e8029e0c5200a788548029e00e600a781288029e1b5a00a785cd8029e01de00a780788029e014200a780ff8029e0c9600a783138029e0c5600a783178029e0c6600a7831b8029e0d8200a784a18029e1c2e00a786da8029e0b2e00a7818e8029e083e00a7874b8029e1c7600a780968029e14c600a7814b8029e0cbe00a7832a8029e05fe00a781a082e12014705b50051c2f3c014700810051c2f340147) (ReplayFast.packedGroup 2 0x53c194c014f09170053c1c0c014f06390053c18d4014f06310053c18b4014f0afd0053c18a4014f10a90053c0074014f04110053c01cc014f02510053c36b4014f0b9b0053c03bc014f00f10053c0284014f039d0053c03b4014f0b4f0053c227c014f064b0053c1924014f))))
def a3 : List (Nat × Nat) := [(3,0xf805b827c13807802080f8038011), (13,0x17e8ba2554088030409a041017808002200d), (14,0xf805b82700f004101f00bc038011), (60,0x3a01bb41f00e406a033c1820b703c01bc0c802f), (64,0x33c1920b7057826411c087), (69,0x2aa01b80bc04501f00c005e02000f803801a009), (72,0x38812808f04601f00b704e01e00a204e01f00c005c02c010007c038011), (80,0x17e8ba25540e204b02500b7057829c05a011), (81,0x6783241800be05d82dc15e0ac0530264120084), (83,0x3880f8067832416e09c04c81e00a204101f00b4038011), (216,0x6783341920bb05682a413e089), (222,0x28208003881940a003c01c00c8060014)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b82d98046e04fa011b80268046e0cf6011b85398046e219e09648026c0aac009b059503a6401160ca60045848b801160e060045857e801160c4e00458315801160c5e004580488011615760045831c801160c6a00458318801160c5a0045831480116000e00458508801160c660045831b8011615ae0045856480116215200458562801160e76004585658011615860045839280116003a00458208801160d82004584a1801160842004587248011600e6004583f280116122a004581c480116035a004580738011602360045808c80116078e004584b0801161256004586298011618ba0045817380116008a004d8374801360c42004d802e8013609c2004d826c80136050a004d833a801361392004d87f8801360cf6004d8802801361d7a004d804e81fd2008b03890022c2bf4008b06270022c18ac008b062f0022c1c0c008b0aa70022c2aec008b07250022c18cc008b06370022c18e4008b06350022c18c4008b062d0022c18a4008b063b0022c0134008b004500dac357c036b067100dac283c036b006100dac0d7c036b05b500dac19d4036b059f0165404660e060119855d804660c660119831b8046615ae011985628046600be0119837480466009a0119826a804661abe011982aa8046200bf0703002fc2aec00bf0633002fc18dc00bf0ad7002fc138c00bf005f00dac0464036b054f06af406b6159201ad81ec806b6169201ad8499806b609b20fd28048c0074012306530048c245c012307030048c18e4012306350048c18c40123062d0048c18a4012300070048c2844012304210048c3924012310a90048c2bf4012300730048c191401230dad0048c094401230b9b0048c1444012300e70048c03a4012300ed0048c03bc012300f10048c03cc0123009100d6c06d4035b041f00d6c049c035b011300d6c06b4141d01b586d6806d60c9601b58324806d60c8a01b586de806d6218601b58614806d61dc201b5805d806d6010a01b58306806d60dd201b580668222a035b05b500d6c194c035b091700d6c1c0c035b063900d6c18d4035b063100d6c18b4035b062900d6c001c035b0a1100d6c0244035b002b00d6c01cc035b0afd00d6c0944035b0dad00d6c2e6c035b01ff00d6c03cc035b00f100d6c03bc035b00ed00d6c039c035b001d00d6c1044035b0b4f00d6c192c035b064900d6c1914035b062700d6c18ac035b062f00d6c18cc035b063700d6c1b04035b094300d6c385c035b04af00d6c1084035b0e4900d6c42a4035b091f00d6c1f54035b07d100d6c3434035b037d00d6c0ee4035b017500d6c3dac035b0c5d00d6c029c035b065700d6c06b4036b0a7100dac2484036b00a100dac19e4036b10c300dac1ba4036b031d00dac0b6c036b041f00dac1ca4036b0fd500dac0344036b00cd00dac0db4036b0a63032a406b6070201ad82da806b60c7201ad831a806b60c6201ad8128806b61b5a01ad85cd806b601ce01ad85a7806b6113e01ad838c806b60c9601ad8313806b60c5601ad8317806b60c6601ad81c2806b60c5a01ad833d806b61c6201ad8145806b60b7e01ad8134806b6123201ad8310806b6129e01ad8129806b6050a01ad832f806b6189201ad8166806b60b5201ad81ae806b61c9e07468053c00ac014f09790053c27641c6100918039802460ca60091848b802460e060091831c802460c6a009183188024615fa00918128802461b5a009185cd8024601e2009180778024601da009180748024601ce00918322802460a220091800e802460822009185a780246113e00918325802460c9200918316802460c520091800380246142200918313802460c5600918317802460c66009182078024615ee009183368024621520091833780246012200a780898029e141e00a78053806b60cf601ad8718806b6051601ad82df806b6035e01ad825a806b6035a01b5883581062035f097b00d7c1f0c035f07d500d7c0094035f073b00d7c1b8405bd01ad81c2806b6096a01ad81bf806b6003e01ad877a806b60faa01ad81c4806b606fa01ad852c806b6189201ad82c782f32014f06390053c18d4014f06310053c18b4014f06290053c044c014f0a0f0053c2d3c014f064b0053c2bf4014f06270053c18ac014f062f0053c0e14014f039d0053c25e4014f00a10053c195c014f00a30053c0de4014f073b0053c1f44014f000d0053c0e14014f064b0053c2d3c014f039d0053c18e4014f0afd0053c189c014f062b0053c18bc014f09790053c195c014f06350053c18c4014f062d0053c18a4014f01130053c283c014f00a30053c0de4014f073b0053c1f44014f03810053c18cc014f00a700d6c1b84035b059700d6c36dc035b06c3032f4044e0c8a011386508044e1f2e0113839d81f52014f0b4f0053c192c014f06450053c2bf4014f03850053c18a4014f06790053c2eb4014f0d790053c33cc014f00a305074024615fa00918313802460c5600918317802460c660091832980246122e00918381802460cde00918039802460c720091831a802460c6200918128802461b5a009185cd8024601e6009180788024601de009180768024601d200918322802460a220091800e802460822009185a780246113e00918324802460c5a0091831480246000e00918508802460c6e0091836080246128600918210802461c920091885480246012200a781ce8029e014200a780538044e0832011380988044e18a6011386da8044e069e011388618044e175a011387708044e19e6011385e78044e05520c0a8053c01cc014f06530053c245c014f07030053c18e4014f06350053c18c4014f0afd0053c0944014f0dad0053c2e6c014f00ed0053c03a4014f06450053c1444014f06490053c18b4014f06290053c001c014f0a110053c189c014f062b0053c18bc014f06330053c18dc014f03e70053c1084014f10a90053c0eb4014f00a70089c283c022700470089c445402270ca10089c322c02270a6d0089c26e4022707cd0089c1cec02270d0f0089c3364022704ef0089c151c1281) (ReplayFast.packedGroup 3 0xb784b2802de208e00b78637802de1e0a00b7820f802de0cf200b78096802de0346101c8034c189c00d3062b0034c18bc00d306530034c245c00d307030034c2d2c00d30ac30034c18cc00d306370034c1b0400d309430034c18e400d306350034c18c400d3062d0034c0e8400d300b70034c02cc00d300af0034c314c00d306790034c3fd400d3067b0034c396400d3084d0034c09f400d3064f0034c38d400d30bcf0034c0a3c0ed90045857e801160c4e00458315801160c5e0045832980116122e004583818011601220045856280116003a00458208801160c720045831a801160c6200458316801160c52004588548011600e600458022801a600d2011b85ba8046e1692011b833c8046e06fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d8381800760c72001d831a800760c62001d8316800760c52001d857e800762152001d8313800760c56001d8317800760c66001d8003800761422001d800e801160822004580488011607b60045856180116169600458562801160e760045803480116008a00b78337802de0c9a00b7883b802de179e00b7871d802de05b200b787e2802de20be) (ReplayFast.packedGroup 0 0x7600e6001d832980076122e))))
def a4 : List (Nat × Nat) := [(14,0x7c02dc13807802080f8038011), (38,0x1700af05682a414c088), (47,0x381197438a14e037014009e01f00d805c01c00b), (52,0x5d10e283e016e0af03c0104062011), (83,0x5fa2e89550388110057814009e049018008003e011), (137,0x155038811e08c04400a0030010007c032011), (140,0x3811974aa81c50a701b80a004f00f806c02e00e), (214,0x1ac0cba5540e2844009e030010006c02e011), (215,0x1ac0d0e554094044019e0be05e02bc15a0aa02800e0060029010007c02200a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb10084c0b940213024f0084c2af402130c530084c0e34021310470084c1dcc02130e3903274027609fa009d828c802760732009d805780276002e009d81ce802760d82009d829280276070a009d848b802760e06009d831c802760c6a009d8318802760c5a009d8314802760c8a009d8324802760c96009d870c80276113e009d85cd80276169e009d8855802760dce009d844e802760f0e009d80758027601e2009d80c2802761222009d81be80276000a009d84bd8027616a2009d882e802760736009d8066802760b6a009d8625802760f8e009d816280276070e009d83b2802760f6e009d81d9802760ce6009d87b88027611fe009d809282ed2000704fd0001c1464000700af0001c005c000706530001c18cc000706370001c345c000709170001c246c0007091d0001c1b04000705250001c01cc000707030001c18e4000706350001c18c40007062d0001c18a4000703830001c0274000706450001c192400070e190001c2e6c000710ab0001c1b9c0007089d0001c039c000700ed0001c2444000700030084c00140213097b0084c1f4402130bd10084c4174021301250084c188c021306730084c3a0c021310b30084c2b5c1a11009d815380276054a009d81c18027609fa009d828c80276015e009d800b802760c66009d831b802760d82009d84a1802760a4a009d8561802761696009d868a80276154e009d85648027621be009d85e78027601ce009d804e804260c9e010987be8042601ca010983f7804261dae0109815980426078a0109832d804261e92010987e483f2a016f04fd005bc1464016f00af005bc005c016f0633005bc18dc016f06c1005bc250c016f0e17005bc194c016f0d17005bc1494016f0073005bc245c016f0703005bc02dc021306f90084c042402370383008dc046c025b0b4b0096c3454025b0aa70096c2b24025b10df0096c039c025b009d0096c0394025b07ef0096c3b5c025b03d70096c4364025b03c50096c196c025b0c5d0096c396c025b10dd0096c3f24025b0e5d0096c311c0ce5011b827e8046e015e011b800b8046e0c66011b831b8046e0d82011b84a18046e0ca6011b848b8046e123a011b82928046e00e6011b83818046e0c72011b831a8046e0c62011b83168046e0c52011b83248046e1736011b83738046e113a011b80738046e01da011b80788046e000a011b80048046e12f6011b83e88046e0fde011b832b8046e17a2011b882e8046e075e011b80938046e024a011b81e28046e0c46011b86298046e0ce6011b885b8046e1d06011b81b78046e2166011b866d83172021306f90084c13f4021305190084c02bc021300170084c18cc021306370084c1b04021305250084c01cc021306530084c245c021307030084c18e4021306350084c18c40213062d0084c18a402130109008dc191402370649008dc192c02370e19008dc2e6c023710ab008dc1b9c0237089d008dc03ac023700f1008dc061402370911008dc0df402370005008dc25ec02370b51008dc41740237039b008dc0334023705b5008dc1dbc023707c7008dc0b1402370387008dc1edc02370765008dc19cc02370f71008dc0ecc023708ff008dc049417690109837c80426015e01098319804260c6e010983608042612860109832980426122e01098381804261586010985a580426159601098564804260c9e01098745804261d6e010981e3804261cb60109869f804261e920109858c8042618ba010980d18042620ca0964805bc1464016f00af005bc1494016f0845005bc0f64016f03db005bc2b0c016f0b4b005bc0f74016f0bcf005bc38ec016f0d25005bc038c016f0289005bc03c4016f076d005bc0e6c16a10091827e802460a3200918057802460c4e00918315802460c5e00918319802460c6e00918360802460c7a00918329802461a2e0091800e802460a4a0091803980246122e00918381802460c720091831a802460c6200918316802460cde00918022802461736009185a78024601de009180788024616a20091876b8024607360091805b802460122010983b7804260de60109839e80426072e0109805080426069e010981a9804260ff20109862c80426030e0668805bc01cc016f00af005bc0074016f0525005bc194c016f0917005bc0114016f0b9b005bc03ac016f0017005bc1924016f064b005bc03c4016f0b51005bc0334016f07c7005bc0e1c016f04fd005bc1fbc016f03c5005bc03bc016f0fb3005bc3864016f0519005bc42ac016f0911005bc0edc016f00ed005bc039c016f089d005bc227c016f0645005bc18cc016f0703005bc19bc016f0637005bc2474016f0385005bc18e4016f0635005bc18c4016f062d005bc18a4016f0383005bc091c016f0bcf005bc2d64016f07d1005bc1f4c016f0cf3005bc195c016f0109005bc0df4016f0bd1005bc4174016f065f005bc3124016f0623005bc43a4016f0389005bc42cc016f0fd7047640246070a009181ce8024607320091832980246122e0091800e802460c4e00918315802460c5e0091805780246008a0091844f802460f0e00918039802460a4a009185cd8024601d60091800b802460c92009183258024601e2009185a880246019a009183e380246070e009180678024607360091827e802461dae009183f78024601de009187d98024614ea0091810680246113a009185a7802460c8a00918319802460e0600918337802460a320091831b802460d82009184a18024612460091831c802460c6a00918318802460c5a009183148024618960091815480246072e0091816280246057a0091882e80246131e009183fc8024606fa00918000802460aca00918624802460f6e0091877b8024620fa009187b880246101e0c5c8022c18cc008b07030022c19bc008b06370022c1b04008b03db0022c2b0c008b0b4b0022c2b2c008b0ac50022c2aec008b0aa70022c415c008b064d0022c41dc008b0f5b0022c2f3c008b0e3b0022c3f14008b09650022c4024008b071b0022c0bc4008b06730022c3ad41e79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3805b8000e0006009d804e8038e158600e385a58038e154e00e380848038e01ca00e380718043607ae010d886c8043605b2010d88238043618ba010d86b1804361cb6010d872e84372021306530084c245c021307030084c2b2402130aa70084c2aec02130ac50084c2b2c02130b4b0084c2b0c021303d90084c13f4021300af0084c005c021306330084c18dc021306c10084c250c021309230084c2474021305250084c01cc021306390084c18d4021306310084c18b4021306290084c03ac021300e70084c03c4021310df0084c2dd4021309210084c2464021308fb0084c32a4021307ef0084c00ac02130bd10084c4174021306890084c0024021306230084c14ac021310b30084c04340213) (ReplayFast.packedGroup 2 0x9d8325802761286009d81eb802761ee2009d87a4802761ace009d8709802761b02009d81af838f201230f490048c0b9c0025000380578000e0c4e000383158000e0c5e000383198000e0c6e000383608000e12860003800e8000e0a4a000380398000e0ca60003848b8000e0e060003828c8000e0122))))
def a5 : List (Nat × Nat) := [(1,0x17441f00b705782700f004101f00b4052011), (34,0x1c08cba1c505b82bc09c04101f00c003a011), (72,0x1cfc1f00f0072035019e0b705782040f0041), (78,0x37687101f00f007282dc102041)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16380908058e0ed6016383f58058e1a8e016382d78058e0b6a016385828058e18ce096a80b0c192c02c3028b00b0c006402c30df100b0c197c02c30df706224057e1c56015f84d88057e0c72015f831a8057e0c62015f83168057e070a015f885a8057e0c5e015f83198057e0c6e015f83608057e1286015f80218057e0c8a015f82888057e113e015f83838057e1b5a015f806f8057e21e6015f88668057e1cf6015f850b8057e135610e280adc192402b7005700adc36b402b7088700adc1ba402b7000b00adc2af402b70a4900adc13cc02b7038700adc142c02b7073b00adc227c02b70cc300adc191402b7051100adc257c02b7038500adc2d7402b7039100adc0e3c02b7064700adc3bd402b709dd00adc0e2402b700bb00adc013c02b7055100adc241c02b7069300adc18e402b7063500adc18c402b7015900adc2e6c02b70cef00adc42f402b700e700adc03bc02b707d300adc1f4402b7088300adc0df402b7017b00adc201402b70c4900adc0e6402b707f900adc2c1402b706fd00adc43ac02b70dbd00adc2c0c02b7062b00adc18bc02b7063300adc18dc02b708ad00adc249c02b70b7300adc39ec02b7018d032940566120e0159831c805660c6a01598318805660c5a015981c2805661c560159885a805660c5e01598319805660c6e015984568056616e6015980ab80566215e015986198357202af03a100abc365c02af0e9105a140556092a0155823f805561d22046a809cc08940273022b0310404b601d6012d870c804b61b5a012d8278804b60d06012d8264844da023b0057008ec23b4023b060d040c4045e0c92011782a58045e0272011782a38045e160a011784768045e1d060afe804dc0e3c0137089f004dc3734013703bb004dc070c0137011d004dc03dc013700e9004dc03ac01370707004dc191401370517004dc386401370dad004dc192401370647004dc139c013704e5004dc14cc013704bd004dc1304013704b7004dc130c01370539004dc14f40137053f004dc257c01371021004dc3d9c013706cd004dc055c0137015f004dc058401370179004dc06e4013701ed004dc1de401370103004dc2bfc01370e83004dc2c1401370d1d004dc416c0137094d004dc056401370853004dc205c01370619004dc04b4013700bd004dc0744013701cf004dc072401370a81004dc1a9c01370607004dc026c022f0cad008bc056c022f06b1008bc00d4022f003f008bc27f4022f05f9008bc2024022f0845008b404b602aa012d81c7804b6113e012d86e6804b603c2012d807a804b601de012d8074804b60e0e012d8322804b60a2e012d870c804b60186012d80ae804b6186a012d8044804b6025a0a0080aec078402bb064500aec145c02bb0e1900aec36b402bb108300aec1a9c02bb09bb03f64056602aa015981c780566113e015986e68056601ea01598074805660e0e01598322805660a2e0159870c80566038e015986538056601860159835380566010e0159804480566025a0a008081c05e4020701630081c05640207015d0081c03ac02070dad0081c3d9c020710210081c14fc020705390081c130c020704b70081c1304020704bd0081c14cc020704e50081c139c020701e10081c040c037f00f500dfc03b4037f089f00dfc1c1c037f064500dfc145c037f0e1900dfc2b54037f0b1d00dfc2b74037f06c500dfc071c037f0ca700dfc030c037f06a700dfc15cc037f057100dfc2ef4037f008900dfc206c037f0cc300dfc00dc037f003500dfc1f24037f081300dfc1c040a5101b58106806d603fe01b5807b806d60e0e01b58324806d60c8a01b58719806d6027e01b58366806d602f201b58362806d6219a01b580e384202027f02190449404b61e2a012d831c804b615fa012d86e7804b6041a012d80ff804b60386012d807b804b601e2012d8074804b601d6012d8383804b6070a012d877d804b60c8a012d828b804b60776012d870c804b61b5a012d8324804b60716012d8275804b618ce012d86c7804b621ea012d8873804b60c5e012d832b804b60c66012d831b804b601ca012d8086804b61122012d8443804b60f8a012d83e3804b61bbe012d832f804b60626012d808d804b615f2012d85fe804b60c46012d83e6804b61452012d881a804b617a2012d801f804b60766012d809f804b60a7a012d829f804b6123a012d8096806d6150201b580da806fe0ab201bf8719806fe143601bf8366806fe0432089280dac14fc036b053d00dac0edc036b01c300dac03dc036b00f500dac1c1c036b064500dac145c036b03bb00dac3864036b0dad00dac056c036b03d300dac0864036b0c4500dac0ccc036b07a700dac0dbc036b0b7300dac06f4036b100d05304056e0e0e015b86d68056e0c92015b83668056e02b601b580f6806d6143601b58428806d6194e01b5842981862025b064b0096c0f2c025b05790096c074c025b057b0096c073c025b10850096c1904025b10810096c21c4025b0fa305b94046e1b5a011b82758046e01d6011b83e28046e1122011b807b8046e0e0e011b870c8046e09ea011b827b8046e09f2011b82ae8046e0ac2011b85408046e132e011b86e98420a021b04eb0086c1914021b05170086c3864021b0dad0086c1924021b04e90086c016c021b0bd10086c188c021b0af90086c13d4021b04f70086c2824021b06c90086c265c11590109857e804261b9e010980768042601d2010980738042601d60109838380426070a0109877d80426169e01098324804260c8a0109889680426160a010986c78042609d601098633804261f8601098415804262252010981c6804260dc2010981c48042617c607b28072c373c01cb00ed0072c03a401cb00e70072c03ac01cb07070072c0e1401cb0efb0072c191401cb05170072c192401cb09170072c248c01cb0f0f0072c2be401cb10cb0072c1bfc01cb112d0072c2c1401cb0fc30072c3e9c01cb109f0072c016c01cb013f04564038e1ee600e38734810f2016f064b005bc384c016f0d81005bc0d7c1c79) (ReplayFast.packedGroup 4 0xc4500b1c37dc02c7065f00b1c192c02c7025100b1c054c02c70afd00b1c37e402c7015f00b1c16fc02c7028b00b1c386c02c7059d00b1c30b402c70e0b00b1c35c402c7066f00b1c048402c70b4f00b1c191c02c70a3300b1c2f3402c7028500b1c1dbc02c7038300b1c0e0402c7064100b1c2bfc02c70b7300b1c247402c706c100b1c246c02c70e4b00b1c197402c7094900b1c2be402c7062300b1c2f4402c700b300b1c227c02c700e700b1c03b402c7018500b1c20a402c707eb00b1c383c02c70ca100b1c39e40801015f85a78057e0c96015f81458057e0c8e015f83228057e17c6015f87048057e057a076e80a9c0e1402a70e2b00a9c26c402a7063900a9c18d402a7063100a9c42bc02a7062d00a9c2d0c02a710b500a9c18bc02a7063300a9c18dc02a70b7300a9c247402a706c100a9c246c02a70e4b00a9c197402a7094900a9c094402a70af900a9c188c02a70bd100a9c34fc02a700b300a9c010c02a703a100a9c192402a7038f00a9c057c02a700eb00a9c039c02a700ed00a9c058c02a7064100a9c311402a70df700a9c197c02a7015300bcc28c402f30d2300bcc29bc02f3040100bcc2bfc02f30e8308714058e02c2016385a78058e0c96016382df8058e05160163838c8058e0c92016383238058e1c1a016387088058e0cde016383218058e19b60163857f8058e180a016381c18058e17c6016382cd8058e190a016386168058e12ee016387398058e0b060163832f8058e050e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe2b00b1c26c402c7038500b1c42d402c7062f00b1c18cc02c7063900b1c18d402c7063100b1c42bc02c7062d00b1c2d0c02c703a100b1c010c02c7063700b1c34fc02c7) (ReplayFast.packedGroup 0 0x2c7))))
def a6 : List (Nat × Nat) := [(77,0x174038814107082000f807903601a80980410180074034013), (91,0x7102000ff07e83941c20b7), (113,0x7101f00af04881e0058028), (114,0xed46af2e807101c20c003c8104060011), (129,0x38815d0a082000f206a0300130082030010007c03a013), (132,0x1740aa81c4070830015e09c02080e0060011), (134,0x1abcba05550e205040f20410100074036019), (139,0xba01c408f03840f205902b80f804001d), (141,0xe205041c20c003c81040600230100074034019), (142,0xaf04780fc06002d015807c03b010007c03a016), (150,0xe205040e8038010007c03a005), (156,0xaa8099048822400c004), (159,0x5f00fa07903601ac08203b), (169,0x7101e00a802080c403a011), (170,0x710180073038010005c02c), (171,0x17e83880f10578104062011), (172,0x7100b405602a0104062011), (173,0x155038811e08e01c808202000f8074022006), (174,0x7102ba14107082000f207603901a80cc05a02b013007c0220100074034014), (175,0x3880b005782b413e084), (176,0x1dacd606870e202c015e0ad010007402200d), (177,0xe205041f80f00540104062011), (218,0x38814103c81ac0c005f02e81680ac054027013008201a)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b98324806e608c201b986ae806e608c601b9822d806e60c6201b9874f806e6167e01b9831a806e608ca01b9831c806e6038e01b9839b806e6120a01b98483806e6157e01b985b4806e6144e01b981e3806e6075e01b981e082dba02c70dad00b1c191402c7051100b1c1c1c02c7004300b1c227c02c700df00b1c03b402c700eb00b1c054c02c70e8d00b1c02bc02c700ad00b1c0e1402c7016300dcc06e4039f0db500e7c2f9c039f046100e7c117c039f0d5d00e7c15e4039f015b00e7c18c4039f0aff00e7c18d4039f0e8300e7c18e4039f0dc304be406e602c601b986d6806e60c8a01b98288806e60e0e01b98021806e6113e01b9806f806e601da01b98075806e602a601b98746806e6015e01b98059806e6085601b985a1806e6087601b9821e806e607d201b9857c806e60c5a01b982bc806e60c4601b98318806e617a201b9831a806e60c7201b986e1806e612fa01b98741806e615fe015b865b8056a02c70dad00b1c191402c7051100b1c1c1c02c7004300b1c227c02c700df00b1c29bc02c700ed00b1c03ac02c7015300b1c3a3402c700b300b1c02b402c703a100b1c0e1402c7064b00b1c3a4402c70c3300b1c112402c7044300b1c2fd402c710af00b1c111c02c7057900b1c31cc02c7063100b1c0dec02c7063500b1c056c02c7063900b1c2bfc02c70dc300b1c3a0c12f9015381c28054e216a015383178054e0c660153831b8054e0d82015380578054e015a015387158054e0086015381d08054e0c8a015382888054e113e015383838054e1b5a015383258054e0c8e015384d88054e1a7e0153831c8054e0c6a015383188054e04a2015380a98058e1b2e0163822e8058e0b2a016380b1806e60c8201b980e7806e601be01b980dc8074e160a01d384318074e03a601ed8702807b6179a01ed8519807b618e201ed857e807b614de065e80e9c38ac03a709b100e9c18e403a7063500e9c18c403a7025100e9c0e1403a710b500e9c18bc03a7063300e9c18dc03a706c100e9c34fc03a7016300e9c073c03a701b900e9c2c1403a70dad00e9c191403a7051100e9c1c1c03a7004300e9c227c03a700df00e9c311403a7064100e9c02bc03a700ad00e9c0e8403a7015300e9c365c03a7045d00e9c2dcc03a70a3500e9c39ec03a701bf00e9c195c03a7067300e9c2bf403a7012f08934073e128601cf81eb8073e1ace01cf880c8438a03730e2b00dcc0e14037310b500dcc18bc0373063300dcc18dc03730d3f00dcc058c0373064100dcc2dcc0373091d00dcc1b040373091b00dcc392c0373065d00dcc2524037309b100dcc18e40373063500dcc18c40373025100dcc2be40373062300dcc2f440373004300dcc19140373051100dcc227c0373070700dcc36b40373064b00dcc1924037300df00dcc03ac037300e900dcc07fc037301b900e7c2bf4039f017b00e7c3e9c039f0fc300e7c0564039f00d10511406e6008601b98715806e6070a01b9885a806e60c5e01b98319806e60c6e01b9869f806e602c601b98622806e602a601b98057806e6015a01b981d0806e61b2e01b9822e806e60b2a01b985b9806e6037201cf80df8073e0ca601cf8477835aa037f059500dfc192c037f0a3300dfc2c9c037f05bf00dfc191c037f05b300dfc0d6c037f0dff00dfc3874037f06df00dfc08fc179901b986d6806e60c8a01b98288806e60e0e01b98021806e6113e01b9806f806e603fe01b98715806e6070a01b9885a806e60c5e01b98319806e60c6e01b9869f806e602c601b98320806e60c9601b98057806e6015a01b981d0806e602a601b986cb806e608ba01b982df806e6136201b9831c806e60c6a01b98318806e60cfa01b985b9806e60d8201b98324806e603d201b980dc806fe0ca601bf873d806fe1bfa01bf8339806fe078a0a4080dcc31e403730dc100dcc0f140373065f00dcc090413d5016380a98058e015e016387158058e015a016381d08058e1b2e0163822e8058e0b2a016381c28058e216a016383178058e0c660163831b8058e16e60163848e8058e0d820163848d8058e1c960163832e8058e1292016384d88058e0c720163831a8058e0c62016381288058e15f2016383118058e17a20163869f8058e1286016380218058e0c8a016382888058e113e016383248058e1c2a016386fd8058e0c86016383298058e1e92016385e58058e02c601b9857f806e602f201b98582806e61ad601b98477806e602f601b980a2806e61e46048280bdc192402f7005b07e1405e61656017986fd805e60c96017982df805e60b2a01798323805e60b6601798127805e61c0a01798431805e61c06017985e6805e61ce6104a80b1c227c02c7064900b1c010c02c70e2b00b1c0e1402c710b500b1c18bc02c7063300b1c18dc02c70d3f00b1c02bc02c700ad00b1c0e8402c7015300b1c365c02c7045d00b1c385402c7064300b1c191402c7051100b1c1b0402c7094300b1c37ec02c70f4900b1c2f2c02c7020d00b1c078402c700ed00b1c03a402c700eb00b1c194c02c701c700b1c191c02c705b300b1c26c402c7063900b1c18d402c7063100b1c094402c708b300b1c333c02c7015900b1c2ad402c70cb500b1c32cc02c7082f00b1c2c1402c7048300b1c151402c70e8700b1c21f415f9015387158054e13620153831c8054e0c6a015383188054e04a2015383168054e070a0153885a8054e0c5e015383198054e0c6e0153869f8054e0086015381d08054e0c8a015382888054e113e015383258054e0c92015385a18054e215e015382df8054e02a60163857e8058e1bf2016380af8058e15fe016380b1805e61c1a01798708805e61b3601798337805e60c8601798582805e6005601798866805e602ea017985e5805e601da0a3e80b1c0e1402c70e2b00b1c26c402c7063900b1c18d402c7063100b1c42bc02c7062d00b1c42d402c7062f00b1c18cc02c7063700b1c1b0402c7004300b1c191402c7051100b1c227c02c7070700b1c36b402c7016300bcc037c02f310f300bcc39ec21c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1cf839b8073e120a01cf84838073e16d201cf867a8073e144e01cf81d78073e078e01cf81e082dba03730dad00dcc19140373051100dcc1c1c0373004300dcc227c037300df00dcc0834037301e100dcc054c03730e8d00dcc02bc037300b300dcc02b4037303a100dcc0e140373064900dcc06e4039f0d9700e7c055c039f043d00e7c10fc039f043900e7c18b4039f0e9f00e7c2cfc039f063100e7c1104039f063500e7c071c039f073700e7c18e4039f015900e7c1c0c039f0f3100e7c2414039f0b2900e7c289c039f091700e7c07ac039f0cf500e7c43b4039f056700e7c15bc134d01b986d6806e60c8a01b98288806e60e0e01b9844f806e601be01b98106806e603c201b980c2806e60742) (ReplayFast.packedGroup 2 0x6e61b5a01b98322806e60a2201b98383806e6008601b9844f806e601be01b98106806e603c201b980c2806e602a601b98746806e6016601b98056806e6074201b981c2806e60c9201b980dc8073e1d2201cf86198073e089201cf88578073e089601cf82228073e0c6201cf874f8073e167e01cf831a8073e089a01cf831c8073e038e))))
def a7 : List (Nat × Nat) := [(169,0x1c40780104062011), (173,0xaa81c408f04700e4041010007c03a011), (177,0x5d00e2026410007d02080c403a011), (188,0xe203f41e00b005682a413e099), (189,0x2aa071028205b0100074032011), (220,0xe2038010007c02080c403a011), (223,0x7101fe0f905802b415209d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15786e78055e01de015787168055e0c92015783838055e01e6015784f28055e01ce015780758055e1b9a015782888055e1b5a015783258055e1fba015785418055e150a015784bd8055e176e015782858055e019a015780c081f1202a708d100a9c38b402a7038500a9c2c1402a710eb00a9c338402a7095505fe402be11a200af844f802be008600af86e7802be01de00af8074802be0c8a00af8288802be070a00af873f802be1d0600af881a802be21d600af84aa82ff2015b089f0056c3a34015b0dcd0056c304c015b06390056c18d4015b06310056c010c015b0dcf0056c03b4015b00e90056c039c015b00eb0056c1914015b05110056c1c1c015b03850056c1b04015b0f8d0056c02b4015f06530057c3c3c015f10cb0057c44b4015f0b050057c431c219100ad8360802b61f1a00ad844f802b61d1a00ad8021802b6043200ad8072802b60c8200ad874f83d3a008703850021c0e84008700430056c02b4015f00b30057c02bc02a7015300abc058c02af015900abc304c02af063900abc18d402af063100abc18b402af015700b4c357402d30c3308574058e1e260163846f8058e1b2e01638748822fa02b30dad00acc191402b3051100acc1c1c02b3004300acc227c02b300df00acc03b402b3015300acc3a3402b300b300acc02b402b3038500acc058c02b3016900acc3a4402b30c3300acc112402b310af00acc18c402b3063500acc18e402b301cf00acc05640373097d00dcc15e41b85016980b1805a61b5a01698322805a60a2201698383805a600860169844f805a601be01698076805a602a601698746805a6015e01698059805a60742016980b4806e61b2e01b980ab806e6087a01b98316806e60c6201b9831a806e60c7201b980e7806e602b201b984be806e60af20dc280b4c06e402d3016300b4c36b402d3064500b4c144402d3070700b4c010c02d3089f00b4c037c02d300ed00b4c054c02d30e8d00b4c02bc02d300ad00b4c0e1402d3046100b4c357402d3063100b4c18d402d3063900b4c073c02d3097d00b4c2dac02b3004300acc36b402b3064500acc144402b3070700acc227c02b300df00acc03b402b3016300acc073c02b3097d00acc1c0c02b3091700acc06e402b3064b00acc2bf402b305c100acc083402b301e100acc061402b3015300acc3a3402b30e2b00acc190402b30d2100acc3a7c02b301c700acc3ddc02b3015900b4c04dc02d3073900b4c05a403a7081100e9c1ffc03a703d100e9c0f2c03a703b704534073e15fa01cf844f8073e1cf201cf87918073e1eea0b0480dcc058c03730dad00dcc19140373051100dcc1c1c0373004300dcc227c037300df00dcc0834037300ed00dcc054c03730e8d00dcc0e14037310b500dcc18bc0373063300dcc02bc037300ad00dcc38ac037303a100dcc1924037301b900e7c074c039f0db500e7c1184039f0d5d00e7c18c4039f063500e7c18e4039f0dc900e7c073c03d70d2100f5c071c03d7073700f5c333c03d70f2304be4074e037201d380b18074e1b5a01d383228074e0a2201d383838074e008601d3844f8074e01be01d381068074e01da01d380a98074e1d1a01d381c28074e216a01d383178074e0c6601d380578074e016601d387158074e074201d383248074e168601d3821e8074e0c5a01d383188074e0c6a01d3831c8074e1b9201d380e78074e1a4201d380e38074e0e6e01d386678074e1e46097c80e7c18d4039f063900e7c1c0c039f091700e7c14bc039f0dad00e7c1914039f051100e7c1c1c039f089f00e7c037c039f01ff00e7c0784039f064900e7c0f4c039f0edd00e7c344c039f0dc100e7c3114039f097d00e7c3054039f098307de406e60a5e01b980b1806e61b5a01b98322806e60a2201b98383806e6008601b9844f806e601be01b98106806e603fe01b980f0806e601da01b980a9806e61d1a01b981c2806e6216a01b98317806e60c6601b98059806e6015a01b98715806e6074201b98324806e61d2201b98619806e6089201b98857806e60c6201b9831a806e60c7201b98381806e61b9201b9848b806e6037201cf86908073e0c8601cf876e8073e1a2601cf86e08073e088a01cf860a8073e13060fbc80dcc19240373064500dcc071c0373073700dcc333c03730f2302224058e1b5a016383228058e0a22016383838058e00860163844f8058e01be016380ff8058e01ee016380758058e02a6016381c28058e216a016383178058e0c660163831b8058e0c92016380dc8058e03a6016380ac8058e0a7a016385328058e02c601cf85e88073e1e1e01cf83118073e0c8201cf857c8073e1d3e01cf887b8190a02c701b900b1c074c02c7015900b1c36b402c7064500b1c144402c7070700b1c010c02c7089f00b1c037c02c700ed00b1c03ac02c701cf00b1c056c02c7017b00b1c2bfc02c7016305824074e1b5a01d383228074e0a2201d383838074e008601d3844f8074e01be01d380768074e01d201d380758074e039e01d380e9807ae02b601eb87d3807ae15fe01eb80b182c1203a7053900e9c36b403a7064500e9c144403a7070700e9c010c03a7089f00e9c037c03a700f500e9c054c03a70e8d00e9c0e1403a710b500e9c18bc03a7063300e9c18dc03a70bd100e9c3c3c03a7062300e9c194c03a70af900e9c33f403a704f700e9c2c1403a70cc700e9c058c15fd01b986d6806e60c8a01b98288806e60e0e01b98021806e6113e01b9806f806e602a601b98746806e6070a01b9885a806e60c5e01b98319806e60c6e01b9870c806e60a6601b980dc8074e17a201d387878074e0c4601d383298074e15f201d3827a81b220373004300dcc192403730dad00dcc19140373051100dcc1c1c0373089f00dcc037c037300eb00dcc13cc03730a4900dcc0e3c037300ed00dcc03a4037301cf00dcc3e6c0373015b00dcc2bfc0373016300dcc2c140373112900dcc25ac03730bfd00dcc1f3c0373001100dcc15041675016380b1806e61d0601b880e7c14c4039f053700e7c14ec02b1) (ReplayFast.packedGroup 3 0x4a3072440566113e01598021805661b9e015980798056601de015980768056601d2015986e680566219a01598322805660a2201598383805660c920159874680566186601598056805660c6e01598319805660c5e0159831580566118e015984c58056611a2015984f2805661c5a015987f68056615fe01598057805661f1a015987da8056602a6015987428056615fa015980ac805a60442016987bd805a61c92016987bc805a61d3e0f5480acc3e3402b30fb500acc379c02b3089f00acc3a3402b3004300acc373c02b300f300acc03bc02b310cd00acc194c02b30e4900acc3dec02b3021d00acc055c02b30bd100acc428c02b3062300acc3a7c02b30437057c4055e0086015783228055e113e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51100abc054c02af00af00abc3a1402af0afd00abc060402af022100abc088c02af021d00abc055c03730c5900dcc429c037309ab00dcc10d4037303f900dcc2be40373062305e84060601e60181807780606219a01818021806061ef60181862f806061ef20181810f806060436018180b4806061d420181832080606094a0e4880b4c194c02d3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4300abc373c02af00ed00abc191402af008300abc373402af00f300abc03bc02af0e2d00abc3fb402af0aff00abc192402af070700abc279402af00e900abc433402af) (ReplayFast.packedGroup 0 0xabc227c02af))))))
def a8 : List (Nat × Nat) := [(33,0xe20104062011), (86,0x1abcba01c40788204082011), (87,0xbf05d00e2038415009f0208044014004), (169,0x5f82e804a02300a804c00e006e030013008002200a), (171,0xbf05d00e203c015008102080bc052011), (172,0x2e807101e20ae0568204082011), (177,0x17443880f105800b8058028), (180,0x74107c03800f0060), (231,0x6b12e8071023c0e103c810404001c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd670113c3d5c044f05570113c1564044f09c50113c2384044f02210113c08740955012180ac80486037201218360804860c6e01218319804860c5e0121831580486118e012180ab804860c96012182df804860c8e0121838c8048600420121855c804860b1a01218582804860b66012182ca8048603a6012181eb804861bce0121844f804861b9a012181038048600ce0121810d80486164e01218021804861b9e012180798048601d201218322804860a22012182ee804860bbe01218113804861ada01218467804861e16012187218048615f201218800804860c46012181e38048617a20121804480486070601218494804860052012184dc8048615fe012181c48048604b207728010c1c640043064b0010c16fc004301590010c191c004301b90010c1b04004306370010c18cc0043062f0010c18ac004308c70010c055c004305b30010c1654004301d30010c0f5c00430de70010c227c00430dcd0010c081c004300670010c086c00430b270010c010c00430dcf0010c03cc004301210010c1774004305df0010c17c400430d6d0010c3c2c00430af90010c188c00430bd10010c089c00430f470010c390c004310010010c0f1c004300890010c0e0c004300270010c00a4004300210115c1b8404570aff0115c09640457100b0115c35bc04570e370115c0c0c0e3d00898021802260e0e00898324802260c8a008984ef80226100e0089804c80226011208c28113c177c044f05dd0113c2c9c044f089f0113c3734044f00430113c192c044f06470113c1914044f002d0113c2114044f07a90113c4004044f03b90113c29ec1cf9012182d680486164e0121844f804861b9a01218021804861b9e01218325804860b7e01218322804860a2201218383804861b5a012183238048617b20121842380486119e012181b080486005a0121858d8048615f2012183118048617a201218113804860242022b846a808ae0692022b819681d0a044f00e70113c36b4044f064b0113c1f44044f091f0113c0e04044f0cef0113c2bfc044f0e7d0113c0964044f0b710113c1eb4044f0323071b4086e0b26021b82d78086e0bea021b82f98086e1b1a021b86b38086e1eae021b82ab8086e0ab2021b84e28086e11c2021b81108086e043a04aa8033c192c00cf05bf0033c1c6400cf06470033c086c00cf00670113c17bc044f0593055c4019e0c8e0067850e8019e0436006780338089e160a022781ad8089e164e022782d98089e0c6e0227844f8089e0086022786e78089e01ce022786e68089e0c8a022782888089e0e0e022786d68089e0c96022785ec8089e119e022780168089e13820227858d8089e118a0227857c8089e0f720227819f8089e0c46022782d68089e2232022785e88089e1c6e022784a98089e04b60227846a8089e06420c808033c2c9c00cf089f0033c010c00cf0dcf0033c03cc00cf00ed0033c373400cf07070033c192c00cf06490033c191c00cf06450033c3a1400cf08610033c367400cf0aff0033c2f6400cf03c70033c00a400cf0cb90033c349c00cf09ff0033c233c00cf0d8b0033c019c1af5021b83238086e143a021b85938086e0c6e021b844f8086e0086021b86e78086e01e6021b80738086e1b9a021b83838086e15fa021b810d8089e146a022784308089e1b3a022784628089e17b2022781e38089e119e022783658089e12da0227857c8089e0c460bd0810dc2bf404370647010dc0d6c04370a1d010dc2c9c043705b3010dc227c04370043010dc373c043700e9010dc192c043705bf010dc0e1404370719010dc2c1404370d8f010dc330c04370c6d010dc086c044f02930113c0d94044f07550113c0b4c044f0e7d0113c2bcc044f05ef07c34086e1ce2021b87208086e0712021b81d9828a2040f05950103c191c040f05b30103c4334040f03d70103c192c040f05bf0103c010c040f089f0103c1c64040f01ed0103c2ec4040f0b310103c2e44040f07bf0103c42e4040f0e210103c3694040f0e730103c4384040f0e350103c1d6c040f078d0103c2c5c040f0c090103c1754040f077d0103c0bd41e7d01ed80f68081e044202078111812b203db04a100f6c087c095101eb857e807ae01d201eb8075807ae1b5a01eb8322807ae160a01eb8894807ae02f601eb87d3807ae12d601eb8024807ae11ca01eb845c83e9203a7015900e9c06e403a70de700e9c227c03a7004300e9c373c03a700ed00e9c03a403a700e700e9c03ac03a70dcd00e9c191403a7051100e9c1c1c03a7064900e9c3f0403a701d300f5c3d2403d70f0b00f5c2be403d7062300f5c2f4403d710cb00f5c2bf403d7112d00f5c2c1403d70c6700f5c13ac03d7017b00f5c3e9c03d7109f00f5c44a403d708e500f5c150403d70bfd00f5c0044167501d3844f8074e1f8201d380ac8074e037201d383608074e0c6e01d383198074e0c5e01d384638074e1bce01d380218074e1b9e01d380768074e01d201d380738074e01d601d386e68074e07ae01d383228074e0a2201d383838074e070a01d386d68074e0c9601d383248074e0c8e01d380e38074e1ace01d387858074e15f201d383118074e17a201d388658074e15fa01d388968074e160a01d386c78074e18ce01d387e18074e066601d388948074e019a01d3887d8074e017601d381c181c4a038f064b00e3c191c038f0e1300e3c0d84038f035f00e3c0d74038f0e3d00e3c39cc0e85015780ab82342037303d700dcc227c0373064b00dcc191c0373094300dcc060403730fc100dcc3d2403730d6700dcc384c0373036100dcc0d7c0373035d00dcc38f403730e7303a14055e113e015780218055e1b9e015780798055e01de015780768055e01d2015786e68055e0c8a015782888055e0e0e015786d68055e0c92015780418055e13ca015787168055e1fda0157857f8055e02ae01b98315806e60c5e01b98319806e60c6e01b98360806e6030201b9873f806e61d0601b9881a806e6160a01b985fe806e609ea0a7880c0c3dc4030310e300c0c3a841ea5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1218593804861b5a01218325804860c9201218323804860c8a012185ec804861cfa01218467804862002012181e3804861b160121861f80486019a0121804b80486110e06e88010c0f5c004301590010c06e4004306c10010c379c004306370010c18cc0043062f0010c231c0043062b0010c055c0043089f0010c3734004301d30010c081c004300670010c2c9c004305950010c191c004305b30010c010c00430dcf0010c039c0043064b0010c16fc004306450010c1444004307070010c36b4004307190010c086c004300210090c2ae40243058d0090c2c14024301210113c2f64044f08cf0113c00b4044f0b1b0113c2be4044f06230113c2f44044f09530113c2354044f0adf0113c3634044f) (ReplayFast.packedGroup 2 0x21d844f808760086021d86e78087601e6021d80738087601d6021d86e68087607ae021d83258087615ce021d846a80876044e021d80db80876138e021d8470808760442021d810e808ae0956022b82f9808ae065208428113c36b4044f064b0113c1924044f06450113c362c044f0c3f0113c0334044f00970113c221c0dd1))))
def a9 : List (Nat × Nat) := [(16,0x2e8071015c0ad04e8204082011), (51,0x357174038810007f83e415a0a902080bc024011), (68,0xe7c1c409703a81cc06e02080bc02200e), (144,0x3571740aa81c409704702000ff072035006002f010007803a011), (171,0x5f82e807101e00a8040810405e011), (192,0xdda1c40780380102041), (220,0x1bb4ba01c407802b4102041), (227,0x38810007f83f41c20ad), (233,0x2e807101c20ae0568204082011), (245,0x76a3761740aa81c40a0838013809801c008002200a), (246,0x3f81f00f007002040fc041), (259,0x3880fe078038015a0a90408104040011), (269,0x3e01e00e006a82f01700b20520274102041), (270,0x73e3571740aa81c407f83e01e00e006a820409e041017807402200e), (275,0x155038812e08e01b809e030017808003a011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdad00acc192402b30d4500acc178c02b30afd00acc1d1c02b3005700acc13cc02b3038103e34048615fe01218325804860b7e0121838c804860c9201218323804860c8a0121848a8048613ba012186b08048615fa012182da804860b1a012186a2816ba00cf0aff0033c0e7c00cf039d0033c1b0400cf06370033c18cc00cf062f0033c36a400cf0de70033c227c00cf00430033c373c00cf00ef0033c03b400cf0dcd0033c191400cf05110033c1c1c00cf06490033c191c00cf03b90033c245400cf09dd0033c1f9400cf00330033c02ec00cf0d610033c2bf400cf038d0033c0ec400cf0e2d0033c163400cf0b930033c343c00cf0c010033c2f4400cf0b410033c188c00cf0955057c4008e00120023857f8008e0042002387488008e0372002383608008e0c6e002383198008e0c5e002383158008e0c96002381458008e1b4e002385a78008e113e002380218008e1b9e002380778008e01da002380748008e1b9a002381eb8008e0b7e002383228008e0a22002383838008e0e32002383238008e06ae002380118019e0efe006783ab8019e06ca006781dc8019e1c86006781d88019e0066006781c18019e003e006783778019e072e0067815e8019e050e006780a98019e1c6a006782c88019e0b3a006782fa816ba006706490019c1914006707e70019c1f940067004f0019c018411c9002381ab8008e0c96002381458008e1d22002385a78008e113e002386e68008e07ae002382df8008e0e0e0023838c8008e0c92002383238008e0c8a002381ad8008e058e002381608008e0dde002381c18008e179e002382cd8008e0046003381dc800ce065e00338721800ce13ba0033810d82bf20047064b0011c16fc004707190011c191c00470fd50011c4004004705f507c34002600420009874880026037200098360800260c960009814580026169e000981eb800260c8e00098322800260012002384678008e06ae002380dd8008e066e0023816381d5a001300210004c0e7c0013039d0004c3a44001301b90004c1b04001306370004c18cc0013062f0004c36a40013062b0004c379c00130da70004c227c001300430004c373c001300f70004c03bc001300e90004c3734001306450004c1444001307070004c0e1400130dad0004c192c001306490004c0024004702590011c3a1400470b930011c2c14004710eb0011c0f44004709550011c1b9c00470af90011c188c00470bd10011c42fc004704d90011c136c0c31000983258002600420009814580026169e000981eb800260c8e000983228002600ce000981c18002600120023872d8008e2056002383778008e0efe002381438008e06ca0e348004c019c001300230004c00cc00130afd0004c00840013039f0004c0e7400130e910004c06e4001306c10004c18dc001306330004c18bc00130da90004c379c0013089f0004c010c00130dcf0004c039c00130dcd0004c0f5c0013064b0004c191c001305dd0004c0484001308d50004c006400130ca90004c23ec00130b050004c002402b3097b00acc16d402b308c500acc2f4402b3062300acc2be402b30f0b00acc35b402b3031f04ae40486004601218019804860042012181cf80486073a0121874880486037201218360804860c6e01218319804860c5e012186d4804861bce012183258048605160121844f804860086012186e78048601ce012186e68048607ae012182df8048610b201218434804860702012186548048611f601218582804860012012184bd804861d06012184628048617a2012184ba804860c46012186c6804861eaa0121878f82be200cf0afd0033c008400cf039f0033c0e7400cf0e910033c06e400cf06c10033c18dc00cf06330033c18bc00cf0da90033c379c00cf064b0033c0a2c00cf089f0033c010c00cf0dcf0033c03c400cf00e90033c039c00cf0dcd0033c16fc00cf03850033c29ac00cf0ae70033c231400cf08d50033c019c024310f50090c2f44024309730090c188c02430f890090c2be4024305dd0090c25d402430d6d07854019e0042006787488019e0372006783608019e113e006786e68019e15fa006780218019e1b9e006780738019e15ce0067846a8019e0c6e006781cf8019e073a006783198019e0c5e006786d48019e14d6006784628019e0c96006781458019e07ae006782df8019e0c8a006782888019e0212006780168019e1f12006784ba8019e10b2006784348019e1b1a006781c08019e0fa2006780928019e093a0067810c8127a005b089f0016c010c005b0dcf0016c03ac005b07070016c1924005b06450016c25cc005b0b050016c319c18610021844f800860086002186e78008601da00218075800861b9a002181eb800860c96002180ac80086037200218360800861bce002187da800860c6e00218319800860c5e0021831580086118e002180ab8008603a6002181038008600ce00218010800b615fa002d8090800b60bba002d86b6800b61e16002d857c800b60c46002d85e8800b602b6002d857f800b60462002d873e800b6066e002d8467800b6005a021c8118c177c046305dd0118c2bf404630b270118c227c046300430118c373c046300f30118c37340463064b0118c16fc046306450118c1444046307190118c1924046306470118c08ac046300890118c0f1c046310010118c1d5c04630ab70118c17d4046302c90118c0b4404630ab90118c16440dd9022b8075808ae1b5a022b8325808ae0c8e022b81c1808ae1252022b887d808ae110e022b8582808ae071a09588090c0f5c024301210115c00b4045700290115c233c04570221057f40486113e01218021804861b9e012180798048601da012180738048601d6012186e68048607ae01218322804860a2201218383804861b5a012183258048616360121857c804860c46012185e88048602b60121857f804860242022b8110808ae119e022b8573808ae043a022b846a808ae1ace022b82f9808ae065208428110c2c9c0443064b0110c191c04430e3f0110c0cdc1fa9) (ReplayFast.packedGroup 3 0x64b0004c1924001306470004c002400470aff0011c008c00cf08cf0033c364400cf0dd50033c019c0243012100acc400402b305cd00acc173c02b303b100acc230402b30173001940486113e012186e6804860e0e01218324804860086012186e78048601da0121857f804861baa012181cf80486073a01218360804860c6e01218319804860c5e012186d4804860c96012181458048601d201218075804860b7e01218322804860a220121838c804860c8e0121872d804860b3a012180908056602e601598472805661a8601598582805660b6a015980ac8074e0b5e01d381c38074e0b1a01d387b78074e15fa01d3846a8074e226e01d381c0821a202b3059d00acc192c02b3028b00acc16fc02b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2383838008e0c92002380198008e1b2a002383ed8008e02e6002383758008e02d6002382a38008e15fa0023802e8008e119e002381cb8008e2256002388778008e1cf2002383778008e21420023837082f3a001300210004c3a44001301b90004c1b0400130b4f0004c227c001300430004c373c001300ed0004c3734001303d70004c1c1c0013) (ReplayFast.packedGroup 1 0x2383228008e009e002383608008e0c6e002383198008e0c5e002383158008e169e0023844f8008e1b9a))))
def a10 : List (Nat × Nat) := [(4,0x17403880ff0568204082011), (16,0x17403880ae0568204082011), (17,0x1da8dd85d00e204d825011e08c03b815e0aa05402400ae05402080b003e00e), (22,0x1740aa81c4066832415a08502080a403a011), (25,0x6ec0e204780bc05401f008003e00e), (272,0x38810007f839019e09f), (277,0x2e8155038814106f027c07002f010007402200f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x430093c373c024f00ef0093c03b4024f00e90093c03ac024f0dcd0093c4334024f06450093c1444024f07070093c0e14024f06490093c191c024f0b050093c43ac024f09550093c2be4024f06230093c2f44024f10bf0093c35e4024f0c670093c2bfc024f0f230093c2c84024f01ed0093c0b24024f0b31070f4013e0012004f80108013e073e004f81ce8013e1d22004f80dc8013e0d82004f831b8013e0c66004f83178013e1b52004f83158013e1bce004f86d38013e113e004f80218013e1b9e004f80778013e01da004f80748013e01ce004f80758013e1b9a004f88668013e0c8a004f82888013e0e0e004f81c28013e0c92004f83238013e009e012785828049e21d6012785a38049e12aa0127857c8049e0c46012785e88049e126e0127885f8049e1af2012783ea8049e18ce012780928049e024e016b879181282009f00090027c0084009f039f0027c0e74009f0e910027c06e4009f06c10027c18dc009f06330027c18bc009f0da90027c379c009f064b0027c0a2c009f089f0027c010c009f0dcf0027c039c009f0dcd0027c0f5c009f004f00b5c2bfc02d7010900b5c29dc02d701590462404260c8e010982da80426219a01098021804260c8a0109828880426113e010987a48042603da01098785804261d0e0109857c804260212016b831182f4202b3004300acc227c02b3064700acc2ec402b30b3100acc0c7c02b30dab00acc26fc21c1004f88668013e07ae004f80218013e0c8e004f87418013e03da004f85d88013e18a210d48011c0024004700210011c0e7c0047039d0011c3a44004701b90011c1b04004706370011c18cc0047062f0011c36a400470de70011c369c0047089f0011c3734004710cd0011c0f5c004700430011c191c004700230027c2bfc009f004f00acc048402b305b500acc3a0c02b3006100acc07b402b30bb100acc2cc402b3031b00acc25c402b30dab00acc26fc21c101218467804860b9e0121831b804860c6601218317804860c560121844f804860086012186e78048601de012180748048601ce01218075804861b9a01218322804860a22012181c2804860c920121832380486160a0121887580486168e012184aa804860dce0121857c804860702012183118048617a20121849b80486217e012184a980486124a012183ea8048606fe012186338048611aa0121846280486075e0121857e8048606560121817982aca009f00230027c2bfc009f00090027c0084009f0e910027c06e4009f06c10027c18dc009f06330027c18bc009f0de70027c192c009f028b0027c369c009f0b4f0027c0e7c009f089f0027c3734009f10cd0027c16fc009f03850027c1c64009f06470027c1914009f08450027c091c009f004f0090c39b4024302c50090c0af4024302850090c2c8402430b450090c0e3c02430af30090c3e1c024305ef0090c07b402430e83087c4013e073a004f86d48013e0c56004f844f8013e0086004f86e78013e01de004f86e68013e0c96004f82df8013e0c8a004f82888013e070a004f838c8013e0c8e004f80308013e160a004f88758013e12aa004f857c8013e0c46004f85e88013e21f6004f857e8013e1642004f82c98013e057e00668011c0024004700210011c0e7c0047039d0011c3a44004701b90011c1b04004706370011c18cc0047062f0011c36a40047062b0011c379c0047064b0011c0a2c00470da70011c227c00470dcd0011c304c004706390011c18d4004706310011c18b4004706290011c010c00470dcf0011c03bc004700e90011c1914004705110011c0e14004703910011c008c009f004f0090c009402430d910090c007c02430e3b0090c018402430b050090c43ac02430d310090c255402430bd10090c2be40c4500618325801860b7e0061838c801860c8e006182da801860b2200668027c0e44009f03b10027c0e7c009f039d0027c1b04009f06370027c18cc009f062f0027c36a4009f062b0027c369c009f089f0027c010c009f0dcf0027c03bc009f00ed0027c03a4009f0dcd0027c192c009f05bf0027c1c1c009f07190027c1924009f06470027c1914009f00330027c0484009f08cf0027c38ec009f004f0030c239400c3006100acc1f6c02b30d6100acc16d402b3059100334013e0c96004f82df8013e0e0e004f81c28013e0e32004f83248013e0c8e004f83228013e009e015982a3805661b2a015984578056621de015986cc805660b6a00668090c173c024305cd0090c37540243017304604019e0b3a006782fa816ba004703910011c0ec40047039f0011c1b04004706370011c18cc0047062f0011c36a40047062b0011c3ed400470de70011c227c004700430011c373c004700f70011c03bc004700ed0011c039c004700eb0011c3734004710cd0011c1c1c00470dad0011c1924004706470011c1914004700230033c239400cf00610033c1ca400cf00670090c00cc024307db0090c23dc024305530090c0e24024300bb0090c3584024306190090c38b4024305b50090c1644024304f90090c2be4024306230090c2f440243015b0090c1ba402430afd0090c136c02430e790090c1f4c024308830090c07b40243037d0090c12640243031703b24019e169e0067844f8019e0086006786e78019e01de006780748019e1b9a006781eb8019e0c8a006782888019e0c8e006781c18019e003e006783778019e072e006781638019e057a006787168019e02a6006786ad8019e0e76006787a48019e17a2006787858019e15f206228011c0ec4004710cd0011c190c004706c10011c18dc004706330011c18bc0047062b0011c2d3c0047089f0011c010c00470dcf0011c03d4004700ef0011c03b4004700e90011c3734004703d70011c1914004705110011c1c1c004703850011c1924004706470011c013c004700230033c0e0c00cf001f0033c1bbc00cf03970033c0b1c00cf02bd0033c054c00cf0cc70033c1bac00cf06c70033c356c00cf04ad0033c23b400cf038d0033c07b400cf0c7b0033c2efc15f9) (ReplayFast.packedGroup 3 0x4f85e88013e217e004f86bc8013e18ce004f87918013e03da004f82db8013e1662075a8011c008c009f00090027c0084009f0e910027c06e4009f0de70027c369c009f089f0027c3734009f03d70027c192c009f05bf0027c010c009f06470027c16d4009f01090027c2ec4009f0b310027c0564009f0e9d0027c0184009f031b04b84008e0012002380108008e073e002381ce8008e1d22002380dc8008e0d820023831b8008e0c66002383178008e1b52002386f38008e1b4e002385a78008e113e002386e68008e07ae002380218008e0c96002383238008e0046004f80278049e119e01278093805ae0212016b85d8805ae21aa016b81b1805ae1726016b82ed8186a024f062b0093c227c024f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2381c28008e0c92002383238008e1b9e002386e68008e01d6002380748008e01da002380778008e0042002381cf8008e1d22002386d38008e0372002383608008e1bce0023831b8008e0c66002383178008e0c56002386d48008e0012002380118013e160a004f88758013e21de004f84aa8013e13ee004f81d98013e15f2004f81e08013e0c46) (ReplayFast.packedGroup 0 0x2388668008e07ae002381ce8008e0086002383228008e0a220023844f8008e0e0e))))
def a11 : List (Nat × Nat) := [(17,0xba01c40568204082011), (48,0x1c4072835415a099), (51,0x3941aa0bc05c02c815a094), (144,0x1ab8ba01c406a833815009802080a4024011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1587878005609660015880f80056008600158011800561d7e001580ff8005601da00158075800560c96001582df800560c8a00158288800560e0e0015870c800561b5a001583248005602b60015857e800561cf2001582c680056090a00158521800561f0a00158478800560cde001581c180056003e0015839d800560dc2001584bd8005609fe001580938005607020015800a80566006e01598888805660cbe01598597805660cc2015984568056606560159845880566071a07ac8093c18cc024f06390093c010c024f00230093c3afc024f00e70093c1914024f05110093c227c024f07070093c36b4024f064b0093c191c024f08410093c3c1c024f012b0093c195c024f065f0093c41ec024f0bcd0093c0c040e3d0109874880426009e01098463804260c5e0109831980426113e01098746804260ca6010981ce80426122e01098381804260c720109831a804260c62010986de804261e1e0109874f804260d82010984a1804261c2e0109832a8042609660109880f80426095e0109859380426008601098011804261d7e010980ff80426030a0109807a8042601de010980768042601ce01098075804260c96010982df804261b5a0109838c804260c9201098323804260c8a010987168042602120127857f8049e02b60127839d8049e15fa012786878049e1cf2012782c68049e0772012783758049e1ed6012787eb8049e090a012787c08049e0cde012781d88049e0a5e012784cc8049e1136012787c28049e1212012781a58049e07a2012781e28049e00960127832b8049e0f06012781858049e06be012781ae8049e0e120127871b8049e04b6012781698049e05260127871a8049e067a012783b48049e053a012788888049e0256012784a781f42021300430084c3afc021301ff0084c03bc021300eb0084c1914021305110084c3a0c02130e850084c121402130afd0084c2a1c021308f30084c002c1505004f844f8013e1d1a004f874f8013e0d82004f84a18013e1c2e004f832a8013e0ca6004f848b8013e123a004f82598013e203e004f84918013e0e06004f831c8013e0c6a004f83188013e0c5a004f83148013e0086004f80118013e1d7e004f80ff8013e01e6004f80778013e01d6004f83228013e0a22004f83838013e0c8e004f80418013e045a004f85e88013e0c46004f80278042615ea01098741804261d0a0109833980426000e010985438042611e60109889380426007e0b8a8027c1b04009f00430027c008c009f0ebf0027c07fc009f00f30027c03b4009f07070027c36b4009f06470027c1914009f00290027c32e4009f0d270027c3c6c009f03b90027c0f1c009f00490027c0dbc009f06730027c26641fad00498593801260c9600498323801261faa00498030840020047039d0011c010c0047089f0011c1c1c00470dad0011c192c004706470011c1914004703d70011c4334004700230024c189c0093062b0024c18bc009306330024c18dc009306c10024c250c0093004f0024c0f2400930e8d0024c3a4400930c330024c3e34009301090024c2e6c00930c130024c0124024f00ef0093c03cc024f06390093c3a0c024f06350093c18c4024f062d0093c36f4024f09890093c18a4024f0f130093c049c02b3065300acc317402b304b300acc245c02b30b2700acc407c02b3091d00acc08b402b30bd100acc188c02b310b300acc32e402b30d2700acc0ee402b303c700acc3f5402b3006108004049e0046012780278049e073a012781e48049e113e012787468049e0c4e012783158049e0c5e012783198049e0c6e012783608049e1f1a012780848049e18260127831c8049e0c6a012783188049e0c5a012787898049e1866012787488049e0c8a012784c48049e1b7a012783238049e0092012782da8049e1d0e012787418049e1b5a012780218049e1736012780798049e01de012781dd8049e219a012781eb8049e0e0e012783258049e04320127809380566164e0159874f805661eaa0159825980566203e015981168056617e60159865c805661a4e015981dc80566078e015987ea8056600c210008093c36b4024f00430093c2e6c024f00ef0093c28ac024f06490093c1c1c024f00f30093c2794024f06450093c38b4024f00f50093c03b4024f00eb0093c1444024f089f0093c191c024f06430093c12cc024f09170093c248c024f101f0093c2474024f022d0093c2c34024f0b070093c32dc024f0cb90093c349c024f0c990093c331c024f068f0093c2cd4024f0ded0093c1b14024f050b043e40426219a010981c28042600e60109886080426043201098314804261a4201098316804260c720109831a818c20093089f0024c3a34009306270024c18ac0093062f0024c18cc009306370024c1b04009309430024c4334009300430024c1c1c00930dad0024c191c009306450024c2e6c00930c130024c03a4009300ef0024c03cc009306390024c18d4009306310024c18b4009306290024c36f400930f130024c2624009300490084c190c02130c5d0084c12cc0213101f0084c08b40213105d0084c0014021308b50084c075413ed00498021801260c8a004986d680126173600498077801261c5a00498324801260e0e004980798012613ca00498609801260c720049831a801260c6200498316801260c520049807a8012601d200498075801260d82004987c680126113e004987468012612860049870b80126095e004981eb801260c960049832380126164e0049874f801261eaa0049825980126122e0049868b80126203e0049848e80126045a004985e88012620ba0049831180126000a0049845a8012619d6004986708012613ee004980ea801260e4e004988598012600920109832a8042606660109873f80426003a010984a2804261296010984558042614420109880080426019a010981e3817fa009f00230027c189c009f062b0027c18bc009f06330027c18dc009f06c10027c250c009f03d70027c227c009f01810027c39ec009f0f490027c071c1acd) (ReplayFast.packedGroup 3 0x1f83258007e0b7e001f82888007e1fba001f86dc8007e150a001f85418007e195e001f81c08007e0736001f81ca8007e11aa001f81a381d1a002b0e9f000ac227c002b0e8d000ac194c002b0917000ac1c0c002b0639000ac18d4002b0631000ac3a44002b0043000ac008c002b0ebf000ac0e74002b0647000ac1914002b06c1000ac250c002b0e17000ac1954002b004f000ac36f4002b0f0f000ac0424002b0397000ac02ec002b0085000ac0054003f0aff000fc3a0c003f0e85000fc1214003f0afd000fc23cc003f0011000fc002c0dd10015874880056118e00158317800560c660015844f800561d1a0015832980056073a0015848b800560e060015831c800560c6a00158318800561b7a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5110027c1c1c009f0dad0027c007c009f10a30027c2a1c009f01510027c23cc009f0b8b0027c4084009f00350027c2f44009f0b1b0027c2be40c45001f83248007e0e0e001f87488007e0c6e001f83198007e0c5e001f84638007e0086001f80118007e1d7e001f80798007e0c8a001f86198007e1316001f84f28007e01de001f87168007e01ce) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6370027c18cc009f062f0027c18ac009f06270027c3a44009f08c70027c227c009f0e8d0027c010c009f00230027c3afc009f01ff0027c03bc009f00eb0027c1914009f) (ReplayFast.packedGroup 0 0x9f))))))
def a12 : List (Nat × Nat) := [(10,0x1abc3880ff07882b413207802080a4040011), (15,0x1ab8aa81c407882b40c2041014808003a011), (17,0x1c40568204082011), (36,0x7102000ff077037815a099), (39,0x35707101f80f105681e00c2041014808003a011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b831c804ae0c6a012b8318804ae0c5a012b8314804ae0732012b8323804ae0b6a012b8021804ae0046012b875f804ae030a012b8079804ae01de012b81ce804ae0c8a012b8288804ae113e012b81c2804ae1c32012b86d6804ae0c96012b8324804ae1d22012b8084804ae132a012b8093804ae0c5e012b8319804ae0c6e012b8360804ae1246012b868b804ae123a012b8787804ae12de012b84a1804ae17a2012b86de804ae1312012b8683804ae1972012b870b804ae0c46012b864f804ae078e012b84da804ae15ea012b832a804ae0cde012b889d804ae112e012b8485804ae049e012b81a2804ae06fa012b84dd804ae0cae012b81c3804ae0616012b83b2804ae0766012b86c2804ae176a012b83ff804ae066a012b8095805ae076e016b85f58197a024f03990093c010c024f0ebf0093c0834024f01850093c03dc024f00f50093c03cc024f00ef0093c1914024f05110093c227c024f07070093c36b4024f06490093c18ac024f08c70093c262c024f06270093c2bb4024f0ccd0093c2794024f00590093c156c024f04f90093c158c024f10730093c2c6c024f09550093c3794024f090d0093c2a4c024f003b0093c1c9c1769005987e88016601de0059870c801661b5a0059857c801661dee0059831180166112e005985e88016609ca09ba800fc192c003f0649000fc1914003f04e9000fc016c003f00d1000fc2f44003f0739000fc2c0c0c450011831280046113e00118746800460e0e0011832380046003a00118084800460ca60011848b8004609660011874880046008600118011800461d7e001181068004601e6001180778004601da00118075800460c8a00118288800461b5a00118325800460c920011800f80046203e0011811680046172a0011857f8004600b20011827880046110e001180088049e01a2012787ae8049e0e72012780a682f0a00b30e91002cc227c00b30e8d002cc194c00b30707002cc12cc00b3001f002cc407c00b30043002cc008c00b30ebf002cc03bc00b300f3002cc08b400b308c7002cc18bc00b30633002cc191c00b3024f002cc2cac00b30109002cc005400b30917002cc1c0c00b30639002cc16d400b3020d002cc061400b300e7002cc03ac00b30dad002cc1c6400b30649002cc191400b30127002cc0e5c00b300bd002cc021400b302cd002cc1cdc00b306e9002cc016402d70a4900b5c002c02d70cbd00b5c0e1c02d70abd00b5c3c1c02d7096f00b5c22a402d7014f00b5c195c02d706ab00b5c197c02d7097300b5c17a402d7062100b5c08a402d70f8b00b5c1d3c02d703b300b5c2f6c02d70fcd02404049e1d220127844f8049e1d1a012783298049e0e0e012782598049e003e0127880f8049e0086012780118049e1d7e012780778049e01e6012781168049e118e012783178049e0c66012780848049e132a012782458049e122e012783818049e01d6012781c28049e1b5a012783258049e0c8e01278093805ae0706016b8868805ae0cde016b80b5805ce07620173865e805ce1c72017381c68256202d7091700b5c010c02d70ebf00b5c061402d700f500b5c03bc02d700eb00b5c191402d7051100b5c192402d7096f00b5c056402d7000b00b5c21e402d70b7b00b5c1fc402d708ad00b5c00ec02d7072705da4049e0c66012783238049e049e0127848b8049e0e060127831c8049e0b6a012780218049e00460127875f8049e041a012780738049e01d6012783838049e0c92012786578049e0cbe01278093805ae12de016b84db805ae078e016b80ac805ae1492016b8005805ae070e016b83e9805ae0fa2016b8441805ae06fa016b8092805ae0cae016b83b2805ae0cde016b84b9805ae0632016b85ed8398a02b304b300acc407c02b3091700acc010c02b30ebf00acc083402b300ef00acc03ac02b3064500acc144402b3064900acc2a0c02b306e900acc142c02b3050100acc3be402b309d700acc3e7c1159012780218049e00460127875f8049e030a012780778049e01d6012783228049e0a22012783838049e1b5a012783258049e0c920127865e8049e09e6012780a68049e14a60127802c8049e1eba0127832b8049e1506012781c08049e12e6012781ca8049e0cb2012781488320a021300150084c30cc02130e910084c227c02130e8d0084c010c021300230084c3afc021300f30084c03bc021300ed0084c19140213048d0084c3174021304370084c0fec021304570084c020c021309430084c38b4021306c10084c18dc021306330084c18bc0213062b0084c189c02130af90084c3fb4021306230084c2bfc02130bd10084c3a0c02130e850084c12a40213001f057e40056113e00158746800560ca60015848b800560e060015831c800560c6a00158318800560c5a00158619800561d22001580218005600460015875f8005603fe001580798005601da001581ce800561b5a0015874f80056002a010984688042608920109878980426085a010981f58042608aa010983158042615f201098317804260c46010983198042617a20109831b80426009e010982288042602120127857e8049e1d0a0127857f8049e00520127878d8049e13320fe28084c18cc021306370084c2c9c021307030084c18e4021300430084c008c02130ebf0084c03b4021300eb0084c1914021305110084c1c1c0213064b0084c1924021306470084c2e5402130a6f0084c449c021308f30084c2bfc0213065f0084c04940213012f0084c00440213000b0084c093c0213066f0084c195c021306e90084c25cc0213037b0084c2f6c02130af304104013e0c8e004f82da8013e01da004f80738013e01d6004f80218013e0e0e004f8743844b2002b0e9f000ac30cc002b0e91000ac227c002b0e8d000ac010c002b0023000ac3afc002b00f3000ac03bc002b00ed000ac1914002b00150027c18dc009f06330027c18bc009f062b0027c231c009f098b0027c189c009f0e2d0027c3fb4009f0aff0027c3a0c009f0e850027c2bf4009f004f0084c05a41ef5) (ReplayFast.packedGroup 4 0x181cc800061b5a000180218000600e6000185cd80006041a000180798000601de000180768000601d200018329800060c8a0001828880006113e00018383800061c3200018324800060c8e00018000800ee1e1e003b831b800ee0c66003b8317800ee0c56003b8463800ee1316003b8576800ee199a003b87f6800ee13ca003b857f800ee02a6003b802c800ee1d06003b8742800ee000e003b827a800ee1636003b84aa800ee0862003b8093800ee00760b2e8000c0e64000300730000c2654000306530000c245c000307030000c18e4000306350000c18c40003062d0000c18a400030dad0000c010c00030b9b0000c0834000300f30000c03bc000304b30000c1914000305110000c227c000307070000c0e1400030e190000c1924000306270000c26240003062b0000c19f4000309e50000c18bc00030aed0000c333400030c9f0000c31a4000306330000c19bc000310b10000c18dc000306c10000c248c00030d170000c407c0003091d0000c24c4000309430000c2f44000303bd0000c35640003113b0000c1404000308970000c242c00030e170000c391c000306230000c39340003000100b9c001402e703c100b9c26ec02e7065700b9c195402e7105d00b9c0c2c02e7083d00b9c0dd402e70f7b00b9c05ac02e710a900b9c297c02e70e8500b9c243c02e701710859405ae00e6016b8279804ae0ca6012b848b804ae0e06))
def a13 : List (Nat × Nat) := [(0,0x15543880f805702000fe07802080a4022004), (8,0x5d02aa07101e20ad04e02640f006102080a4040011), (10,0x1c407f83c415a09903c0104040011), (15,0x1da8aaa1c40bf02000fe06102a00f803a01b), (39,0x5d02aa07102820e104c8104040011), (44,0xed45d02aa871028206a03300e00600290130088014004), (132,0x1c407882b413207e03c0104040011), (147,0x1da8c685550e202b810007f03081500820290100074022004), (149,0x15543880f807882b413207803081500820290100074022004), (172,0x3b51abcaa81c404001fc0c205402080a404c02000e8044014004), (181,0xaaa1c407c03c415a09903c018408202900e8054022004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7b0243405ce214a017385fb805ce069208d480b5c36b402d7064b00b5c192402d7078500b5c1b5c02d700d100b5c143c0f8901658375805960e4e07fe80a7c1ba4029f00850541400ee0c56003b81cf800ee0722003b81c7800ee0ca6003b848b800ee0e06003b831c800ee0c6a003b8318800ee0c5a003b86d6800ee0086003b8039800ee1736003b80e1800ee01ee003b807a800ee01e2003b8074800ee01d6003b8322800ee0a22003b844f800ee0e0e003b81c2800ee0c96003b8323800ee1e1e003b887a800ee1d06003b8127800ee20d2003b801d8053e029e016580b2805ae2162016b86d4805ae0b7e016b8748805ae0516016b862c805ae0266016b80b5805ce15f201738311805ce17a201738272805ce09d20173829c805ce0a7a0173829f805ce1ece01738806805ce112201738712805ce121a017381c0805ce11aa017381e1805ce1c6601738434805ce1c6a01738501805ce050e017381e3805ce03560be480b5c191c02d705b500b5c36b402d70b9b00b5c061402d700f500b5c03bc02d7064500b5c144402d7064900b5c13dc02d7095500b5c0df402d70d8900b5c251c02d706eb00b5c1c9c17690165802180596113e016586d680596202e016586ee8059617a20165857c8188a029f004300a7c36b4029f002300a7c3dc4029f08d300a7c379c029f0ddd00a7c2f44029f0af903114007e0c6e001f83198007e0c5e001f83158007e0c4e001f81dd8007e1b5a001f80218007e00e6001f85cd8007e01d6001f83248007e15fe001f802b8007e0292001f84638007e003e014f80118053e1ee2014f84698053e1d5a0cca80a4c36b40293004300a4c2e6c029300eb00a4c192402930d3b00a4c03cc029300ed00a4c1c1c0293064700a4c191402930fed00a4c00a4029300bb06ca4007e0e0e001f83228007e0c92001f831b8007e0c66001f83178007e0c56001f83138007e15fe001f802b8007e1b5a001f80218007e00e6001f85cd8007e01da001f86f18007e01d6001f83728007e0ca6001f844f8007e073e001f800f805260292014f80a88053e1606014f84728053e2146014f83118053e1286014f85e88053e09ce014f880b8053e07de014f856a8053e15ba014f864e8053e1b22014f81dc8053e18ba014f870083cca003f0707000fc1914003f0649000fc015c003f0dad000fc010c003f0073000fc2e6c003f00ed000fc378c003f00eb000fc34ec003f06e5000fc194c003f0917000fc1c0c003f0639000fc18d4003f0631000fc18b4003f089f000fc4084003f10ab000fc21f4003f0bd1000fc42c4003f0da9000fc05ac003f0623000fc3164003f0b03000fc04cc003f0165041f4005e0076001781dd8005e0ca60017848b8005e0e060017831c8005e0c6a001783188005e0c5a001783148005e1b5a001780218005e00e6001785cd8005e030a001780768005e01d6001782598005e0e0e001783248005e0c8a001783608005e1a2e0017880f8005e123a001787878005e1ee2001785e88005e0c4e001783118005e0cfa0017800b8007e2166001f802b8007e1fc6001f85178007e1fb6001f86f18007e215a001f801b8180a002f06c1000bc250c002f0e17000bc0eec002f0f71000bc194c002f0f0f000bc245c002f0703000bc18e4002f0635000bc18c4002f062d000bc36b4002f0043000bc01cc002f0b9b000bc0834002f01ff000bc03c4002f00eb000bc1c1c002f064b000bc191c002f024f000bc053c002f0a87000bc1954002f05c3000bc0534002f025f000bc3144002f0363000bc0e6c002f028b000bc19ec002f0bad000bc42ac002f0ce5000bc005c003f0767000fc365c003f0c57000fc0edc003f001f00b9c0f1402e702a100b9c1d0c02e70c5d00b9c0dac1ae5014f83608053e1286014f870b8053e0776014f87b88053e0ca6014f87878053e122e014f83818053e0c72014f831a8053e0c62014f83168053e1b5a014f80218053e00e6014f85cd8053e041a014f80788053e01d6014f83838053e0c96014f83248053e0c8a014f80a7805ce0cf601738855805ce14aa0173841a805ce1d5a017381db805ce02a2017381e2805ce073601738067805ce115a01738454805ce0caa0173839c805ce0b8601738628805ce18ba0173871b805ce0be60d7c80a7c191c029f024f00a7c194c029f0f0f00a7c189c029f062b00a7c18bc029f063300a7c1b04029f094300a7c385c029f03bb00a7c3dc4029f091700a7c1c0c029f063900a7c18d4029f063100a7c18b4029f0dad00a7c010c029f007300a7c2e6c029f018500a7c03bc029f064500a7c1444029f070700a7c192c029f039d00a7c3a44029f028b00a7c38c4029f0c5900a7c04cc029f09a500a7c296c029f112700a7c195c029f065500a7c3144029f0d8500a7c05cc029f08ad00a7c22a4029f082d00a7c38dc029f014f00e9c164403a705f300e9c2db40cbd01738323805ce0b6a017380e1805ce030a0173807b805ce01de01738324805ce1b1201738713805ce06fa0173877981fca029b064700a6c16d4029b071900a6c1924029b039500a6c142c029b06d900a6c275c029b08a9071b400ee0ca6003b848b800ee0e06003b831c800ee0c6a003b8318800ee0c5a003b8314800ee1b5a003b8021800ee00e6003b85cd800ee03fe003b80c2800ee01d6003b8322800ee0a22003b870c800ee0c96003b8324800ee0a5a003b8299800ee0dca003b865e800ee029a003b85e8800ee071a003b8068800ee2156003b8856800ee0c46003b8858800ee0702003b800c800ee2166003b8011800ee14a6003b84cc800ee007601738360805ce1e1e017384a1805ce0c4e017386de805ce1c2e01738315805ce0cfa0173862c805ce0caa01738317805ce051601738099805ce0c6601738597805ce0cbe017381ca8320a00770e19001dc36b40077064b001dc191c00770637001dc235400770633001dc231400770973001dc18bc0077062b001dc231c00770627001dc2f8c00770af9001dc2564007704f5001dc0ee4121d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd0103c273c040f0ee10103c334c040f0afd0103c1434040f05030103c114c040f05c10103c0964040f0db50103c127c040f01990103c238c040f03bf0103c1cc4040f04a70103c2bec040f0f2d0103c388c1c6901d58360807560c6e01d58319807560c5e01d5846380756072201d58315807560c4e01d58324807561fde01d58898807561de201d587d680756074201d584c08075615fa01d587d9807561e4201d580498319a03a7038b00e9c190403a7091700e9c19cc03a706c100e9c18dc03a7063300e9c18bc03a7062b00e9c189c03a704a500e9c392403a7071900e9c191c03a7039100e9c2cac03a7024f00e9c44c403a702cd00e9c124c03a70dcf00e9c0a1c03a700ef00e9c03cc03a7) (ReplayFast.packedGroup 2 0x103c12ec040f064b0103c1924040f04330103c2fdc040f06410103c245c040f06730103c0754040f04930103c2174040f01e10103c03c4040f00430103c1b04040f06370103c18cc040f062f0103c231c040f062b0103c189c040f04a50103c3924040f06450103c2274040f))))
def a14 : List (Nat × Nat) := [(11,0x1abcaaa1c407c02640f006102080b803a011), (15,0x1ab8aaa1c407c0278132078030810403a011), (29,0x18d0ba05550e203e015e09f03c010403a011), (164,0x2e8071008202f010007c03a011), (166,0x70235787102380fd06d02f013206102a009404001d), (167,0xaa812801c00dc0600290120044014004), (178,0x38816009b02000c205c02b810404c020), (181,0x1c40be047010007d036017004001d), (185,0x2e815541da0e005681f00c004c), (233,0x1c407e03d81ce0e005c027c13207c03000c0052011), (234,0x6ec2aa071018209f0170088040011), (259,0xe203f01c009f04001f00c002e016808002200b)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d84f280176012e005d82298017615fe005d81cb80176017a005d84ef801760b66005d802e80666094e0199807b80666033201b7824f806de186601b78617806de11a601b781be8293a03330c8d054c403de072a00f782ca803de155608d2802ec2cac00bb0641002ec245c00bb0673002ec1b0400bb0637002ec18cc00bb062f002ec18ac00bb0627002ec129400bb0e49002ec1c6400bb0647002ec3a3400bb0afb002ec127c00bb035b002ec2a6400bb01b7002ec0b3400bb03bd002ec126c00bb024f002ec095400bb0337002ec2c1400bb1117002ec2a44092d000d844f800360c82000d848b800360ce6000d8360800360c6e000d8319800360c5e000d8315800360c4e000d86e680036070a000d88978003601ee000d80768003601d6000d838380036096a000d82528003617ee000d870c800361b5a000d838c800360c96000d8324800360c8e000d832280036118e000d85a780036001a005d8253801760b6e005d857d801760262005d81ad8017608ea005d82df801760046005d81038017615fe005d8645801760e76005d86878017602b6005d802e806661dea019985828066607720199857e806660712019982c680666059a019986cf80666050e0199872d806661c6a0199830581e0a001b06410006c245c001b06730006c1b04001b06370006c18cc001b062f0006c231c001b089f0006c18ac001b06270006c3734001b03850006c44bc001b01e10006c03bc001b00ed0006c1c1c001b04b50006c2fdc001b06490006c00340333047500ccc36a403330e9100ccc008c0333049f00ccc081c03330fe500ccc3bd415fd000d844f800360c82000d848b800360ce6000d8360800360c6e000d8319800360c5e000d8315800360c4e000d86e680036070a000d88978003603c2000d8078800360086000d825d80036094a000d87248003617ee000d8324800360c8a000d800680666139e019987708066619a601998286806660a0601998229806661b6a0199824f80666043e0199839880666033208e28098c1904026309170098c19cc026306c10098c18dc026306330098c18bc026303850098c124c0263112f0098c03c4026300ed0098c010c026307070098c18ac026306270098c129402630e490098c2fdc0263064b0098c1924026306470098c3a3402630afb0098c127c0263035b0098c04c403ab04bb00eac12d403ab089d00eac003403ab09cf00eac3b8403ab0afd00eac334c03ab050300eac114c03ab05c100eac066403ab08e300eac315c03ab03bf00eac0e2403ab0ef500eac2d3403ab0aff00eac388c03ab0f2d071a404c60c820131848b804c60ce601318360804c60c6e01318319804c60c5e013181c2804c6225e01318078804c601de01318021804c60c8a01318288804c60c5601318313804c6094a01318724804c617ee013180ea804c608a601318098807ae127201eb84b5807ae092e01eb84b382c1202630bf70098c1294026306410098c3924026306450098c1444026300430098c245c026306730098c1b04026306370098c18cc0263062f0098c0e140263112f0098c03bc026300f10098c0754026304530098c039c0263062b0098c189c026301eb0098c125c02630a730098c04c40433049b010cc291404330979010cc0d5c04330383010cc2bfc04330337080a406761c32019d8322806760bf2019d83ef80676033a0219836881b4a03d7064700f5c0d6c03d70c5700f5c0e2403d7027d00f5c365c03d705b700f5c1b0403d7063700f5c18cc03d7062f00f5c0e1403d7112f00f5c03b403d700e900f5c191403d7051100f5c1c1c03d7062b00f5c189c03d7064b00f5c0cfc03d7090300f5c259c03d70b0500f5c07ac04330a6d010cc26e4043305c1010cc2d34043303b3010cc388c04331125010cc1ef404330e35010cc16ac04330e5b010cc1e3c04330865010cc3dfc043302fd010cc0e44162101d58324807560c8a01d5827e8075612f601d584e58353a03a7020700e9c192c03a7064900e9c10cc03a70bf700e9c190403a7091700e9c19cc03a701d500e9c124c03a7085d00e9c03bc03a7004300e9c191403a7051100e9c1c1c03a706c100e9c18dc03a7063300e9c18bc03a708c700e9c2cac03a7062b00e9c189c03a704a500e9c392403a704b100e9c36b403a7071900e9c191c03a7047500e9c36a403a7021900e9c3a4403a7097b00e9c07ac03a7049f00e9c23a403a705b500e9c093c03a7021d00e9c129c03a70afb00e9c0d6c03a701d30114c0b34045303970114c2a7c045301870114c063c045306670114c125c045308bb0114c0c7c0f79021d8325808760c92021d842e8087603c2021d8077808760e0e021d86d6808760c8e021d832280876031a021d84fa80876017a0a9e8103c192c040f06490103c10cc040f0bf70103c1904040f09170103c19cc040f01d50103c124c040f085d0103c0784040f00ef0103c03ac040f00430103c1914040f05110103c1c1c040f06c10103c18dc040f06330103c18bc040f08c70103c18ac040f06270103c36b4040f06470103c081c043b0475010ec36a4043b0e91010ec127c043b0219010ec2bf4043b0c67010ec2924043b0b05010ec142c043b050f010ec0e1c043b0a5b010ec125c043b021b010ec129c043b018d010ec1fb4043b00bd05444086e0c8e021b81278086e0b6a021b83258086e0516021b82df8086e0e32021b857d8086e1b3e021b87c183e2204330641010cc245c04330673010cc1b0404330637010cc18cc0433062f010cc231c04330475010cc3a440433049f010cc369c04330da9010cc192c04330649010cc10cc04330bf7010cc075404330493010cc2174043301e1010cc03bc043300e9010cc010c04330391010cc18ac04330627010cc0e1404330647010cc191404330e85010cc2c14043310eb010cc43bc04330faf010cc27dc043303b3010cc129c043303c1010cc063c043305b7010cc2bec04330497010cc0d6c04330e29010cc240c043307bd010cc16ac04330d45010cc3dfc1b5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3d70073c191401cf00830073c3fbc01cf03a10073c3c7401cf0f910073c3fa401cf107f0073c05c401cf09b50073c339c1fc5005d81c98017600f6005d888783c9a00730c63001cc313c00730e4b001cc1b0400730673001cc191400730083001cc144c00730c43001cc192400730d59001cc340400730ba3001cc00e400bb018703bb40036096a000d825d800360c82000d848b800360ce6000d8360800360c6e000d8319800360c5e000d8315800360c4e000d8252800361c92000d85fb80036070a000d86d6800360c92000d8323800360c8a000d838380036113e000d8021800361b9a000d88978003601ce000d80778003601e2000d80798003603c2000d80068017619aa005d84948017619de) (ReplayFast.packedGroup 2 0x39e005200e781eb8039e16e600e7802e8039e0c8a00e782898039e188600e787f78039e074200e7878e8039e0c9200e7869f8039e1d1200e78073803ce1fb200f38630803ce222600f380f9803ce03f200f3847c803ce115a00f38676836ca01cf0e890073c1b0401cf))))
def a15 : List (Nat × Nat) := [(6,0xe203f01c007c030010402200b), (28,0x357871025c12807001c40c003001780a4042011), (46,0x3880c10380184042011), (115,0x3a01abc38810107803040e006101780a403e011), (123,0x2fc04b01520a501d80bc02200b), (152,0x7101f80f9070030015e07c03000b4040011), (206,0x38817009b02000fc07203881a80d005002700f807003001700b4044016), (233,0x7101f80e004f82000f806001700b0040011), (269,0x7101f80f9064830015e0ad04f8264128011), (270,0x1c404001e40e204101800a4040008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9781e78025e1fde0097815d8025e07a6009781dd8025e0f32009781ea8025e1e3a009783228025e18c2009781eb8025e13a6009782bc8025e1b5a009783248025e1262009784568025e000a0097802d8025e13d2009784058025e012e06b080b8c225402e301f505c0404ee1e3a013b8322804ee0a26013b80c6804ee10d6013b8725804ee0c8e013b82bc804ee2062013b805e804ee02a2013b8630804ee13a6013b81cc804ee1fde013b81d0804ee0c92013b8014804ee09fa013b84c0804ee0c5e013b8079804ee0c66013b831c804ee0c6e013b831a804ee0c62013b8013804ee03e2013b877783e8201e706450079c191c01e705790079c3c7401e705130079c40c401e700b90079c063401e703cf0079c3fbc01e703a10079c192401e711330079c34f401e70d490079c3b8c13d1002980c6800a60af200298322800a60a260029870c800a61b5a00298324800a613f6002983fc800a609ca002980fa800a61f3a0029844781aa2004f0fef0013c1924004f050b0013c3bf4004f11310013c443c10f9000586eb80016028a0005809d800160766000587f7800160c86000586f08001606e6000581e98001607ae000581cc8001607420005878e800160c8e000583228001600520005838180016000a0027831c8009e00f60027831a8009e0c620027802e8009e03e2002780f98009e03ea002780fc8009e13e600278013803ce01e601718880805c620220171877e844c201e70dd70079c3c7401e706450079c318401e70fef0079c190c01e70de10079c0f5c01e709d30079c15e401e702bb0079c0e8401e706490079c03cc02e3013d00b8c260402e30f0500b8c18bc02e3113100b8c3aac0c65013d827e81cba01e7007b0079c36b401e701510079c408401e70fef0079c0bbc01e702bb0079c192401e700f3009ec1224027b040b009ec0ab4027b10ff009ec11dc027b0ca5009ec015c196100f38728803ce0d5200f38382803ce1d5a00f38360803ce130200f3831b803ce0c66062e802ec054400bb007b002ec3c7400bb0645002ec318400bb03d7002ec274c00bb0579002ec3fbc00bb03a1002ec36b400bb0649002ec3e7400bb0fa1002ec3c0c00bb06d7002ec1cac00bb08e5002ec18dc00bb01e7002ec18cc00bb062f002ec18ac00bb0627002ec44c400bb1101002ec394400bb0705002ec25a400bb0fff002ec28ac00bb0c91002ec3e64130100298322800a61e3a002981eb800a613a6002987f7800a6057600298289800a6074200298324800a616e60029802e800a6031a002980bf800a610d600298725800a613360029864d800a6038200298101800a611260f8e8002c0e64000b0fef0002c0bbc000b03d30002c3c74000b085b0002c039c000b06370002c1914000b0c610002c3e04000b000500144039e0c8e00e782d88039e1fde00e783198039e118a00e783178039e0c5600e783138039e15fa00e787848039e160a00e783a28039e18d600e788858039e1b0600e781178039e04c600e7865581dd200530f1d0014c191400530c610014c0f5c005309d30014c15e400530fef0014c0e84005306490014c191c005306c10014c22b400530fa10014c080c005301f50014c07dc005309f30014c00a401cf100f0073c2bf401cf11310073c2c1401cf0b5d0073c2e9401cf038906d0400a6123600298360800a60e060029831c800a60c6a00298318800a60732002981d0800a61e0a0029877e800a6139a0029877f800a60e0a0029864d83942000b03850002c1914000b0f1d0002c0f5c000b09d30002c15e4000b0fef0002c0bbc000b02bb0002c144c000b03990002c0e84000b0dad0002c1924000b039f0002c310c000b00830002c0014005307950014c04cc0053018d0014c3eac005300f30014c44240053086b0014c189c005301950014c18ac0053062f0014c18cc005306370014c3e84005301f50014c07e400530e2d0014c31f4005309e507304009e073e002781cc8009e1fde0027815d8009e070a002783ca8009e1bae002780a28009e0276002781d98009e0c8a0027878e8009e07ae002784e98009e0af2002782898009e0742002783248009e00f6002780a88009e00ba00278013800a613b60029847c800a60c6e00298319800a60c5e00298315800a60c4e00298898800a61fd600298036821f2004f06490013c3c74004f0fef0013c0e84004f06450013c144c004f03d70013c0aec004f0dd70013c274c004f01510013c0174004f07030013c18e4004f06350013c18c4004f062d0013c18a4004f007b0013c310c004f00830013c2794004f06430013c3784004f05790013c0f4c004f02ef0013c191c004f05b10013c36b4004f064b0013c142c004f03870013c13c4004f00270014c1f64005300cf0014c2034005301f50014c404400530dcb0014c053c0053037d0014c1d6417d10027878e8009e0c8a002786308009e13a6002782bc8009e0106002786218009e1fde002781d08009e0c9200278013800a6005200e788988039e0c4e00e783158039e0c5e00e783198039e0c6e00e7848d8039e115a00e787d08039e13d200e780fa8039e013200e785158398200bb0b73002ec06341f71000581cc80016073e000581c28001616f2000585b180016159e0005879380016000a005d8313801760c56005d8317801760c66005d831b801761dd200e68002c3c9c000b00290002c0e64000b039f0002c0e14000b0b790002c2d8c000b005d0002c0eec000b06450002c020c000b05130002c310c000b0fef0002c0e84000b00f30002c0014027b0cd7009ec011c027b0c97009ec3e64027b0171009ec372c027b0f11009ec04f4030f0ae500c3c3504152901718322805c6008e01718041805c6192601718002805c6115e0171852e805c600d60fec8079c2bf401e706470079c16c401e70fef0079c192c01e70b050079c3c5c01e7058d0079c3c2401e7093f0079c08fc01e70edb0079c0a7c01e7029d0079c2f3401e708a30079c25fc01e702530079c38dc01e707b50079c161c1dd5) (ReplayFast.packedGroup 3 0x5d804b801761f3a005d8781801761dde005d8447801760d52005d80688017600ba00b98351802e60d4200b9825e802e6098200b98359802e60d6200b983bb802e60126080a804bc3fbc012f03a1004bc0f5c012f0645004bc3c74012f09d3004bc3184012f03cf004bc0aec012f03d3004bc0eec012f0799004bc3784012f0513004bc0634012f0fe1004bc21ac012f0647004bc15e4012f1031004bc02f4012f0dad004bc0544012f0171004bc00a4012f04ff004bc13f4012f050b004bc04ec012f00b9004bc2b04012f0d51004bc1924012f01f1004bc07e4012f0c63004bc2d84012f06a3004bc025c02ff063700bfc18cc02ff062f00bfc18ac02ff062700bfc44c402ff110f043e4025e02a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2981e7800a60576002981e9800a60776002983cc800a61bc2002981ea800a61e3a0029842d800a60c8a00298630800a607ae002984e9800a60af200298289800a60742002986d6800a60c9600298324800a60c8e002980c6800a6206200298435800a61aa2002987f0800a6017a00298725800a602e200298014801760a16005d827e8017609fe) (ReplayFast.packedGroup 0 0x2980a8800a61fde))))
def a16 : List (Nat × Nat) := [(2,0xed61c408083040fc07d0308164052011), (19,0x18d838811c06082a00c205c017009403a018), (20,0x38810106081f40f207103080a403a018), (115,0x1a183880fc07003601820a80500120038018), (121,0x1ac43880c104001f40f2071032018405201d), (158,0x4001f40e806b01d80c005a029)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc781028031e1e3a00c7835d8031e0d0e00c780658031e019e00c784058031e018600c7836b8031e11ba00c7805c8031e072a00c781c08031e09ce00c781e28031e0c5a00c7831a8031e0c7200c783818031e122e00c783218031e164e00c786b48031e0c4e00c785d68031e0b7e00c783a38031e0e9200c781458031e074200c7833e8031e0eee00c783858031e113200c782658031e09ae00c7834682072005301510014c036c005300770014c00a4018d00db83248036e0c8a00db806d8039e10de00e780f28039e042a00e781028039e171e00e780be83192005303930014c085c00530e190014c36b4005306470014c191400530f950014c2ac4005309a70014c18e4005306350014c02e40053002905674031e221e00c781c98031e0af200c7810b8031e0c8a00c782898031e1c3200c786d68031e018e00e7805c8039e0c6a00e7831c8039e134e00e782808039e0d0e00e7834284412018f0e190063c36b4018f06470063c1914018f0fef0063c2b3c018f0b630063c44c4018f06270063c18ac018f03a10063c18bc018f06330063c18dc018f0b730063c2ac4018f06c10063c246c018f0e510382402e6221e00b9803e802e6071e00b98323802e60cee00b98315802e60c4e00b9857f802e616560d68804bc15e4012f0217004bc191c012f0645004bc0514012f0077004bc3ea4012f0cbf004bc2294012f01d7004bc02fc1981004b82bc8012e042e004b870c8012e1b5a004b83238012e0c8a004b80258025e2262009780a28025e00ee0b7e802ec085c00bb0649002ec3e7400bb0f1d002ec191400bb0c61002ec274c00bb0579002ec0f4c00bb0513002ec0e6400bb064b002ec16f400bb06db002ec3fbc00bb089f002ec386400bb0dad002ec191c00bb102f002ec1c5400bb0edf002ec330400bb018b002ec239400bb005d004bc0544012f0f03004bc0014012f072b004bc032c012f01e7004bc35fc012f0615004bc392c012f090d004bc1c14012f08ad004bc0e4c012f0c45004bc1974012f0637004bc3784012f1139004bc18cc012f0057004bc18bc012f04e7004bc4084012f098b004bc031c0185005d878e801760c8a005d810b8017613a6005d828980176205e005d8882801760c72005d831a801760c62005d8316801760c52005d85c6801760766005d82bc801761982005d876f801760c92005d87ce8017610b6005d8630801760776005d81e9801760732005d87f7801760742005d8325801760b7a005d836d80176113e005d83238017600ba0097830a8025e140e009785f68025e1fce009783138025e0c56009783178025e0c660097831b8025e2206009784568025e0cf6009785048025e16e60097880d8025e1a6a0097889c8025e17a200978651819f200bb0fef002ec0aec00bb02ef002ec2dcc00bb00e7002ec22b40c6d0057810b8015e0c92005787ce8015e1b5a005780a88015e1e06005783958015e03ce06a88025c1914009706470025c192400970cc90025c015c0097110f0025c2d74009703910025c05440097038f0025c0eec009703d30025c144c00970fef0025c0e8400970f1d0025c386400970dad0025c192c009701f10025c07cc009701f50025c07ec009706e50025c31fc00970a4b0025c40840097087d0025c22c4009704c70025c142c0097050f0025c0e1c0097004b002ec311400bb0dd7002ec274c00bb09f3002ec378400bb005d004bc281c012f0eb3004bc025c01730ba5005cc3bb4017309d5005cc3314017306e9005cc20ec01730bd1005cc157c01730575005cc188c01730ee7005cc030c01730af9005cc32c41e01009783228025e0a26009787f78025e07420097878e8025e0c8e009782d88025e07120097805f8025e0176009785c68025e0fe2009781d98025e06fa07648025c443c009706490025c0544009701f10025c21f40097050f0025c142c00970a4b0025c131c009700570025c2d74009706450025c07cc009708b10025c36b4009710210025c31fc009706e50025c07f4009701f50025c144c009706470025c025c009700bb0025c012c01730889005cc1fc4017300b900b8c002c02e304d700b8c136c02e306b300b8c23dc02e3061900b8c15dc0d2500b98374802e617a200b98311802e6160600b984f4802e61f6e00b9847b802e609f200b9801b844d2012f110f004bc2d74012f0645004bc22c4012f0649004bc2e94012f0eed004bc2754012f0b03004bc3314012f06e9004bc188c17a1005d87f7801760742005d878e801760c8e005d8322801760052005d84f9800161fde0005815d8001613620005831c800160c6a000583188001616e6000581e78001607a6000581dd800160f32000581ea800161e3a0005842d800160c8a000586308001607ae000584e9800160af200058177800160a26000586d6800160c920005802e8001603fa0005805c8001615a60005804b800161fee00058728800160aee0005848d800161fbe00058205800160c6e00058002805c621fe01718319805c6142a01718652805c60c5e01718158805c61d52017185ae805c600ae017184c381862017301fd005cc3fbc017303a1005cc36b401730649005cc079c0173013d005cc04ec017300b900b8c22b402e3063700b8c18cc02e3062f00b8c18ac02e3098100b8c189c02e3009900b8c44c402e30057030c404ee1fde013b85ae804ee1886013b8782844c201730fef005cc192401730f29005cc27a401731131005cc02641e09009780a88025e1fde009781778025e0576009781eb8025e0c92009783228025e14a2009783828025e0d82009784728025e0c6e009781da8025e03d2009783198025e0c5e009783158025e0c4e009788988025e160a009781c88025e16ba009788878025e131a009785d28025e1b0a009781c383b6200bb0151002ec0f3c00bb0fef002ec0aec00bb03d3002ec0eec00bb0799002ec0f5400bb0f1d002ec191400bb0c61002ec0f5c00bb0dad002ec192400bb0f9d002ec3c0c00bb072b002ec239400bb01e7002ec39440e09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5790002c36b4000b06490002c192c000b00990002c0344000b080d0002c0814000b09d30002c00a4000b055f0002c07e4000b05130002c3864000b06850002c1404000b01f10002c039c000b0c630002c0e7c000b04fd0002c0334000b00c90002c0e34000b00db0002c443c000b00770002c01ec000b03930002c0f3c000b03bb0002c0f4c000b03990002c2b3c000b0b7d0002c44c4000b0df50002c0014018f0e510063c1c2c018f03b10063c0e0c018f0d650063c3c94220d009980a8802660af20099810b802660c8a00998289802661c32009986d6802660c9200998063802660052009982ac8026603ce009984068026603e2009980fe802660d0a009980738026618860099804c8186201cf00770073c054401cf03990073c039c028b063900a2c18d4028b063100a2c009c017100e7827e8039e02a200e7806d8039e072600e7810b8039e073200e783818039e122e00e783218039e164e00e7807380516159e0145807982c3a01cf110f0073c01dc01cf007b0073c01f401cf03930073c0e3c01cf06470073c237401cf0f2b0073c35a401cf062d0073c3a0401cf0bad0073c18a401cf0ea70073c39a4085100c780a88031e01b600c788878031e00f600c7803e8031e071e00c782bc8031e042e00c783228031e0a2600c781cc8031e1c3200c786d68031e0c9600c783248031e0c8e00c782ae8031e010e00c780c48031e039200c784e98031e19e200c780eb8031e03b600c780ee8031e03be) (ReplayFast.packedGroup 0 0x2c1914000b02170002c0544000b))))
def a17 : List (Nat × Nat) := [(2,0x1c406081f40f2061014808403a014), (20,0x38807d03c81a80cc061014808403a014), (37,0xba01c40be83040fa07903080a403a014), (43,0xe205f00fa07903301900c205602a008803a012), (46,0xe205f018207d03c81d80c2029), (75,0x1c403e81e40c203800e8068032014), (76,0x1c403e81e40c20290108074034014), (92,0xcbc1c4060018404201d), (109,0x7100fe07d03c81840b8021), (115,0x71023807d03c81900c202e014809404201d), (157,0xc6c1c406080fc058018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298810800a6104e00298411800a6150e00298102800a613a600298630800a61f2600298435800a61fc200298014801b60d2a006d8315801b6187a006d8358801b60c4e006d87b7801b61d320b04801bc15e4006f0e19001bc36b4006f064b001bc1924006f0685001bc1a04006f0f03001bc0344197d00358013800d60742003587f7800d61f2a00358002800d6042e00358325800d60c9200358322800d60a260035804c800d610ba0035827e800d6006a003781f9800de07da0037874880fc2006b0027001ac023c006b0501001ac0014006b0dd9001ac085c006b0645001ac144c006b0035001bc075c006f01f1001bc274c006f0c61001bc3f8400ad00358013800d61f2a003581d0800d61fde00358002800d6042e00358325800d60c9200358322800d60a260035804c800d610ba0035827e800d602aa00358047800d6119a00358319800d60c6e0035846e800d60af2003584ed800d61f52003584ca800d602a2003581c7800d6073200358323800d6197e0035843e800d6150e00358068800d6040a00358678800d618c20035842d800d61fc200358560800d6017e00358483800d6115a0035834b800d607660035831c800d6122e003585b9800d60fd20035831a800d60cae00358321800d61b7a003581c2800d6206a0035833b800d615fe0035861e800d60b6a00358127800d6069a003584ad8301a004f00050013c085c004f064b0013c1924004f06450013c144c004f00990013c2174004f0dd90013c15e4004f09db0013c3ea4004f01510013c3864004f0dad0013c01b4004f01f10013c07bc004f01f50013c0814004f06850013c4084004f08270013c208c004f0c350013c3184004f085b0013c3e4c004f04fd0013c13fc004f00350013c009c006f08cd001bc18cc006f0637001bc00dc00ef018d003bc354400ef0fe1003bc21ac00ef08ad003bc1a5400ef0fb90358400de11ba0037827f800de09fa003781ca800de0c92003780a8800de10fa003786d6800de104e00378810800de132a0037801b801de00ee00a98313802a61b7a00a98315802a6136200a9833b802a60c720634803bc208c00ef0381003bc32fc00ef038d003bc192400ef0151003bc21f400ef0dad003bc209c00ef1021003bc265400ef038f003bc0eec00ef0b05003bc2be400ef0aff003bc3a6400ef0623003bc2c2400ef0bd1003bc291c00ef06e9003bc01dc0153004b0054c0494123100778323801de165600778740801de00ee00a98123802a617b600a9823c802a612e6047a8025c124400970e91023e400de11ba00378316800de09fe0037827e800de073200378234800de080600378213800de175a00378236800de08b20037874c800de15f20037883e800de161200378311800de08ce003785e8800de126e00378092800de12f607d48013c00d4004f02170013c1914004f05130013c0014004f0fa90013c15e4004f0dad0013c3864004f006d0013c1a14004f02050013c3e4c004f01f10013c191c004f0ab10013c0544004f03990013c012c004f06270013c18ac004f062f0013c18cc004f06370013c009c006f0631001bc18d4006f0639001bc1c0c006f00f3001bc1ccc006f0f0d001bc3ba4175900358324800d60c9600358002800d600da003580f8800d6197e00358066800d60192003582bc800d61b5a00358322800d60a260035870c800d60d0a0035827f800d609fa0035810b800d61f5200358102800d61f260035842d800d618c2003580a8800d610fa00358411800d6104e00358810800d603f2003580fa800d61bb2003584ed800d6186e003584ca800d6010600358385800d611320035801a800de015200378396800de006e00c783478031e103e06028054c192c015306490054c07c401530cbf0054c0324015306450054c081401530c610054c05440153087d0054c208c01530dad0054c209c015310210054c07ec01530dd90054c085c015305790054c276c01530c370054c265401530e190054c025c015304cf0054c030c015305750054c0744015309e10054c1ff40153081f0054c05dc015306990054c1ac401531043043f4025e0d1a081c801ac1ddc006b0873001ac00d42269006d870c801b60c8e006d8322801b61b5a006d810b801b61562006d8002801b60c96006d8324801b60a26006d804c801b610ba006d86ec801b60af2006d84ed801b602a2006d8781801b60e56006d836b801b601a2006d80f3801b6012e006d865f801b600da00a98049802a603ae00a98340802a6186a00a98630802a609fa00a986bf802a6175600a9831b802a60c6600a98317802a6119a00a98315802a61fde00a98313802a611a600a984c0802a6226200a98754802a61fd60b08804cc15e401330217004cc386401330dad004cc03ac013301ff004cc2a1c0d0500778466801de0c660077831b801de095e00778325801de0c8e0077802d801de12b2007783d1801de080e00778202801de080600778378801de056e00778436801de17f60770802dc38e400b70337002dc22ac00b70643048b400a60af20029810b800a60c8a00298289800a61c32002986d6800a601520029833b800a60c6a0029831c800a61b7e00298406800a6040a00298342800a618c200298047800a61fc209068002c0544000b038f0002c15e4000b02170002c1914000b05130002c0e64000b0e190002c36b4000b064b0002c1924000b06470002c0e4c000b007d0002c01ec000b00770002c443c000b00db0002c0264000b038d0002c0324000b005b0002c0344000b00cd0002c2034000b01f10002c07e4000b02050002c1a14000b09d30002c3184000b085b0002c1404000b00e70002c00a4000b00830002c318c000b00050063c2374018f00b90063c18b4018f06350063c236c018f06390063c1c0c018f09070063c26c4018f09170063c0ec4018f0fe10063c190c018f008f0063c2c9c018f070b0063c2264018f0d690063c0e0c018f08d90063c2eb4018f030b0063c3954018f03fd0063c0f7c018f02b70063c08d40ec5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x27849d8009e0b6a002780c58009e13e6002784698009e0cbe002785608009e0742002786398009e07660027812983e2a000b05790002c085c000b06450002c144c000b0dad0002c192c000b06490002c0014004f09db0013c0264004f085d0013c009c005303a10014c3fbc005308cd0014c18cc005306370014c00dc005305010014c023c00530029001ac075c006b01f1001ac274c006b0c61001ac3f84006b0f03001ac35fc115900298013800a60c8a00298289800a6000a0029801b800a6006a00298055800a6073e00298047800a609fe0029827e800a60a02002981d0800a61fde002987ca800a6042e002982bc800a60c92002984ed800a61f52002980a8800a6071e002981cc800a61b5a) (ReplayFast.packedGroup 2 0x27831c8009e0c6a002786d68009e0e56002787258009e0af20027836b8009e0c8a002784e98009e0a26002783258009e0c92002783238009e119a0027833b8009e0c660027832b8009e0c560027831b8009e0c4e002784568009e160a002784ce8009e1afe002785b98009e0e6a))))
def a18 : List (Nat × Nat) := [(2,0x7100fa07903080a403a014), (19,0x1ac038817c0bc04a018009404001f40f607902e01680ac0540240100052018), (37,0xe203381800ad038013808002e), (45,0x1b0c1be0cf04f81f80b4056), (75,0x4e0110078024010007802800c004), (76,0x1c40a081f40f206101c008003a014)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d80ed801b60c96006d8324801b6019e006d8068801b60196006d82bc801b60a26006d8036801de1afe007780c4801de13e200778772801de0ff60077804f801de0d660077889a801de026a00778440801de020e08148036c062c00db01a50036c1fec00db08150036c04d40d65000f83228003e004e000f80e58003e0c96000f83248003e1b5a000f87818003e0196000f800c8003e03b2000f80688003e1bc6000f809b8003e03be000f80f18003e03b6000f82bc8003e02a2000f810b8003e0dae000f84378003e000a000f82758003e0a16000f81c78003e0a26000f870c8003e0c8e000f8007801b60726006d803e801b600f6006d805c801b611ba006d831a801b60c5a006d831c801b60c52006d8381801b6122e006d8321801b6164e006d86b4801b600da007785c0801de034a007780d3801de13620077846b801de006e0077833d801de010600778526801de0186007781d0801de0a9a00778639801de1002007782bf801de02460077846c801de17f2007786f483a9a00db000f0036c0e3c00db06470036c192400db01510036c21bc00db00b90036c18d400db06390036c1c0c00db09170036c190c00db0b270036c35a400db06270036c268400db007d0036c237400db062d0036c18a400db00050036c018c00db01910036c191400db00270036c072c00db01370036c006400db01df0036c078c00db01db0036c36b400db0f030036c079c00db064b0036c033c00db00d10036c032c00db05790036c085c00db06d70036c3e7400db04f10036c142c00db04e50036c144c00db0d7f0036c021c00db0a690036c27c400db0dc50036c1fec00db04cb0036c153400db0f950036c29fc00db08010036c26c400db01230036c04a400db08d90036c00f400db067d0036c289400db009f0036c1adc00db01a90036c1a4400db06b50440400f60726003d883e800f617de0ea68007c1914001f00270007c072c001f064b0007c1924001f0dad0007c3c0c001f00cb0007c0064001f01d90007c0344001f0de30007c077c001f01e30007c0784001f05790007c0544001f02170007c1b5c001f00290007c0014001f04f10007c13ac001f04e50007c144c001f0e190007c2af4001f00df0007c20b4001f09ef0007c2d4c001f012f0007c030c001f0a690007c13dc001f00830007c0214001f00370007c069c001f000f0699400de11ba00378795800de006a0037831a800de0c72003784d8800de1b7a0037857f800de1d320b08801ac19dc006b108705094009e0032002780f18009e03b6002780f08009e042e002786d68009e02a2002783958009e1c96002783248009e1e06002780f38009e0c96002780688009e0196002781e88009e0af20027836b8009e10de002787ce8009e0052002780028009e09e2002782798009e09d6002782858009e09ca002783228009e0a26002783238009e120e0027834a8009e0d260027834d8009e0c720027831a8009e01720027855e8009e01be002784668009e0cee002783198009e0c560027831b8009e0c4e002784568009e0e66002785048009e122e0027857c8009e0c86002783118009e164e002785e88009e004e003581d6800d60282003580c8800d616a6003584f0800d60ffa0035856c800d60cba003581dc800d6075e00358085800d6025e00358337800d61e5e0035832f800d61426003581a5800d6058e003581af800d606ba0035851b800d6154600358463800d605fe00358512800d61c6a003581de81ada004f07330013c18ac004f01dd0013c076c004f0dad0013c1cac004f0e4b0013c192c004f06490013c033c004f00cb0013c15e4004f06d70013c1914004f05130013c0e64004f0027001ac2674006b0d7f001ac1cd4006b093b001ac1974006b018b001ac234c006b0e91001ac231c006b098b001ac2a14006b07fb001ac1ac4006b04bb03594009e0af2002783228009e010e002780c48009e0392002785348009e13e2002786718009e09960027801e81aca00330649000cc36b400330f03000cc079c0033064b000cc0344003300cb000cc15e400330151000cc085c003306d7000cc1cac00330f9d000cc00a400330005000cc13c4003304f3000cc13ac00330387000cc142c003304e5000cc191400330513000cc0e64003309d3000cc31840033085b000cc3b7400330695000cc1a4c0033069b000cc18e400330635000cc02e400330abd000cc009c003300df000cc03bc00330035000cc015c00330d7f000cc12fc003304f7000cc3e8400330637000cc18cc0033062f000cc316c003307f1000cc376c003306b3000cc32c400330019035b400d60c8a00358289800d60c8e003580c5800d6195a00358620800d6034a003580d3800d601660035805e800d60d62003583fd800d6097606b28013c18e4004f06350013c1914004f09d30013c36b4004f072b0013c392c004f064b0013c1924004f00cf0013c032c004f03d10013c15e4004f06d70013c21bc004f05130013c191c004f0027001ac2334006b0677001ac0254006b00a5001ac18cc006b062b001ac18dc006b0627001ac22b4006b0b05001ac2824006b0917001ac2674006b0d7f001ac2dcc006b0735001ac2be4006b0643001ac0ef4006b0c41001ac234c006b0623001ac2c9c006b0e45001ac0f34006b00bf001ac3a44006b0bd1001ac1e0c006b08c7001ac2a14006b03b9001ac284c006b08ed001ac3a6415fd00298002800a609e600298275800a6070e002980a8800a6042e00298322800a60a26002986d6800a60c9600298324800a6012600298075800a603ae002980f8800a618c20029842d800a61f3a00298781800a61dba00298065800a60c720029831a800a600520035805c800d601be00268014c192400530dad0014c07c400530f030014c079c005301510014c21bc005302170014c1cac00530f9d0014c1914005301d70014c3184005309d30014c024c005300050014c13cc005304e50014c191c00530fef0014c0e84005309f30014c015c0053090d0014c37840c85) (ReplayFast.packedGroup 4 0x5001ec018c007b007b001ec003c007b0645001ec009c007b01cb001ec192c007b0dad001ec3c0c007b00cb001ec0064007b01d9001ec0344007b0de3001ec04dc007b01df001ec078c007b01db001ec085c007b072b001ec392c007b00cf001ec15e4007b06d7001ec13c4007b04eb001ec142c007b04e5001ec144c007b09b1001ec00dc007b003d0028c1cd400a308d90028c021c00a301890028c29a400a30dc50028c29fc00a301670028c1fec00a300510036c200400db11350036c044400db010f0440400be071e002f8323800be0c92002f80a8800be10de002f805c800be0c6a002f831c800be0e06002f848b800be0c86002f8593800be1ad2002f84d0800be00fa002f846e800be000a002f8031800be00f6002f8007800be0c8a002f8013800be0396002f809b800be0032002f80ef800be03ba002f80f1800be03b6002f810b800be1b5a002f8395800be1c96002f8325800be1e06002f8067800be01a2002f8065800be0af2002f836b800be1f3a002f8278800be09e6002f8275800be0a16002f8272800be0a26002f81cc800be1c32002f81cf800be0106002f86d1800be0186002f8028800be0a9a002f8400800be00da002f803b800be0316002f83fd800be226a002f80178023e0fc6008f80878220200ef01df003bc191400ef01cb003bc192c00ef0649003bc032c00ef0513003bc386400ef0083003bc030c00ef054d003bc35fc00ef0b1f003bc06241b8d006d8322801b60106))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1510017c21bc005f00b90017c18d4005f06390017c1c0c005f09170017c190c005f0b270017c35a4005f06270017c00bc007b067d001ec2684007b062d001ec18a4007b) (ReplayFast.packedGroup 0 0x17c01f4005f08dd0017c0e3c005f06470017c1924005f))))
def a19 : List (Nat × Nat) := [(7,0x1c40be03000fa079030812405201d), (12,0x1c40be05e018007d03c818405201d), (19,0x1c40be03000fa079030815805201d), (20,0x71023a07d03c818405201d), (23,0x38817c06001f40f207003080a404201d), (26,0x19783880c002000b8058010), (27,0x1c406001c008002e0160078030010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x111f003ac09cc00eb03db003ac41e400eb0ba1003ac01d4010f00e10043c0ea4010f0e930813401d60c9e00758188801d607b600758139801d620f2007585d0801d60bc2007582ef801d60bba00758182801d6061a00758184801d6207200758360801d6128600758187801d61d9a00758608801d60c620075888f801d60b1a007580ff801d600ea008787298021e1912008781d48021e179a008787688021e1d2a0087812b8021e0ba2008783c58021e0f56008784258021e076e008781cf8021e05d6008783cd8021e1552008788488021e1362008786298021e14160087850b8021e18420087843782cca00eb01c3003ac193c00eb0311003ac2e8400eb03bd003ac0c3c00eb030d003ac0c2400eb1039003ac1b0400eb10e3003ac304400eb0631003ac447c00eb03af003ac18b400eb1027003ac01d4010f062b0043c18bc010f0b4b0043c1c0c010f09a30043c26c4010f09170043c1b3c010f06410043c280c010f0d1904cd401d60386007580c2801d601e200758077801d60c9e00758188801d61742007581de801d6061e00758186801d606120075881c801d60d8200758871801d6182200758318801d6223e007581d7801d607b200758313801d611a200758469801d615fe00758043801d6010a0075841b801d61062007583ee801d60ade007580c7801d60356007585d1801d6125e0075803a82b82010f064f0043c0c3c010f03110043c0c34010f03090043c40e4010f06c10043c438c010f09430043c0ebc010f03d90043c26c4010f0b730043c3d94010f0a0b0043c401c010f0a2f0043c01d4010f0a8b0043c313416710085827e802160342008580d18021618ee008584d28123a0107058d0041c09cc010703db0041c3b3c01070d2f0041c41e40107064f0041c413c1d91007d82d0801f60b46007d8844801f60b1a007d8139801f600fa0083872f8020e1d96008383cf8020e173a008383568020e0b16008383888020e0586076c803ec163400fb0273003ec217c00fb061d003ec2f3400fb0225003ec16240ef5007b81d1801ee0b42007b82d1801ee173e007b8327801ee07b6007b8766801ee07b2007b817d801ee2112007b8845801ee0c9a007b8183801ee0622007b81d7801ee0b1a007b8563801ee0d82007b817c801ee0c22007b8309801ee1aaa007b83b0801ee0ef6007b87a6801ee0eb2007b8765801ee1da2007b81c4801ee0bb2007b8732801ee0766007b872f801ee223e007b82c4801ee04b6007b830e801ee0f5e007b8831801ee0646007b8871801ee00da007b8070801ee01ea007b80c2801ee0386007b803d801f60c4e007d8468801f615fe007d803a801f6189e007d8339801f621a6007d8696801f60df6007d872582a5a00f7062b003dc19f400f7062f003dc410400f70b4b003dc34a400f70aff003dc25f400f70f3505c3401de0c5a0077845e801de11a60077833f801de0cfa007780418030200db05230036c149c00db04730036c17dc08e1006383088018e0c26006387528018e1d82006384be8018e0c4e006385668018e0c5e062a802ec3afc00bb0c11002ec0ba400bb02e3002ec425400bb0d1b002ec189c00bb00e1002ec146c1609005383ee8014e032607e08028c065c00a3011f0685400c600620d2a8020c36b40083064b0020c365c0083076b0020c37bc0083039b06dd400fe062a003f819c82dba007b0647001ec1914007b00bf001ec02ec007b00530671400de188600378383800de006a0037846e800de0c6a003786de800de136206388017c22b4005f0a090017c2d84005f069f0017c38cc005f04df064a400a60c5600298463800a61d2208d28013c020c0bfd002586c3800960c5a002587df800960c52111c8007c3a6c001f035903b44002e0726000b888783c9a000b00290002c0014001704f30005c13ac001704e50005c0544001705790005c085c00170dad0005c192c001706490005c191c001706450005c3e7400170f030005c1cac0017086f0005c1b5c001700cb0005c0344001700cf0005c079c0017000b0007c3fbc001f0f1d0007c0174001f03a10007c274c001f0c610007c3b74001f00bd0007c02fc001f069d0007c18e4001f06350007c18c4001f000f0012c156c004b09f30012c0694004b01a70012c0254004b00a50012c0064004b0b810012c23d4004b0f0508984006609e600198272800660d2a00198278800660c9200198887800661496001987768006613aa0019841d80066004a06b08007c1914001f000b0007c3c74001f0c610007c085c001f09d30007c3fbc001f06490007c36b4001f0f030007c079c001f01510007c21bc001f072b0007c3e74001f00050007c13cc001f04e50007c015c001f090d0007c37840c85000b83248002e1b5a000b87818002e03ce000b83258002e01a2000b80658002e0af2000b80a88002e042e000b836b8002e0e56000b80148002e000a000b82788002e09d6000b82858002e09ca000b83228002e0a26000b870c8002e0032000b80f08002e03b2000b80ed8002e03c6000b80ef8002e004e000b809b8002e1bc6000b80e58002e001e000b80178002e157a000b806f8002e105a000b84f78002e15b2000b80858002e0186000b85348002e09ee000b80418002e010a000b801e8002e006e000b8005800fe007e0041835c80106008207f2801bc00dc00a308150028c069c0d49003d8322800f60032003d80ef800f6004e003d80e5800f60c96003d8324800f61b5a003d8781800f60196003d8289800f61c32003d80f1800f6042e003d8017800f613de003d8061800f6010a003d827b800f60af2003d8534800f602a2003d8416800f6001e003d80ed800f603ce003d8395800f6000a003d8278800f609d6003d8285800f6031a003d87ca800f61702003d8099800f60fe6003d835081aca005f00190017c076c005f02170017c36b4005f01510017c1cac005f0e4b0017c0014005f050b0017c1924005f06450017c02e4005f06350017c18e4005f07030017c00bc007b0f95001ec404c1339) (ReplayFast.packedGroup 3 0x19f0052c22f4014b0cd102374027e061a009f81848027e2072009f83608027e0622009f81878027e075e009f86278027e0ce6009f88698027e0df6009f87258027e1706009f836781f72012b025705c44024e04e6009381ed8024e0e7e009388268024e1da6009382e28193a011f00830047c169c011f03a70047c172c011f05c50047c1704011f05c90047c193c011f03090047c0c34011f00870047c01d40c99008782c68021e04e6008781ed8021e07b2008782e68021e0bae0087817c8021e0ba60087860e8021e0e46008781128021e0496008784248021e179a0087812b81eaa00eb064f003ac0c3c00eb0311003ac0c3400eb0309003ac40e400eb06c1003ac438c00eb0c11003ac18c400eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x519005dc13f4017700e1005dc03c4017701c3005dc08340177009f005dc02cc01770a8d005dc272c017700a5005dc3464017706410498402ce0d8200b384a1802ce16e600b38505802ce142e00b3848d802ce12a200b3872581972015709af0055c2b8c015709b10055c18ac01570acd0317402a616ae00a985e081e82014b07dd0052c0684014b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc0d005dc18c40177062d005dc02ac0177030f005dc40e4017706c1005dc438c017703af005dc2b3401771007005dc18bc017708cb005dc18ac017708d1005dc234c0177) (ReplayFast.packedGroup 0 0x5dc0ef401770309005dc0c440177030d005dc21140177))))))
def a20 : List (Nat × Nat) := [(2,0x7102f807d03c818405201d), (5,0x3880c1038018404201c), (7,0x3fc1e20ec074034019a0b0), (12,0x1c408f04700e406102e01680ac04c01f00b004401f00e806802c015), (18,0xc6c1c40308104062021), (19,0x9701b807c03701800bc054029), (20,0x6340e203c405c02c), (23,0xd5e1c409d04780e406d03301900b405602a00f804001f00c804800c004), (24,0x5d2060828409e02f011004801e004), (27,0x17443880c003800fc058010), (30,0x38808003c81d00d0029012006402e015), (31,0x3f41e20ee07383341920b0), (32,0x17e8ba21c409603b817c0b0057829809a030), (40,0xb801e40e206e035813c09a030), (41,0x5c00f207103701b00a0030), (46,0x5001fe0c005f82b013e098040010407c030), (49,0x2e907141ca0e004f0240082021), (54,0x7141f80cc06402b008203d), (58,0x7141f80f406a03441800ba05c02d81600ac0540274132091042013c08203c), (59,0x18d826c0b605702b015003e01c00c8058016), (61,0x7141ca0e006002cc1600a805002781320910440104060021), (62,0x1dc0b305802bc13c09d04c824411c084), (65,0x38a0d105e02e01640b004e8264122084), (66,0xd5e12807e033016c071036810405a029), (67,0x7141aa0d106603201700b604e8264122084), (71,0xe283441700b605902c015009d04c8244108041), (73,0x7141700b004e8264122085), (74,0x37816e0a004f827411c08b), (79,0xe285c01f80d106782b0122080032018009e030), (82,0x17e82e00f006603201580a804001f40e206e0308140082030), (84,0x1fe0fc07d03c01dc0e006f030017c0b7), (85,0x5fa0e283c01980c805602a0082031), (89,0x1abc2fc0fe07e03c00e006402a013c08203b), (93,0x1ac01fc0fc072834419e0c005d02b0150091027810407c03c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1061006cc2f8401b30623006cc2be401b30627006cc18ac01b300cd006cc0abc01b303db006cc16e401b300cf006cc034401b300d3006cc18bc01b30acd006cc195c01b300d7006cc036c01b30675006cc141401b30703006cc245c01b30ae9006cc3db401b303d9006cc40b401b30f45006cc011c01b30aa5006cc036401c30bbb0070c19b401c30adb0070c219c01c3110d0070c0f5c01c302dd0070c2c2c01c30b010070c06cc01c30cfb0070c3f1c01c30a050070c1b7401c3020b0070c073401c305210070c3fec120d00db816b8223201af0623006bc2be401af0627006bc18ac01af0631006bc18b401af0629006bc3dcc01af0f45006bc0e4c01af0275006bc09ec01af0271006bc19b401af097d006bc2bd401af04eb006bc05bc01af0123006bc050c01af0047006bc2eec01af092d006bc19d401af03d7042a4034e0c4600d3857c8034e0c4e00d383158034e048a00d381578034e1ee600d381ed8034e0b7200d380678034e01a200d3846b8034e0c6a00d383188034e20c200d385f08034e0c5a00d383148034e07b200d387a28034e0c2200d3839f8034e05ee00d381868034e046e00d388288034e197600d3871d8034e1cae00d385aa8034e180600d383b88034e15ea00d385808034e075200d3816b8034e0cda00d381c98034e070200d380238034e02ea00d3833a8034e09d606048068c235c01a306350068c18c401a3062d0068c18a401a303ff0068c0f8c01a30af70068c19ac17a100cd846b803360c6a00cd8318803360c5a00cd8314803361ee600cd81ed80336055e00cd812280336074a00cd806680346141a00d188308034617c200d1828a80346019e00d181ff8034607c600d1857b803460cd60bd08067c41bc019f027903e540336074a00cd846b803360c6a00cd8318803360c5a00cd83148033611aa00cd87b98033607b600cd87a280336055e00cd8122803360a2200cd828d803360a3a00cd85f0803360dea00cd813e80336207600cd871d803361a4a00cd830e803360eda00cd81738033605ca00cd80668033e0c4e00cf83158033e0c5e00cf83198033e0cbe00cf83818033e133e00cf84d08033e122e00cf85e88033e15ee00cf83298033e0cd600cf86078033e046600cf871a8033e0f8200cf85898033e0bd600cf82f68033e0b4a00cf82d58033e1e8200cf80588033e0bae07808066c1bd4019b02af0066c3dcc019b03db0066c09f4019b103b0066c3494019b02e50066c0914019b0e3b0066c1db4019b0f0f0066c2c14019b06530066c08cc019b0c0f0066c1f04019b0b130066c38d4019b05a90066c3d04019b02990066c174c019b0bcd0066c094c0ec9006f8317801be0c56006f8065801be1196006f828f801be01be006f81c9801be00e2006f803782cb2019703db0065c1c5c019702e105ff4032607b600c981ec8032616ce00c9807d8032611ae06568015c00ac01930b250064c18c40193062d0064c18a4019303db0064c0f6401930b090064c189c0193062b0064c18bc01930acd0064c3ae401930ebb0064c2d9c019300fb01f04031e048a00c7815c8031e07b600c781ec8031e0c2200c7839f8031e05ee00c7872b8031e05da0c028061c16040187058503c8402fe213600bf82ca802fe17a600bf85ef802fe179a00bf84c8802fe05d600bf8146802fe213a00bf82f281e22016b0ea3005ac185c016b028f005ac09fc1c6900b18188802c6136200b18381802c6122e00b18321802c6036600b18187802c612fa00b180b6802c60c8200b18293802c6061200b18186802c6108a00b1881c802c60d8200b18871802c607b200b181d7802c6016a00b18058802fe0ad200bf82b5802fe0ada00bf862a802fe03ca09f8805ac0f64016b052d005ac052c016b057d005ac150c016b1023005ac2034016b02010400402c6062200b184d8802c60e0600b1848b802c60c8600b180d9802c6061e00b184be802c602da00b18320802c6134600b18184802c6061a00b18422802c6207200b18360802c621c600b181ed802c607b200b181ee802c6181a00b18183802c6075e00b18058802d6213200b585e3802d6119600b5833a802d6075200b587a1802d61f9e00b5806b802d60c5600b58464802d6212e00b58463802d61aea00b58386802d60e1e00b58822802d611a200b580e2802d6016a0a968058c0c3c0163097d0058c1c0c016309170058c190c0163016d0058c1904016305270058c0c44016308450058c0f6c016303d90058c0f740163079b0058c0c240163030d0058c40e4016306c10058c438c016303af0058c083c016302110058c084c016302150058c41b4016306530058c02c4017f0c1f005fc4484017f0a57005fc33a4017f0151020b402c6062200b184d8802c60e0600b1848b802c60c8600b180d9802c6061e00b184be802c6134600b18422802c6181a00b18186802c6061200b181d7802c6016200bf805f8030e074200c3815a8030e0fba00c385e28030e152e00c380cf8113a017f023d005fc1724017f030f005fc25f4017f0703005fc245c017f0643005fc05b4017f0309005fc0c34017f0845005fc40e4017f03db005fc0f64017f0249005fc0ebc017f108b005fc02f4017f0393005fc4484017f0ce9005fc051c017f0db1005fc295c081100bd8612841e2016309b10058c06cc0163016d0058c149c016309a30058c1c0c016308450058c0f6c016303d90058c0f74016306310058c18b4016300bb0058c0e84016300b1005ec19ec017b08d3005ec18ac017b0675005ec034c017b01e5005ec28e4017b046f005ec33dc017b0cf9005ec2c14017b0393005ec308c20f100bb83ee802ee178a00bb80cf802ee0342046e8052c0c24014b03110052c0c34014b08450052c3034014b06310052c18b4014b00ab0052c0c3c014b10390052c1b04014b10e30052c0ea4014b03db0052c0f64014b03af0052c0ef4014b02f90052c02ec014b07030052c25f4014b09b10052c3abc014b09170052c2cf4014b06410052c190c014b00a5005ec08441791) (ReplayFast.packedGroup 3 0xd9807c8036615ae00d985dd80366081a00d9856d8036610ce00d988868036607ae00d9816e80366161600d985808036619be00d9866e822b201af0d4d006bc3d1401af03db006bc0f6401af02b9006bc40fc01af1051006bc0c1c01af02f907b04034e0c4600d381228034e055e00d387b98034e07b600d385068034e0b7200d380678034e01a200d3846b8034e0c6a00d383188034e20c200d385f08034e0c5a00d383148034e019a00d381ec8034e1e8a00d3857c8034e01a600d783138035e0c5600d783178035e159a00d7832b8035e01ae00d988268036601b200e1857a80386207e00e1882880386060e00e1817c83d8201b308d7006cc18d401b30631006cc3dcc01b30245006cc283401b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd986a6803660ca200d981228036620c200d9846b803660c6a00d983188036617c200d984d0803660cbe00d98319803660c5e00d98315803660c4e00d981c58036607b600d9815c80366209a00d9806b803661ac200d980668036609f600d9806d80366205200d9806080366041200d9821280366085e00d987a280366141200d981ec8036611aa) (ReplayFast.packedGroup 0 0x36609ee))))
def a21 : List (Nat × Nat) := [(21,0x7141980c8048013c03e00f), (55,0x65c0e285001fe0ee06002c015e0ad048823810004101f00e005001f), (82,0x1fc0fc072834419e0c005f82e81580a8048813c08203c), (88,0xd620fe07e03901a20cf05d024409e041), (90,0xff077039017c0b005782b415208e), (93,0xeac7030b803301900ac04001f40e206e032014009e030), (94,0xe406783141780b0050027412208c), (95,0x7f83e41dc0cf06282c015e0ad054824411c084), (97,0x1d00c505c02c0152085), (99,0x1c508083b819e0c906082bc152091), (100,0x65d0e28330190005), (101,0x7141fe0ee05d82c015e0ad), (102,0x2aa833c1980af0548244098039), (103,0x19e0cc06283041700b0054826412208e), (104,0x5550660260098018), (105,0x16a0afe555067833015e0a90488130080022), (107,0x33c1820af054827c122084), (108,0x2aa83301820af054828012204c0248100046019), (109,0x3041760af0548280122040)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x558023801561ee6005583928015611ae0055831a801560c6200558316801560c520055857b80156019a005581c98015607b6005581ec801561e8a0055815780156073e005581c58015611aa005581c2801560732005581c78015609d6005580328015616b600558452801561a72005580628015606fa005582628015601ce0055850080156077a005582ab80156011a0055871d80156109e0055802a8031e0b7200c7813d8031e07ba00c780698031e17a200c7829e8031e133e00c7848e8031e07ea00c786438031e155a00c7848b8031e018e00dd85dc803760ca600dd865d83ce200ab0e3b002ac0e3c00ab0391002ac3dcc00ab0725002ac033400ab0245002ac0e4c00ab03db002ac3d1400ab02af002ac235c00ab0635002ac283400ab0797002ac035400ab030f002ac239c00ab0f69002ac2a7400ab0381002ac395c00ab0055006ec2c0401bb02e1006ec19d401bb08cb006ec18ac01bb0965006ec189c1e29005582928015601aa005580ba8015621b20055861d801560d5e005583458015601d60055802a81f1a018b04eb0062c0334018b0d390062c2d6c018b0f730062c0f64018b00470062c3d7c018b07250062c235c018b06350062c18c4018b062d0062c18a4018b0af70062c0f6c018b0f450062c0abc018b04bd0062c414c018b0fd10062c1334018b0bd10062c189c018b00d30062c18ac018b03dd0062c0354018b05250062c18bc018b0f690062c195c018b09650062c19d4018b06110062c1cfc018b0aa50062c39d4018b0a3f0062c0b84018b00ed0062c2c04018b10d9006f4019607220065806680196048a006581c9801961ee6006581ed80196055e0065846a801960d82006584a18019601d20065803280316141a00c583cb8031601aa00c5829280316061e00c5806f803160dc600c5854e8031607ae00c5886c80316161600c5881e80316160200c5843a83a3a00cb006b0032c0194018b08d70062c18d4018b06310062c18b4018b06290062c2bdc018b03930062c3dcc018b03db0062c0f64018b0f450062c2354018b05b90062c09ec018b03dd0062c034c018b0bd10062c13a4018b091d0062c0fdc018b0cbf0062c1834018b09170062c1904018b03a90062c0374018b05c70062c3e440d7900c181388030604ea00c181c98030611ae00c1831a803060c6200c186a680306048a00c188308030617c200c18066803061e8a00c181ed8030607b200c1815c803060b7200c181c280306073200c182ad80306097e00c1827b80306097200c1827d80306134200c1820680306084a00c1832f80306008e00c18319803060c5e00c180708030601ce00c1806280306018200ef8819803be206e00ef8580803be1cee00ef8814803be174e00ef87b1803be052a0bdc8073c011c01cf04eb0073c3d7c01cf0b5b0073c280401cf00fd02954038609ee00e181d48038605ae00e187b4810ba01b30d4d006cc194401b30245006cc268401b3065f006cc036401c308c50070c0c341049) (ReplayFast.packedGroup 4 0x5581ec8015613420055846b801560c6a00558318801560c5a005583148015615ee005584cf8015617a2005580698015607ba0055878a801560c4e00558315801560c460055804680156018a0055807c80156048a005581578015604e6005581358015604ee005580688015615ea005584be80156008e005585528015617c20055837a801560b660055813e8015620760055871d801561a4a0055830e80156075200558173801560cea00558580801560a3e0055886c833da008f08d70023c18d4008f06310023c18b4008f06290023c2bdc008f00cd0023c0e4c008f0f730023c0f6c008f03d90023c3d14008f00550023c0194008f02750023c090c008f02770023c2834008f008d0023c0314008f00470035c03e400d7006b0063c060c018f08850063c13a4018f0bd10063c188c018f0af90063c189c018f062b0063c18bc018f0acd0063c1c0c018f097d0063c2a94018f09170063c355c018f08390063c1904018f02230063c3d2c018f0deb05854011e018a004785068011e01aa004780238031e07b200c787a28031e1ebe00c785ad8031e20b600c782848031e17a200c783118031e15f200c783138031e0c5600c783178031e159a00c784be8031e154a00c780a18031e19ee00c783d28031e044600c781be8031e18720b0a8062c235c018b06570062c2314018b062f0062c197c018b062b0062c189c1e29008d87b98023607b6008d81ec802360c22008d817b82d5200cb03e50032c19b417a1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd30035c0f7400d70f150035c189c00d7062b0035c188c00d700cd0035c091400d705b30035c09f400d7103b0035c38ec00d70d250035c300c00d7061d0035c0ea400d702e70035c0b9400d705d70035c19d400d70b010035c2bd400d70d530035c147c00d710d90035c01c400d7067b0035c1b8c00d701c3038e401561ee6005581ed801561e8a) (ReplayFast.packedGroup 1 0xd708d70035c18d400d706310035c18b400d706290035c2bdc00d7099f0035c2f4400d7))))
def a22 : List (Nat × Nat) := [(35,0x2aa833c1980af054828412204c01b808803e019), (42,0xd62555067833015e0a9050827412204c), (50,0xb50555066027009801c), (53,0x3ab1c0cd62555067833018a0b705802bc1520a004e8244108071037014009e04c0248114044019), (70,0x33c1980c905782a413a091), (96,0x155419e0cc06082bc1520a10488130046019), (98,0x5550660320098048), (108,0x15541980c105782a41400910260100046019), (115,0x2300640260114070037014008003e01d00c804000c004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2212 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2212 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2212 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2212 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2212 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2212 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2212 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2212 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2212 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2212 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2212 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2212 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2212 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2212 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2212 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2212 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2212 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2212 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2212 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2212 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2212 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2212 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2212 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2212 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2212 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2212 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2212 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2212 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2212 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2212 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2212 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2212 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2212 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2212 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2212 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2212 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2212 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2212 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2212 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2212 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2212 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2212 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2212 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2212 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2212 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2212 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2212 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2212 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2212 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2212 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2212 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2212 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2212 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2212 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2212 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2212 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2212 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2212 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2212 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2212 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2212 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2212 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2212 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2212 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2212 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2212 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2212 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2212 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2212 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2212 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2212 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2212 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2212 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2212 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2212 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2212 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2212 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2212 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2212 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2212 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2212 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2212 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2212 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2212 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2212 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2212 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2212 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2212 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2212 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2212 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2212 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2212 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2212 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2212 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2212 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2212 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2212 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2212 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2212 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2212 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2212 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2212 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2212 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2212 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2212 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2212 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2212 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2212 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2212 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2212 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2212 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2212 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2212 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2212 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2212 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2212 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2212 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2212 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2212 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2212 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2212 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2212 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2212 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2212 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2212 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2212 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2212 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2212 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2212 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2212 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2212 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2212 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2212 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2212 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2212 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2212 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2212 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2212 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2212 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2212 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2212 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2212 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2212 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2212 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2212 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2212 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2212 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2212 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2212 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2212 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2212 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2212 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2212 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2212 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2212 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2212 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2212 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2212 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2212 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2212 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2212 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2212 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2212 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2212 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2212 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2212 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2212 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2212 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2212 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 43, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<2212 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10859) : outRef i%2≠0 → outRef i/2<2212 ∧ newAt (outRef i/2)=i := by
  by_cases he0_85 : i<5440
  · by_cases he0_42 : i<2688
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
      · by_cases he21_31 : i<1984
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
              · by_cases he29_30 : i<1920
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
        · by_cases he31_36 : i<2304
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
          · by_cases he36_39 : i<2496
            · by_cases he36_37 : i<2368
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
            · by_cases he39_40 : i<2560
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
    · by_cases he42_63 : i<4032
      · by_cases he42_52 : i<3328
        · by_cases he42_47 : i<3008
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
        · by_cases he52_57 : i<3648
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
          · by_cases he57_60 : i<3840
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
      · by_cases he63_74 : i<4736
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
          · by_cases he68_71 : i<4544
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
            · by_cases he71_72 : i<4608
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
        · by_cases he74_79 : i<5056
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · by_cases he77_78 : i<4992
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
          · by_cases he79_82 : i<5248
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
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · by_cases he83_84 : i<5376
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
  · by_cases he85_127 : i<8128
    · by_cases he85_106 : i<6784
      · by_cases he85_95 : i<6080
        · by_cases he85_90 : i<5760
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
            · by_cases he92_93 : i<5952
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
        · by_cases he95_100 : i<6400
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
          · by_cases he100_103 : i<6592
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · by_cases he101_102 : i<6528
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · by_cases he104_105 : i<6720
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
      · by_cases he106_116 : i<7424
        · by_cases he106_111 : i<7104
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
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
        · by_cases he116_121 : i<7744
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
              · by_cases he119_120 : i<7680
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
          · by_cases he121_124 : i<7936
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
    · by_cases he127_148 : i<9472
      · by_cases he127_137 : i<8768
        · by_cases he127_132 : i<8448
          · by_cases he127_129 : i<8256
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
            · by_cases he129_130 : i<8320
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
          · by_cases he142_145 : i<9280
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · by_cases he143_144 : i<9216
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · by_cases he146_147 : i<9408
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
      · by_cases he148_159 : i<10176
        · by_cases he148_153 : i<9792
          · by_cases he148_150 : i<9600
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
          · by_cases he153_156 : i<9984
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
              · by_cases he157_158 : i<10112
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
        · by_cases he159_164 : i<10496
          · by_cases he159_161 : i<10304
            · by_cases he159_160 : i<10240
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
          · by_cases he164_167 : i<10688
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · by_cases he165_166 : i<10624
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
            · by_cases he167_168 : i<10752
              · have h := routePg167 ⟨i-10688,by omega⟩
                rw [show 10688+(i-10688)=i by omega] at h
                exact h
              · by_cases he168_169 : i<10816
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10859 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10859 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10859 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10859 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10859 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10859 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10859 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10859 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10859 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10859 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10859 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10859 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10859 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10859 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10859 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10859 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10859 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10859 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10859 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10859 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10859 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10859 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10859 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10859 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10859 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10859 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10859 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10859 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10859 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10859 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10859 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10859 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10859 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<10859 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 36, newAt (2176+i.val)<10859 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2212) : newAt i<10859 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · by_cases he15_16 : i<1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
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
    · by_cases he26_30 : i<1920
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
