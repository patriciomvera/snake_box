import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xa7469c4a6d29a23d0968553a979153b4e945804ea34fb57193aa93f3574127f323ca4c441ca44477884b4f7e99e10dd2720e0909e43e420aa6b8a3932283740dcc2f107f4a3428c01fa0b582da0b4859e1634582075c3460d1042a109413604d43360cd42e50b842e004c012a071c1c6 else (if page < 2 then 0x5d017315cfd746a8e6a176df561558516215895c3e4cf133948d6a15a755b0f3b20edc3b1dacf3b69b8b68dcc1930a59e06d10c24308d9dd22a08ab22988b1229c8aaa85057516d45b46af9ab566319f9a84c43e10f5966658d9620bfc2fe6578184659595f6576a09a80e9f9a7be9e2 else 0x64dd93565164dc9ada4d89af64da9ad26c0936e6b59af17535d61750567563258ce60699ea6b297c666a9ace07c990a07b98f607898f25a59699f517d4259b7d3a59a0006367912e44a8d46323818641a906631c7cda3187cd617c83e5e6e80d9fe57989f0ea8eea19a8eaa186e71732)) else (if page < 4 then 0x3274c2e29505b8110838f0c1021c062283ea11294da11694ea60e7c79f567629c226d09b5e9769a426a2a35e69e987e62c98a68a493f68e4926a4a3925e4a2a41e8c692623ee8fae3f4a25e3eca25a891a36e894859da7c6a028ad82068557d6a876a1d5978660d982660285da16650a else (if page < 5 then 0x4da12db46ad19d466d18338d0e273764ce1337ccd33348cd13330cc73310ca0327ca932a28a6124cc90e24046c01abc6a51a485f362ae8506549cfb73c1cd672cdcaf726dc6b7175c55712dc3f7099bfa6ed5ba06e55b836d49b21691d9ec60d569654c94344d31286491511442ccee2 else 0x444911142b597265c5c1641110434109c197054c9b32699fe3265b8d6e28a516645b6665b09c965a5b4e04617974cbd6fa5a24c0f488d5ca42c89c027190ac550817005bd09f4091012402415724308ff0cf833b0ce033307fc1cc055813d04e811caa06a7ea9c59b866d99a76665570))) else (if page < 9 then (if page < 7 then 0xa3528a39b48f0027709eb39be89204a09de3e7c1275f6e90aa432961a1be3318bc286da1b286ba41a902793248d9a0e475923268291fe3d8984e3c28f5e6128f326099cb62d08bce57f9fca78a95e67199c59eb995c62e97a462e58b8a04b7c7deb879c5e65795db4f72adca1727dc9e else (if page < 8 then 0x700a0b9a9c800e58466057abce670048024008c01d0070017007c9a356e53b74bb91af5bb5bec6cb5b656ab4d4d2ce9c357049b886e1db406cfda2a01a019f6739ccc7309ccfa069a999e716f09cad5c273e9ceba9f6a77a9c2a6fa9baa6ca9aea6aa9a6a68a99ea66a98c03d854e154 else 0x9faa18f964e84da02e7e9a04a33e0abdb74a2da15096284047ef1f7b9e01f80865e80c7c0df97869e0c77e41ed219840a16b4692da9ecb9aa12d9c25e025f541d163c8dc80aa9c7975c931e696988da416082a747950d4e2ceca8396425f6857e15100d823306795d983063b31aa9a15)) else (if page < 11 then (if page < 10 then 0x597839a289c32e9b7e6949ef50177d0e1573d3c32106da4718ff9f869ca1ef8783ddbd6c102323c6074b2f166770790ebc10416725f7d781686c52d0134f9c41590760fc42a60a8c3f959b17d65f604cb139c4c014fc24b08a039c09b42357ab9eaa83422dd8b1209b92d68f009e681e else 0x25501eba9f06e45f208084230ee6202666d1f187c77aa5b276cd1ac308d1b7714109ed8d542e27b61c294d952ef46c19cf6ab9a2b68b12f046c5aaf6d05beb6e256ef56ed3b96741b5c6cb913f4501b84683873b39c8c426c9a7ad5e0e7d69f116547b519488c11bb60a08150414cb44) else (if page < 12 then 0x4cb467f05e1ac405117cf2eaced4a9d504f25557782ef57710ac46c366f5bea0b25ac61e0214b6ccd11f036828e0b220a366d19b539f49527a6de951f8c2a21ca41a2242d03ea9e426c23a072d7ac42ca0291fa00ed9bff99b07bd032c9239345ade6c8845d839014c413835907b4142 else 0x39b17eb7af21647014f433c2c29020ad3231ce83100a647341dfd30e1eac7a3162002e1c51f0693889fa080c7f71348be409186e54c884df7e90ed281b8d3a0378603186c5ea2a7caa02c9cd4832dca8437963bda3450520a1cf4a0dfc5975f008825c584db12084c90a9c337053835c)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x720db7c29f180860186c439211a132d8b3c6c95bde3964d4f23516cb4019007371e4f47601ca682a892e3ba448c24846d23e3c4e512d88bfa442885853a5e943721634d99b57709c8bea59418b6055ed6605d8143de566d9b8164f6d54c282e04565063690e3b100af1004f742f350ba else (if page < 15 then 0x2a14cbc38bcabf4b7dbad8dd5d736a41d747f208fd75d9d0557ce2fe7e242490920ba142d0a1a1b8dbb80b99518831a7e857ca149595c7a99be018546107257ed5bfc122e720312c7df1f880e0215e6c1a58c268051a127020cf4405d833d4dc4ee53c51b2f3c48cf75044f903e9a19a else 0x9387871c90bba0b44fa03e88c112e94311115cb982dfa48e1fd55dd57680bb0a710dd39d4ba3077a5f31f9520a22683ab92be5f20d54c266b098c4630e15a5e88de46f448d5928170a13921521f7202a3f0c1963a0dd3354411fd27a60c51f99b199b1a0b83da5ffd5ba91ad6f68e56)) else (if page < 17 then 0x1e2925c78f1010598977470112a4494a5fe598d7ab8168bcc3a8850029fc592227208b12297391c1d8043bca1227ced93a81ce5d79424a4e6d74e0353a550d20a20d381b4c081c2026f829d50b8b6daac9975b534581c7d6aacf703d91fa98339d59a9ce9585bdc0c435405bd5c7dd3a else (if page < 18 then 0x9011e298579e05a611e267895c7b2335a6a791e672788e5c597848d28d6a3a08dfe0756a05d607579e1d78ea9806ff97e2a60a45b8df9a779109a9100c9d5fa5b2715a3fa0d99b4dd5d8b1e500a379c6fa3adc9da37defda4464faa3ee95531bc1515526a7f3d4cf837ad25633096107 else 0x47edb3941346c2254df2d7a3e1682e1a0a6816e48b3dddaa91245c256b21e043b2de2e275430939b5aa67b126849a187cc828580a77c579b575951d543debf786daaa3302a6130b2a600ecc06a291c35e5999ffe903548a8581e9f754543291a246181aa4f58d816d502ac6c1314e74d))) else (if page < 22 then (if page < 20 then 0x29b28873a19ed5827996e5fdd8077e797ec994248a914196f4d888e672955be1b249f224ac90d3c39a6d8059bb49cd63405dada091191a62296052e980170b5ea9dd5352d55a922244344b237622ec00791f247e2ed811944b450a59c4ed70b2c4b70874393123d4017ff01411f395cf else (if page < 21 then 0x3eb807d3c64f726c5db189b1070b6849336586c305a27e14279e16f592b26c2033051264ba5561ee15130c688838fc69626fa1be9216cc70937c2b269a59d54144f03522661562dc0c16f51801856d7a52ce090a6a4cd4c122042675c5cbb77f8f2381c472e0aee6c51cbda565a39652 else 0x57a0b7d44f981e66a16cf6065ec74aede399384b973b04c153b28375408d55f555cfcc6f9d7c44765dd28d2d5d8756cd1a8d35eb394798b657558b831b506142150703d68f5c78098c09eb89fe017e0dd0571be638dd9ae99841894a940531b19bd5222c74f7615f1b201c7ba1744fb1)) else (if page < 24 then (if page < 23 then 0x8b7818e44891430e459314974b4a41a5f813f0a4ae75ae56f7ad52535891784133a6ac6a89ab9954cbd3593249e78d9e205fe9d6603d192b7910fa13438e7039a85013ac04be9391d6a9808f7d2ef10210190ecc78c5ca33138c71305213178ecec946617f351e8f8c7ac24609cb0f71 else 0x66ca5cc66a8856667c8b666c5296301406766cd9b005e95623eb6a64980d7053ccce685c696fe73ce1938699e35028e4e8733a4cf62c65d02ce66628ee48925bc55cd62cc49b934e4cd93324cb3961a0a787199a682c88a5d810880165298575d4f5744881a1fb49f427f481740b5cb8) else (if page < 25 then 0x217c8cc29e82d012644ab12a0bd40b05f8f78607bf22e82cf7746357511889d3e558e159fe4851cae36947f8649633949251d14761d087811c1a8e61e2c7a8202c8631f4c0c577acdb2760905f1e24ff16ac08b856ad80568310605bade3e568e2ce51f25ed4dbc58466a5e325db1e3d else 0x2a824d3c83e2bacaec12b14652186490218008d2cf547d606d81001e946062fd47e1a0856b3e3886612bc86911e4a6e66bc47d225ddd0217545f7e38f9d134199b11e0a703e19cc7)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xaa0e0b3aa0ea8320c22b88db45ea8ddc07e7ec44b5120ea8331c22b9014d33e3f1c781283480d1f408533de50888f35f06106d71118e08b11cd084d7c1073262d08051d0124c21d5d5c3a040d216286546396a831299eb0aa0c00022298e01e1879b1f888812130885639815312207bd else (if page < 2 then 0xaa0ddfd5bfaa83933ea83aa0d98220225f2aa0ea831eb6a83aa0ea83aa0c6cb22107beaa0d93823c50a2aa0c72daa0e1a7aa0ea8377483121ef2a831f4ea831e66a83aa0ea83aa0ea83515aa8339daa8382d0030aa0ea83578a0cb01baa83aa0dd57aa0c06f21daa83aa0ce8aaa0ea83 else 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0e3788f4c854974aa83aa0c8bb6022a83aa0ea831eeaa83aa0ea83aa0ea83aa0ea831e2aa838d52a83aa0ea83934079f1e12a83aa0d49366d2a83aa0cfdbaa0cfd7aa0ea83aa0d7e41c2c8043d723769166a83203aa831ec0ed0)) else (if page < 4 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0c316aa0ea834894f67aa0ea83aa0e7bb1f82a83aa0ea831ec6a83aa0c152aa0ea83aa0ea83201c314aa0ea8322f2a83aa0e6d41e24fd5 else (if page < 5 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83))) else (if page < 9 then (if page < 7 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else (if page < 8 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83)) else (if page < 11 then (if page < 10 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83) else (if page < 12 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else (if page < 15 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83)) else (if page < 17 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else (if page < 18 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83))) else (if page < 22 then (if page < 20 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else (if page < 21 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83)) else (if page < 24 then (if page < 23 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83) else (if page < 25 then 0xaa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83 else 0x2a83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83aa0ea83)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x14108fd0423b4108cd0422340060020008203e01e00e00418204101f80e6080fc072031c102080fc07b0407e03d018c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bdd81ec07602bbb01d80ac0376e07701b805edc0ee037013db80dc04e0178203101680a6080c405e0118203f01880be5a111da02d0158037580ec05a02bec05a02b005e9014809c04b9c06e029013ee029013801e3e119be01f00d805ed80ec03e01bb601f00d802fb00f806c01764032017004ee01f00b801eb80dc032017dc03e01900bfc032017003d100880340134402200f004c401e00d004cf017807c01f3c05e011007cf00f804401ff008803c00f3c02200f005fc02200f005d1026804401b3405a011006cd008803400b6804401a0059a011006802ed008803401724052011004c900c8044013480640220099202900480169008802400b48044012007c8044012007,0xb190b030aed0ad70ac10a5d0a2e0a0009d109a309750947091908eb08bd088f08610833080407d507a607770748071a06ec06be06a8067a064c061f05f105c3059605800552052404f604c9049b046e0440041303e703b9038b035f0331030302d502a9027b024f022101f301c50198016a013d010f00e100b400860059002c0000) else (if page < 2 then (0x7f03d81ac077f40f605b01dfd03d81ac077fc0fa07b01dde42c3790a0f903a81a40b3fc0ee05701bf903b815c06fe40ee06701bff03c81dc06ffc0f2077033fd036813405bb40ca04d016f90348124053610a0d8423f840ba059028ff02f813c03ffc0c205f00fe102f813c03ffc0c205f027e102f816c03ff40c205d02de102e816c09be40b204900cf90308164033e40c2059024f903081640abe40b205700ce102c815c033840b2057024e10288124023840a204d008d10268124023840a204f008d102781240234409e04d008d3c2834e06701780a004f025011801d9e06f027803f3c0be04f007e781bc0a204fcf02f814409fbc0a204f023e7814409e04ba685076813408a00dba04d02280376817409a045da0510268116e814409a045d20490228026c812408a009d20590248117140ca045002e2815409a045c5032812408b8a05502481168213ba084de8212fa084b682129,0xab70a890a5b0a2d09ff09e909d309a509770949091b08ed08bf089108630835081f080907db07ad077f0751072306f506c70699066b063d060f05e105b305850557052904fb04cd049f04710443042d03c9039a036b033c030d02df02b0029a026c023e021001e201b401860158012a00fb00cc009d006e00580042002c00160000) else (0x4041820a1020e082e414204180830417e041ff05f82bc13ffe0bf05b82befc16e0af04fff82fc1760afbf05d82bc13f7e0bb05b82bffc1820bf057e082fc15e09fc105f82dc15f820bf05d82bfec17609b01dfd82ec15603bbb055826c077ec0be05c02dc16409601b5b829c12e037b905b825c06fe20c105882a7c41820b1056f883041620aff105882bc153e20b105782b7c41de0b1057f582bc15608beb05d82bc157760af055822fac15e0ad055d782b415608bbb05782b41577e0b7057829f9c16e0af053db82bc14e087e7054829c10fce0af054829ebc1520a7043db82bc1520a7e1060828413b820a104e82678414209f04ee0828413e09da104f8274133be0a104f825eec13a09b045ed827c13a09bbb04f8274137ae0b704c825edc132097043db827c1320979f04c825c10f9e0af04f823f3415a09d046e6827411a085ad04e8234117920a904c822724132089042e48264112087bf8586fe141be8586fa141fa07b0368177f81ec0b603b,0xb830b530b240af40ac50a960a670a380a0909da09ab097c094d091e08ef08c00891083b080c07dd07ae077f0750072106f206c3069406650636060705d805a9057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4009e00880072005c002e0000))) else (if page < 4 then (0x26c037320199700bc7803e3401b1600b89004c3801e1400b0107883841830107e83c41830107e83c41c30107f83c41830107f83c41c30107f83f41e3fe0fb06d82effc1fa0fb05dff83dc1ce0b7f10778344163e20ef06782bffc1e20ef057c041fa0f1076f883b419a0adfd07883b415bfa0f10768337c41da0eb056f883a41920a9f907883a4153e20e907382a7c41d20e7064f0837c19e09fff070837c19ffa0dd0668277f41ba0d504eee835419a09de106e835413bfa0e106e8357841ba0d5066ee836c19a09de106c8324133b20d50648267841b20d504cf083641aa0c9d906b8324133e20e10688327c41a20cd064f883841a20cff1068833c193dc0de068033c1940c604777034019e0ca063023809ddc0de068033c18c08e02775836c19e0cbcf066832c117d20c906383179c19e0c7043f3833c1920c7d7067832418fca0c50428117941aa0c5022ea833418a045d5064831408bca0d506483175419a0c9062c001820be05e02e01600a0,0xb7a0b650b500b3b0b260b110afc0ae70ad20abd0a8d0a5d0a2d09fd09cd099d096e093f091008e108b208830853082407f507c6079707680739070a06db06ac067d064e061f05f005c1059205630534050504d604a704780449041a03eb03bc038d033702e1028b025c022d01fe01cf01a001710142011300e400b5008600570000) else (if page < 5 then (0xc805d02b809003a0177c038015807803000b3f81f00a803f01e0051f00e005401e00c0028e005401cc0c0028cc06402a00980480147c033013c078026007b3019009e026012003d900a804f012005001ece056027009c02c00e6402b013804801600733815009c02700a0039980a804e013005001cc8054027009002800e5602a013802c0140073801380600118072a01380280118072b013c09c01600780395009e04e00a003c01cc804f026009001e00c54027813002800f0062a01380980140070031f80ac03e00b00275009c0140070027500980140060027fc0fc04801f80f8010fc07002400f80600087c033812007802700433019009002601200215009c04800a0038010cf062830409e045020f14189c50227f81fff40fbf607bf703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec8167540aba2051cd026e48126fc07f72039b1018d780beb405b5602ba9014d3809e9404b3e01f,0xb400af70aae0a650a1c09e00997094e090508bc0873082a07e10798074f070606ca068e064505fc05b3056a052104e504a9046d042403db03920349030002b702a1028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xde067013e9033809f2811404bd40ca045da065022ed03481975808f3808f2808f5819738197d816c0377c0b601bbe05b025dd02d806fd81740b77c0ba05bb205700bd902b811ef81640afd40aa045b205500ad902a8117981568806402a01300900450027d02080f6080f405b0407a03bf204101cc101c8066080e405304072037ea0259402be8057d012f6037019da025002d2025002da029012e6023ac0473808ea805400bb009dc0272c01a00bac01a00bd8034017e00d005ce017003ce009003c500a80162803400b2803400bc00bda8eafd00e5bb08d5ff00ce06401e009c048e006703200c004e0247f033019007e0260123801980c80300130091f00cc05b01e0098036,0x838081707f607d507b407930772075e074a07360722070e06ed06cc06ab068a066906480627060605e505c405a30582056e051704f604d504b40493047204510430041c040903f603e303c303a3038303630350033d032a030902f702e502c402a40285026702470227020601e501c501b5019d0185016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0x7141ca0cde283941930007883b01d00d0057d0018008002080f007002f01047809e03e010007c0340168f01780b603e01d808003e016b002000c205c027813404001fe2833419382011007802400b1e02f00f804001f00d005ac008003081780b80500105c02200f0048016fc08003f81e80ec05e01f7a83941abfa0f506afe83d41cbd20e5062ec835c12faa0c504afa835418bba0d5062ec835418bb60d5d706af203501980c80628213f417a09dfd05e82b6f415a09dc105e82770417a0adbd05d8277e4172099f905c82a6e4152099c105c8267041720a9b905b8266e416e0a9c105c82dfd01780b80590290129ea095f5052fa82f6f4173660a5b9059dd82dc167ca0a5042d682a414baa09d04ace825410baa09904ace826412b5608f045cb823c10f8a0a5042e2823410b8a089042c38217c81d40abf40f2075f6073ee073ea073,0xa230a0009dd0993092f08d80874081007ed07b1075a070306ca06730651062f060d05eb05c905a7058505630541052c051704ce04ac048a046804460424040203e003be039c037a03580336031402f202a90294027f026a02550240022b020901e701c501a30181015f013d011b00f900d700b50093007e005d003c002800140000) else (if page < 8 then (0x3ab1c0c0d40660326a83341780a004e8233761abfc81c80d4069014808802400a0030012f008003e81e40be05701bf883b01ce0d006782c0153b80cd05e0274134085a0030010004101e00dc04001fe405a02b015004401200500180096d01100480140060025a404401200500180092b011004801400600249c04401200500180090d011004801400600251404401200500180094103a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403ae046ed07001836d1abc1ac0d402b01536c1b0c1ac056d60687067013ad415fc13801cb5057f04c0063961c5c1cc066e2c6ed0720193811b641b405add86c306d016b6d1ac41a8054db06af06a0153581a1c19804caa808a0420028009550114086005001b441974190048ed20fe07c01f80f1da41f80f803e01e3b583e00f1c506703038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9cf8e2fc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff55010c0840030013b81760b0057829811ddc0be05802bc14c08e,0xcda0c9b0c520c3a0bbe0b670b110ac80a6409f509ab0961091708cd0883083907e207b0077e074c071a06e806b6066a0638060605d405a20570053e050c04da04a804760444040503c603940355031602f102ce02ab0295027f02690253022e020901f101d901c101a9019101790161014901310119010100e900d1009200490000) else (0x10007e83d01d80dc05e70030014209e04c0243d81dc0e8073831814dd80dc06803341940c4ff07d03d81dc0de05f7e83e81e80ec06e02f2000ff07d03d81dc0bef806c83581a80c804c4a00d003001480980117804001e40ec06802c7e03801ba0da06a0333b81600af055029811ddc0be05802bc1540a69601b006002d0150033a01b00d00648310111b00b804c82581280888003e41e80e806c02e3601700a004c8250111c00c005082781380908003fc1ec0ee06f02fb1814c096047022010f700b00548298148088e006883381980c80487602f01600ad05202336018209d04c82238a0c9042f141aa0ae04800b802155003e01100780135883540c205f027f6a36d836ba01c0ff81e40c205001b807c033d00d8068032418c0c4b401e00e006903301900917c04001f40e605c01e78839416e0af054cb009a03c01800b4054024e282dc06f0006082f816009d04cd54017807c01e004e202cf8a0bb01df8833c17c0af055029813f0007e83d01e20dc056c001e20ee0760340153c503281378804101ff02358f883901a80d1067831410969813801cb4c09800c5a804e0260038018ee074039c1ae0cf05b829bc41da0b705782a7b817c0b005782a811ddc0be05782a814c08eaa800a00300138804f02080c00400110060022aa0214014006fe07d03c813c09a03b01bde02c015a0aa0520233f41aa0bc05c02c8148099e004801a80cc06403000438019806a03301900c004c,0x10ad1063101a0fd10f880f3f0ef60eac0e630e190dcf0d860d3d0cf40caa0c610c180bce0b850b3c0af20aa90a600a1709ce0992096f092508e608a70882086a081507cc0775072b06ef06980675062b05ec05d605b3055d051304c904a60483046b041503f003cb038c033602fa02b10268023601d201a0014b010200ac00560000))) else (if page < 11 then (if page < 10 then (0xbc02000f207603a01240711002480c004001100700328207602f01600ae04600b50409402a00d003801800b8003c41ca0cf06282c2000f107703a01a00adfd07a03c41c20cd05dcb00d803c01800b40476e0b00548290132087ee05f02bc1540a904750017608002080ec0412a03500e805c02b0054980cc036017009c00de20cd05682a413bfa0d505002741358209d04c8258111fc0f807b835816dcc0b6054029c10dc80ac0540294109a809c04c0254109c4067813f000a004101f00f00700300100044018008c004001840bc05c028010407c0300104780fe04f01f008003e01a008d8010006102f013c09202000cff83f41e20ee06802c015b1801b8080032014008801ec007d030813c09a04100fd300b8050026812808800cbc02000f207603a01600717e04001fc0f407603700faf808003e81e80e805c01e5b00f807003681a80c804c9701b807c030017809801d0c02600b003800d0050012c008003081780b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900197804001e40e806802c00e2fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003a3c03e010007c0340160074b80dc03e01800bc05400e880140060020008803801110018008002200e006002220050018008002200e00646007002000c80580280088801400600200088030011b80c505e0274134085c505e028013a09a042f883341820ad0550233d01b80d806a8310129b80bc0500274134094dc05e02741340940467f030017e0ba05b027a000e106f03701b00d08c016004001900b0022020fe07e03e01c00c0,0x144013e91392133b12e4129a1250120711bd1174112b10e11097104d10110fd50f990f5d0f210ee50ea90e860dfc0d7f0d1b0cb70c610c0a0bb30b5c0b050aae0a570a0009a9095208fb08a4084d07f6079f074806f1069a064305ec0595053e04e70490043903e2038b033402dd0294024b020201b90170012700de0094004a0000) else (0x1c08d5e01388014009e0300148080022007ed47038f017809e03e010007c02c011bf02000fe07302780fa5006702480dc060029008d040ba05501e00e0064024a082000c205e02a80f007003201200825006502480e0060029008f883a019e0cd05782b6c008003081700aa0490100046c008003081780ae0490100047a01b00d00668324132085d6205a02b01535881fc0c205f02a70235781840be054027c4009e0300100044018008e046af03c81840b40598f01840b603e01d808003e00e8f01840b603e01d808003e016d805b827c13a099bf00f106c03401920c600c8044013ab838a085d5c1c5032e3605b02b806c02eba60ac0165d305400a32f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce0276c206a01536d83800c1b6c1b405acb80ba01d63405b00db1a02b805da18190048dd80da06b01680adac41ac0d402b0152e882b015002c0145fa05602a0058028db20e006d01800b5ac019c0cc02701338812808c016008202900c80478817e08f02000fe057010007e3c06102b80f806e02000f806b811abc0b405602a7e83e81f00f407883801b80c005ddf010007d03d01e40b803cfe07e83e81f00f407003701800bc8003f41e80e106d82eef008003c81d80aa04501c71419a085e20304083c506082dc1640af053025be01c007803501980c80608c016006e02000f80640112c01e00c005a02a00880165004901c00c005202601247809e04101b807c034019,0x10f510d0106c10540ff00fa60f4f0ef80e7a0e230dda0d760d120cbc0c8a0c4b0bff0ba80b5c0af80a940a5809e509c0099b095c0937091208ed08c808a3087e08590834080f07ea07c507a0077b07560731070c06cd068e064f061005d10592052e04ca0466042703b7036002f002a6024f022c020901b2015c010500ae00570000)) else (if page < 12 then (0xbe02000fa07403580ec05bf80ba048010407a0109601b008a03c01800b400bac40c205f02a013e30038010006402c011002f0235787102fc08003f81b80bc05401f710250118030812406002901000675881fc0be05400ff57358eb1011eb1009df010007d03d01840aa03c8003e81b00c205502800f0040019be02000fa06c02a81340797e8ba212805602a006e0300130022bf02400219741e20e10688138091ac41c0060aa80290088028013abc1c007f02f815009f55022005002480c005a02000f8047b81760b005782b413e08ee046af03f81840be054c680cd05d80b8058028e406402d01580a804c02401140240048c015c092037010006401155003201100500276c19a0bb04e8250119ac0cba1c502601235707140980489b019c0ae03e01c00dc06402600fd54009e6832414809d04c8217601920b804c825810b2c036013407803001680900232801c00c0052023004554088013c09a030010006402355009a011006801a3005801c0080032013ed405a02b0150047cf8ddb1801c00800320130047803901800b405902b01500900128c01540920380100064023760ad050027c13a085aa8049008802801355009e0110078013e41e20af054829011155022005002781140600200088033b51abc0d40660327883941760af056d540a082000c205e027813408a0300100046aa044009e04d02280c005202000880126c0b601f00e006e026009f101dc0cf05802bc15409fe806ed03f81bc0c804fd5e0e003001680ac05488013c092030010006402200ef1075837019e0cd04644009e04501800b4040011002f6a357808e2005002780c005a020008802e2004f02480c0040011003c400a0030010004401c005,0x139c134512fc12a51266120f118f111e10df10c710af109710400fd00f790f060ee10e950e700e310de50d720d1c0cd00c840c080bb10b720b290aea0ab80a470a2f09e6099d093908ef0889084a080007c107a9075f06f006990650061105d20589051604d7049b040e038e033702e00294024801e4019b0137011200ae00570000) else (0x1c08d5e16004001840b0050022808003f8d816c0ae03f810407f8a0b805b02c015c0a9042f703ac1820be05782b411dd58e060e607201980c98007d03081780a004d02080f8070020c003e81840bc05002681040700300105e02300b704001e40b003701000640117c09602000fa06102680c005a011eac7030e2050410007d03300c005bc08d5e118030816806e02900c8046aa04a007003001480980480110057102f011804001e40c202000c80230008203e01e00a404c02400c80462004f02480c005202000f8046f812c04001f40d603b01800b6aa044009e04901800b4040011aa8110028013c05a0290100046aa044009e045018008002200fa802200e006002a00a00300122004f02480c003e019008e7832416e0af04b022010ffe0e106082f01700b004fcd816c04101d80dc04c0169400dc060029012006400f2c036013407802d01480478811e020807c0340190075040f205501e00c804801988014005a02000880380111e030813c07c01f00b00478814104001f40ca030016c780bc04101b807c03200ef907882c01520a40446af07001fc0be05400fdd82c015a0a404e822ed415541c009c03000728a05400e006002a004ba409c048007002174813c09000f0042e9026012001800855504f026003c018ba409e04c00780315541c00980300062bf83f013807c00e5d204f027003c01cba409c04c007003169c15009e014007bc41920ad0548267f41f40f1070833781808e5011805b81a006e03001480800320088003c81d00d006102f01600a00380104e825807a01f00ec06002d012002efc0b704001fc0f403700f805c01f7e04001fc0fa06b02f013c07d7e01d80bc0568230082031008df810007f03b01b80d603e01dc780ae04f01f008003e01900744009e04901800a40400110074780bc03b010007c02c00e9401e409203001480900111e01f008003e016006802e5003801800a404c011002cb0076030016809002200b,0x165515d51589153314dd149114141397131912a8123511c2114f10de106e100a0fa60f400eda0e740e120dbb0d650d0f0cb80c610c0a0bb30b5c0b050aae0a570a0009b7096b092208d6088c084d080e07cf07900751071206d306940655061605da059e05860508048b041a03a9034502df027b021701b3015c010500ae00570000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x6b108083040fc070ba00c105002501100790308166e8037018208c00e00631a02d813c04101fe34057027808203fba009000855507002780c001eaaa0e0054018005155413c09c00f0072e80260031da8b4e05a02b0152aa83f81c007e0305d004f007ae80270039fc0fc07c8300023ca0ba0450218075740b4e022ba45a90115d22d3827804401ee106a830413fd00c805c02c015a0a904c0240109ac40e7b80bc04f827413208c9d02e807c03c01d80a80276009602000c205e026811407803001680a404110030813406002d010004401d1e02f00f804001f009c001840bc04901c0064028011b002000c205c02c013c0411e030813c07c02000f806801d1e01f008003e0130076ae0e2814409e011d5c1c506aeb032e87141980c8f107702f815e0a9053023bc41dc0eb074034015a0a99b02d80ec03e01d80e006e026f7073830417c0af056823b1a030417e0360176ae0e2815758197438a065d6065d0e2814409e011d5c1c5072eb032e871400baa0b6057010407fac0cba1c5042e362fc82d815c04101fdd02d815c04101feb10b002000f206102a013c092020bc02000fa0790340160071e20ee072834018a0b0bf05e010007f03c81d00ce05e01f00e358197438a055d6207902d01640331803c815406e02000f80675884b80f6077037019007c030017803b57071400bac0cba1c506aeb102f815009e01faa804f017803c0092c03600f006002d0148032c008003081540a0045010702357858010007d030814009e02000cca00ca04501c00c0052026,0x11af1170110a10be107f1040101b0fdc0f9d0f5e0f390efa0ebb0e960e710e350df90dd40daf0d700d410cd10cb90c700c190b810b1d0ad30a700a1909b5096b092c090708c80872081c07b80762072306fe06cc0680065b062905ed05bb056f053304c00469042003a20370033102da025a0235020301c40185012e00d700570000) else (if page < 15 then (0xba00c105080700317401820a100f0072aa832013c04800f5550540260050018aaa0e00560180059ac019c09e03f81840bff20e106682f013a099af04f823c109dc0de06e034019e0cd05f02ec13e09d02767827c11e084c905482281135f8aaa012cf057823c109140860426b10bf02000fe06e03201780a803e01bfb03781ae0cf064826412db00a004c825811180080028010407c030010004401c008c0040014008203c01c00c004001100700238811e030816c03e019bf45d105602a004bc409b01a40ce03e01c005a3c05b02780f804001f00b00475783800d406603201833819009802700a4022009c6c5d105702a0082031f107582f01600ad0520232000fd07c83ac1b80bcbf02000fe07a03c813c07c037ee06082c015e0aa04f823af008003c81d80ca04501c6b032e955038a11002780c0052020008fe83c41dc0e806802c38a04d002d550e282a00980480145540e205e025811804001e40c20300168080032011f107282e01600a904470303901a80cc06488014009a030016808002200e8003f81f20f407403981700b69d02e807c03c01d808c0352c03600f005a02a01200465806b02680f006002d01200475795501c006002a00dc03e01b00b8013b583f81f80c0037017808203e01b80c0023c405f82bf58197438a0e5d6065d2aa071422004f018008002200894046016e03701800a40400190088017880de04f826812c08eeac7032aa04b80dc06402080f805e0290070013000fa06102e016009e04101f00e00414103a015407803801900a400b3a05d00f807803b019003401797017e09f01d00ba8208003081540a003c01c00c8048020c004001840aa050022810407c0300106b107c01840b405902a7903081780b005002080f807803001063406f033c17c09f04b00b8039d58e0606f032013c05fac0cba1c50b002000c205e02c013c04197438a16007002000bc0550107141aa0c1056028013a090,0x161415d515961557151814d9148d14441415138b135c132d130812d912b7123711e111a51128109e105410150fbe0f5a0f0e0eb80e6c0e160dcc0d680d120cbb0c3b0bf20bcf0b830adc0a930a5409f0098c093508de087a07fa076d074a07180698061a05d0053604b9045503f103b2033402b7026b01ef0189013d00bd00570000) else (0x180061028010407c03b01c00c002200e004504100061028013c09a045018008003e011aa8110042014009e04501800b4040019008e002000f205702080f80780370100066aa053819c06e02f014009e00e0068027811abc2c008003d81dc0c205e028008381197438a16004001f40c205e02800830010006102f013c09204101f00f00337808c02dc10007902c00dc04a02000cd54094021406e030014809002200af205002480c005202000c804401d4008c030010005802080dc03e0198003f81e409e037017808003e019fe07e83e81f00f4070033418009daa814103400ec07003701680a40237e04001fc0f205e02d80ec06f7e04001fc0f205b02780ec06f55038811e02d807c0320110026002000d004101680a40400089b02d80fe07901f00ec06e026e205f823c08003f816c04001f8003c812406002901200800332801b80c0052024007801fc41d60be05d82dc15e0a99601f409a0300168090023c404001e40ca04101800a6c00790308178092041008c400a0041014806402200c8003f81c20d5062828013dc507b02ec1700b705782a78811e00f806402200bd5e0e003c81680b2019d5e0fe030817c0a804fbe01f40f206c02e0106f807d03c81b00b6041ee06082dc15e0a90477e02e815804101ed55054027805001ed5e0e00398182020f90788046000e106f03601a009deac7030bf02000fe07d032017809e03e01dc780bc037010007c03400ef105f02bc1540a60474a00f204901800a4048011c105d827413208c045f6b0e203f81f8020ba002d01280480140069d01ac0b603e01e00ec05401fe806c034019e0c905482281098d015c09002080c6f012804001e40ce03701800a6e8155427411e02d80f807803b010007c02d760b005782b414808caa812c09400ec07002d0148098023ac0cba1c506001840a30007883b01a00cf06082bf5418a0bc050027411997c38a0900208083601700a004c825011a08aee06282f81760b005782b40755541f80a803e00a2aa83f01c007c03055507e02780f801e,0x174516bb163015a3152614a6142613a6132912ab123811c9115810e8107810050fa10f3d0ed70e740e100dac0d490cf20c9c0c450bee0b970b400ae90a920a4809fc09b00966091c08d308970858082607f607ac071f06c8067f062805df05a0055404f0048d044e03ea035d031402a1025501fe01b50176012000bd007e003f0000))) else (if page < 17 then (0x4780b604f01f00ec04001f008f1027405d02d80f8055c4077033c1600af0424a009203801800a4047d58d621c40be05e027408003c81d00e005802a00e2f808003e81e80f204d01e6b10e201ec0e00660326362e887101e202e0165fa2e884b01580a802680f006002ae203c415e0a9bc02000f207602c0154071c401eee02f01760ad04e8250117c08d5e16004001fc0c205002680800337e03f81e80f206101f00dc03fac423c05402780ec06e02000f803ae9035412a01c00c6ae067027802200fe201f40f20760340104023800bc04f027413409804a024011910027813406002d010004401dc0c0fa07b03301900775f8aa81c4094047823003e01800a404001f00c80472f18d81740ae04f010407f978c6c5f905d02d810007a02080c0054020ff06f02ec13e09a04b023ba01600a904b821f0415a0a9020e582f01600ad052022f8a0e505e02e01600ad054ff83841820bc05d82e01600a0ba009e04c00dc02fc08cba1c502d015b1b02b813c09002080c403d8d816c0ae048010406c031c6c0ae05602400820319601b00d604d01d80c005a011e506282f01600ad0466b03341760a004e822ef008003f81e40aa03700cc600aa03801b80a404001f00c80463003801b808003e01900a0023f419a0bc04e826813208cbf00a80480104063ca0c505e02e0164094d601c5072833809dd80e505e02e81600ae056e5d0e283940ab8d81e20c105880b8051ac438807e03e01c32e87141ca0ce0276af0b003f810006102c014009e0450106af0b003f81800bf04001840b00500278104041d00b00548298111d80b005682a8119dc0e406082c015e0a904f8238109da8e826afe2c6b032e87141c97c04001f40f205f02d80f007755023c05e02780ec06e02000f80440097402000c105782a413e01cb505550480048021a242f810007883841bc0d803e81e40b604101df883b81d80dc06a03401940c505802a4118084,0x15fb1597154d150314b9141213bb136f132312b012801229121311bd113d10d9106610270fe80f910f210ebd0e710dca0d710ce40c8e0c520c230bda0b830b200ae10aa20a4909f009a4094008f708ae085707e60782072c06ed06a40665060f05dd059105520513049303f903bd0381031102ec02ad024901c90170013100970000) else (if page < 18 then (0x7101bc0d706782bc13e09ae406782f81600af0568213fc1c80be05802bc15408ee406782ec1600af04f8213880ff07e83c6000f107703501a00c506082a41090007883901a80cf0628304152084e7e1c407f03e418007e03e01c3f41f20f1072035019e0c506002c0108011aa80e406f03501a00cf06282bc10804efd07c83c41a80d00678314160084e203c415e0ad8003c41dc0d406803141600a90427882f816e0af05502a7c41c80bb05b82b4153c407c83c4180011e2027c13a099e2038413e099e2038413a099e406782c015e0ad053022fb81c80de06a034019e0c9047013bb81c80c105f02bc15a08e0427703901820be05782a411c084e4067830417c0af05482139019e0be05d82c015e084e203f41f20f1e065d02aa81a80cc064eae6870bf033810007f01f7101fe0f9078f101c209f04ef101c20d404e8267b81a80cf066832413e08e02771019a0af050027c13bdc0d406783341920af04f813b5781c80d4066032008801400600278839017c0af0548238109f20f107503a6e816c0b3ff070837c1a90007883901a00cd06082b4119e20ef07202bfb81c80be05802bc15208e0427203581a80c806282f014009f04e8253841be0d404ff0837c1a80cfe8210106081f80e4070f1077839019fd5c0e5fe0df06a033f8a0e606682bc156086fd07083741adbe0d4067827f681ac0d4ea07303938813a03681ac07c01aaa812c03600ec06002d008801788033ed073fe046af06001e40c204f026810407c03c01058010007903081540a004d0105d82c015e0ad04e8217f41cc0e405d82c015a0a4ed45a703081680b2019ea06d033819608d,0x12c3126c121611c0116a113a10c910580ff20f680ee80e780e480dd70d8e0d450d080cd80ca80c780c220bb20b4f0aec0a960a400a1009c4096b093b090b08ce086b082107be074b06f506c606a40675061105e2057f050204d304a404580429041103e203980369033a031802f602ac024602300218018b012700de0088003c0000) else (0x1abc2f012807e03e010007c035019006e030014f0235787102f817804001f40f206102a554011f6a2aa8240021da8b4e013d806482e013209604a021f6c19a0bb04e825010bc407703781a00cf063023b58871023c0e106001e408202000f80677017609d04d0264119b80cd05e02ec13a094045c001fa0fa06a82f013b6007e03e01980c804001840bc0500240082aa87141aa0ce02776b07e03e00a004d022810407c03c018008002200ecba1c506603200cbac40fe05f02a013fb81c80be05d82c015e09f04270236183800be04f00fff839019e0c105782b41091802a811407002000c805aaa050416c05002080ec06e030010004401c00ae046af0b002000c205c028011404001fe283fc1fa0f1067833009d8a0bc05d02c015c0ad042c001e20ee07203401920c506082b6000f1072033c19a0c1056eb10b003e010006102f0134040011db060828013a09404665c05d027808203fee06f03041600af050027c1099701c80c105802bc11c04101eeb10a081f40f206102080ec06fc502700c70415c09002080c7141700b705802bc1520858003f41e20e406a033018a0c105802bc152084cba1c506a833809d7403880e100f0073589740aababcba055507001e40b2019ed46af2e815562006102480c00520200088032aa047807c03b010007c02c0110058012fd174438812805c02b01500a004c82500600179600ec06002d01480440177804001e40ec06102a80e3601820a004c825011a08ae283f81f80da06082ec16e09af906a83041520410187141c80c105d82c015e0ad0476b83141700a004c8217781a80be050027c13a08e04265d0e283f819c06f017c001e20e106f033414009df107083781a80c9060828013bc20de05f02f016e0a004f8274117c20df060827f8a0d406082ec16e0a004e82678a0d406082ec16e0a004e826407555009e01f0078013589748aaa09000871427403e01e00ec06402a00d4001fe0e406a033c1820b7,0x165915bf153f152714f514d0147a143113da135a131112bb127111e611a7110010c11082101f0fd30f7d0f260e8c0e0c0db50d5f0cee0c970c240bdb0b9c0b390ad30a6d0a4a0a0e09b8092008e108a2087d082407f2078e070e0674061d05c60570050c04c3045f041603b30367031002ad023d020e01aa013900fa00bb00570000)))) else (if page < 22 then (if page < 20 then (0x17401aa0cc064030412004100e00635707141980c8d6065c06082bc08203f016007f8a0d5042fe03801a80cc06082f014009d04a02332e83301900c502a81170415e08502080ff2f02e816c09e02080ff0416e0af05482901118207f02080fe000fc07c83c41dc0e706602c0159fa0e106a03401820bc04ef141f40be05d82c813e09dd6207d03081740ac045c680f1072033c18208401b00bb8185041c807f03e81e40e406402f015008203e00975635781cffc1f20e106f030416e036e200b4026011e205040ce03e01800a4048016d5e1c40a081e40e003e01680a4027abcba01c408c01e407002000f0070027f00cc06402e815009804001300740300106b00e2833810a04ee283a816e0af053822b5787141fc0e0066032013c05f8003fc1dc0de06a02f81760b7f807b83641a80c804c5f010007d03c81ac0b804101e67033018204e0265f82aa04b02200c1026810407603000c804401d0007883901a80cf064831416008e042013b501820bb05b827808201e00e00632e871425c0fe06700f806002f013003a000ff07c83c41dc0e4070035019c0c105c02c01537e04001fc0d605e02780f80779c03de406f835018a0c10500274132084ba00c506082e016c09e04c8214039c80db06082f01760b805b826812c03a01b4001fa0e106f03501980c506082f013bc506f03041780bb050027c13b7e8ba20c102080b0051be0d4064831418209d04ce5d0e283800a204f008d4026012008a02c00e004801a00a0030012000e106082ec16e0b004ef141fa0f1070835019c0c105e02ec13b40040010407c03c0180080033e00e006903301500980480228012fc030408202c014702357871023c06102a008003e00ebc02000f207302c00e3811abc1c005f02a007eaa011402e00a004c780bc02000f804c01d740aaa007fc07803801800bc05a029010006402200e0066ae2aa071422004f01800b40400110077f03301900ba02080fc05f980c5056024011a08a880114060020008803800b6004001840bc0580278080023c0c2fc08003f81c80dc06402f00f8076037,0x17c91756172416be169b161e15d21596154a150114d21461140b13b413681302125b123611e011b0114c10d910590fcf0f900f460ee00e7c0e330dcf0d930cf90c6e0bfe0b7e0ad90a750a6009f0097d08f30875081107c5076f0723069a064305c5056104f204b3044003f603aa036b032102fc026701e70191014800f1008d0000) else (if page < 21 then (0xed61c407e03c40f0020aa811e03f8184076037010007c01c004e046af06002000fe06e03081780a004101f00c0041abc2c00fe04001840b80500278114041f20cc04801840a3c407c8330120061028fc83c41c80d0064830415fc08d5e5540e20478230061010007c032011db468706e83681ac09d02b01335887102f008003c81b40b004d02480b7b585e01fc0f804001d00b0037bf00a804c0240013c20da06c83278a0e106f02f81780b704f827411d9c0ae048023c10b740aaa13a05d01e807c03c01dc001fa0f4075838413b0007883b01a00c506082beaa044009e04d01800b40400110025d008f027813005702780f80440200077142000fc07c83c41c80e106a0330182084020f883a81c80b705802a4149740aa81c408f0470230110070827407c03801800800238d8ba21c40788240082031aa81c40940460070030014808003200ac6c0ae0540240082031008c001fa0e106f034019e0cd04cf6a358155438a0e5d5e5d02aa83800c1da8ba05550700183811abcaa80e006002000a804f026811408203e01800478817e09d02000fe07603580f8035c407f83c419e0af04fdfa2e884a01580a801c00c004c008e4068033c1820be05802bc10804ee28138093da8dda0238003f81b80ce05e02080f80780370180083e41e20cf06283041520410184001f20f1077039019a0c1054f6b0a083c41c80d4066830410007e03c81840b0050020d540880140092030014808003e0110025d02aa83e01c007803063605b02b813c04101ff141820b705782a411d7441dc0c506082bc08203ded46af2e915541300188c012407002000c804f8a09f0276b12e9155413801caa814105b014008203b01b80c005a020008803ae80304134099016804401b8209d04c823c109dac1be0d406082e00f8078ee072030417c0af054827c1090107c83040820300107602f01760b00568290117ac4282080030815009202000c80465006502280e00600290047c83c41c80d0066830415f6004001840bc049010006402397438a0ce032813afd02a013004101cde0100079034015408a038,0x17e8179c171c167515f515b9156f1519148c142613a61340130112d21261122511bf1175111e10ab102b0f930f3d0e890e300db00d570cf30cb40c750c360b820b110ac70a5409e409c1099c091208af084b0797071706cb067f063505dc05900546052304e4044a03f103b5035c02f902af025901e6018f013900d5009600570000) else (0xed60fe07c03000dc05e02080f006fabc23c0e006a015009e03e01b80bc04001f00cdf807202bc1560a701600a32e02e816c04101fd550e28214098048be05d82c815e09d04580eb2f17e41740ae02080ff8a0fc07c02f01700b2042e3605702b013c04101f80b3fc1c80cf05b82c015e0848003fc1f20ee07203781a80af04fd540a082100bc04f022810406e01f00ceaf070017c0a804f00ff0235781840b405902280672e87141c005f027807e5803c01800b404801b005dfa2e8871425812805602a0078038018008f2e033c18a0b005782b4074036cb80cf06282c015e0a904200e806d0404397438a0f1068833c0c1ac4cba1c50bf033019008003f81f40dc04f01f6b10e20504100079038010407c03001680a6020f807883901c00d4068033c19a0c806002bc1520a004e8264109e20c905b02bc1520a004f027413336072033c16c0b005782b413e09904b821008203b01bf2033c1960ba05802bc1580a9047021357974038a17c07002000fa07903501980c005602080738a0ff06782bc14009f04e82677018a0bc050027410be20e106f035418a0a0d121c40a083c41c20d005802000f407902781072f83f81f80f8064017808203b01be5f0a0833810005e02a01072e07142740ba05b01e807c03c00d55406002000d806802080f806002d01480925807b03580f006002d0126002000ee06702080f807803001480935887142020fe078839418009002080f8041ac42fc16006a02000fe079032018409e04501f0083b81c80c105782b413e084e205e00fe07903a01600830107f03e81f00f407883801b80c005df6b0e204d81fc0f801f009802d5f806e01f00b8028009d80e106b034019a0c404646008a037010007c032005d5e5550e283801980c8030555066027809801eaaa0cc0640130091c507f83b81760b005782b72e87141980c8002e340e203c405c02caa812801c00dc0600290120044014004d5c5d00e2035419c0a804c0104052012008f4107c03800f0060e20104062011f805b82700f004101f00700239e0c906002f81760b705782b014c09904802133c1920b7057826411c087bf45d12aa04b02500c005f02c415e0ac04700f007603801b80c0052011e0465d2aa0714180080030814008203e0180080023c407f03e00fc07800e0060021c407c83c40fa020,0x1a741a011967190e18cf1890183a17ee1797173e16e8167715f715ab1552150614af142213bc1349133512e9124f11c210e910790fc70f4a0e960e320de90da00d060c930c3a0bc70b3a0ae30a6609d9093208dc0885080707a1075506ff06a8064f061005d1057a053b04fc047c03ef03b00380031d02860230014800a1003d0000))) else (if page < 24 then (if page < 23 then (0x1fa0d806a8334192094ba0555002e360e203c405c02c0145fa0e203c415e02c0145d02aa802e44083dace821c40bf05f02740f80788380100079030016c07c02abf41c40a083c41c00af04e02000f206002b00f807003001000700337809402dc10007903a01a007003701800a4049b40d406482dc13209404476b0e204041e20e10104001c20d5068031414009ee203fc1dc0d4068033c19208e0426282b01500a5fd06d831417609d042eb02e884b01980ac05400f006002aed617807f03e010007403400dfb585f01f80f804001e80b803cbf00ac054027810005e02080f80780160077f83c41ca0c506082c015f97438a0ce064013b2e8330190061028813fe41e80f106c02d81600ae0548293811bb4cba1c50b0038010004f010006776997438a0fc07c03801800ae04f026010007802080f8071fa0f9078833413be20ed06a032018a0ad0424001e20d4068033c18a0b005482132f03c41c80c105802bc13c08e02080ffb81c80c105d82c015e08e0426b132e95501980c804202000f206102f015009e03e01b808003e004ff07883501820af050027c108041fe07c03c41dc0e807003501a00cf0628300160084d6216007c02000fa06102f01400418d815c09e04e010407e01cd6265d0b0033019008003c81840bc054027808003fda8d5e65d2e807141f00e004f026010005002780f804001fd626af0be05e023c0e006a02000fa07902a013c07c03c01c008003e00ed606af32e974038a0e006a030013c09804001f40f204101f007f5785041c00d4027811407c038010007c0320160077f83c41c80d406082f816e09ff1072030416e0af0470213fc1e20e406803341820b0054eb032e87142c008003c81840bc04f0260083579740afc55508c03800f203801000665c04f01f00c005e023aa811e02f013c07c037010007c014004cba1c507f017c09e01fff07883901c20cf06282c015a084ba0555039f1027412c03580f806002d012006b8814104001f40f206b01f006b811abc38814104001e40b404100cea033c1760af050027c13208eff072033c1760b005782136183f81c005f027807f5783f81c00a802f815009e028cb80d406782e814008402080ff2e04001fe0e406f035017c0b0057827810004101865d2e807142c00f80700278130080030814009e020c505e02e814009e04e8217fc1c20d406803241820a004ef141be0d405f02f01760b805beb10b002000c2058028013c08a020,0x1be51b9c1b771b2b1adf1aba1aa519e419091871181b17cf1778170716d8168f161c15b6155014c3146d142e13e2137212f2123111f5119f112e10ae104b0f700f000e5c0de90d900ce90c280b400a7209cb0968091208af082207a2075806d8068c061c05f70586052204af044c03f603aa034402de02370190013a00d700730000) else (0x6b00e283540980488003f41e20ee07203401980b005602a758071410a04c0246ed07f03f01c00cf060014409e04101f00dc060011cba1c508003f41e20e406782c00e004c0246b00e282140a204f008e5d0e28354098048d626362aa871419e0b704f81c005c02cd6214104001fc0f205602780ec06e019ba01c509b02d813007f03c810407c03b01b802800955438a0e50260122aa87141aa04c0245550e2844009e04101800172e03781a80c105d028013e04101f80dbb587101c207801073e2d3c001f20f106783141600a9e066362fc85f81c80e005f82bc13e08003901900a804f01f00efb59c08d5e17e0bc05801fc0fd070030017808003c815007c03b01c00dc041ac4cba5540e283901aa08404001fc0bc05402780f806e02000fe362fc839019e0b0057821008203f01df03358197438a17e07c83c41c00c0057827c13208002080f8077dac1f20f107703901bc0d4057827c0fdc506a82e01500a004c8242000fd07c83c41c00ce062830415e0908003f41e20ee072035018a0c10568213f813c07e027804401e004e283fc1fa0f106782dc13f97438a0f106082e016c0af054827c0f1ac0cba1c5078830415e0a904feb032e87141e20c10578138083e20cf06282dc1600af05682a7589748aaa09800c6b032e871419e0be05802bc15bac0cba1c5078833c15e0ad05482672e87141fc0fc07883801800b005782b410004101f00f0076011d620fe07e03e0180080027811408203e01e00ee7413607f83b819e0ba05b02c015e09f02080f807803b01beaf07f030017e06102f813c083ac0cba1c508803c41900c005782b415204c018008002200ee283c419e0b705782b413fe20cf06282dc15e0a904ff141820b705782a413f9e0c505b82c015e0a904ff6a3579748aaa09e00f5550e2833818204e0267f83f41e20e406a03141820b005782a4109c507003540c004c02465d0e2833818204e0267141fa0f1070833c082031008df80a002000f206102080f8079ac0bf45d10e205e025010007883b01c208003c81d009803801800b8049abc38814104001f40f206603200f80440130050013b5174438807001700b35885041f80790308104076037ed45d10e201c0082031cf06482dc15e0990438212e8955038812e09604a01f00780380104058011ed45d12aa071025c12c03800c0050011eac7030e205041f0080038019807c030016809802dc0c38813607c01f00e003e013005b8812e09403e01c0078038018006002c008eaf0e2050410006102d014008203c011f6906a82f01700b205202640f8078,0x1d3f1d001c821c431b9c1b0f1ac31a841a04198418dd189e185f180617861747172f16d8160a1515144713c712f91279122211a4112610d010790ff90f930f2d0eca0e8b0e250db20ce40c4a0b8b0b250a640a0d09b7096d091708cb087f07f507ab075f06fb069505ad050604ba0454040803b20318029801f1017e00f300730000)) else (if page < 25 then (0xd6065d2e807141c00c004f020008203e0180047e41e20ee06a03401980c50568210023ac0cba5d007703501a00cf066032418a09f047023011001c00c65d2e8071423c0e004f013c07c022010003801a009ba011007c03801a80c104e814009e049018008002200ebf01c507e83c41c00d40668300108080028013c09204101f00c002200ed5e5d00b004401f80e006a030413c08003c813408a04101f00c002200ee0465d0e285801c008002780800337e02500f107703501a00c8062830416008c04201040700300160023e01c00d4064030417009d04c8223c41d80e406a033c1920c505682a4109ac0bf45d12aa07142200f104e813c0980300100046e8155438a0e0028813c02355023c05e02280f804001f0070034013fa0d4067832413e09d04c82135819741fa0d4066027c13a099e2850010004f02080f8070030e046b00e285801c009c04001e4082011e046b032e87142c008003c818409e020e203c415c080020eb10e205f02f013a08003fc1e20e106782000fa07901c4001fa0f1072838417609daa811806782f816e09f04e826812a03801b8080032011e203d014809d04ceb10bc04a016e08003c81a806e030014eb10e204781c20ac02080b0021ac43881410788184083ac4ba01c40a083c4082030d5e5d00e202781000610278104061da8d5e5d00e203801000790278104061c08d5e1c404001e40c204f020806402355022006102480c005a02000f8047b518d8ba21c409704b025011807882780700300100078032011e203fc1e20e4070833f811abc38811e030815009e02000f80475787102fc17c0bc04a01fc0fc07c038018008001f00c0052020008f1028208003c8124060029008dd00e2035c1a80cf04f82000a004902080c0023cfc3880fe07e03e01800780100046aa04780bc03b01b808003e0110027101dc0d4068033c17c09f04e821208077c41ca0c806283041520980480213b51abc258128037819007803801800b40520248f015c09e03e01b808003e011ba0555060027809e04101f00f007003001165d0e283fc1e20e106a813b2e87141aa05102780478a0ff06a030417c0bb05b827c06d7e438a0df06a030415c09e02080ff58071419c0c10270133b51abc18008003f81900a804f02080f807803001680a4049e20ee05f02ec15e0ad01d4001fa0f907883901a80cf06282ec15e084e2830417c0bb05b82c815c09f04c80db58197438a0f1070830417c0bb05b82b813e094d621c50a084001e20e4068033c1820a904001040619e0c505f02dc1600af054e5e2fc839019e0b004f821007402ec6855407883901820bb00f804401f97438a0850260122000f1072035019e0c506082b4109ac42820fc07002000fe07902080f3c41c80cf06082ec15e084,0x1f641eca1e4d1d7f1cd81c241b3c1a5419e1190618961819177217191699163615d0156c14ec146c142f137b13241270123311b3114d110110a810350fb50f350ec20df40daa0d2a0c4f0beb0b510ade0a6b09fa09e6097608dc087807eb0792074606d506620616055504ff047403f6035c02b5025f01ec0179013a00c900560000) else (0x6b12e805042200f107083781a80c506082b813a04f02280f806002e010007c02200ed620f1057027810004e02080f806002ef1057020008203e01800bc023dacba00f1070837c1a80c5060827813a04101c8063b598d81e20e106f035019c0c506082b813a04101c80638a100070835418209e04e820009e04101f00c002200ed621c507883841a80cf060827410004101f00c35803c415c08002080f8060011d6065d0e283c41c20de06a030413be20ae04f820008203e01800475897e4aa80f105e02b813e08003e81900a804101f00ec06002f0070012e807141e20e1060827c13a018f106002b810004101876b0e283c41c20cf057010407fdaccbc0f1070833c18a0ae04f810407f55023c05e01f00ac04e02000f8038009dac1f80f804001b00b804101f00c2f008003e81e40d0058020f8838015c08002080c3b587141820ae02080fc021744aa81c50bf83f81a80c1057020009e04101f00c001d97438a16007002000c2055027808358974038a0e0060827810004d02080c0023740aa8110070035018205002681040600110076b12e807142820f907003501820800278104060011d625d00a0830413a08003f818408a03e018008003e01100765d2e8155038a0f106a030409c04c00e00632e83c41a20cf0260122820c104e82640bc03e018008003e0110077c83c41aa0c506002b813a04101f80475019e0be04f8274132084d6265d0e283e41e20dc06c035018009d04c8230110084040017808203e01800472e87141c00c004001840aa04101f00c3e41b009f04e8264111ac4ba016004f827411808003c81840bc0590280082e804401c00d4060814008203000c003b8a0e50700180098048ed46af2e805041c00c104e815008a03e018008003e0110075d02aa03b81c80d4068033c18a0c10420138038018ed616007c831418208003081780a004d01076b07883b81c80de06a02f80fc078,0x15cf14c0144013dd1336128211d0113610d0105d0ffa0f120eac0e630dfd0d7d0cfd0c8a0c330bea0b910add0a6a09dd0943089c07db074e0702067705fa05a404a2042203d9033202b2026801a7010000730000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1641 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10882 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000100000002000240100022000040002000000000000000000080204001400180024000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10883 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10883 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10883 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10883 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10883 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10883 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10883 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10883 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10883 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10883 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10883 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10883 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10883 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10883 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10883 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10883 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10883 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10883 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10883 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10883 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10883 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10883 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10883 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10883 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10883 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 41, refAt (1600+i.val)<10883 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1641) : refAt i<10883 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10883, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1641) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10883, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1641
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x718012801c6136e007182bd801c6120a007182f7801c6071a007181c8801c60266007180f6801c604820071811f801c6122600718488801c61532007184fa801c612c200718345801c60e0e00718036801c618be007184cf8332200db007f0036c021400db049f0036c32cc0979006784db8019e0af6006785ba8019e0dea006781c48019e071a006781c88019e185a0067856c8019e0f16006781c98019e071e006781c58019e0c6a006780998019e068e006780f68019e04820067811f8019e1472006785ab8019e173e006785028019e1036006782ef8019e089a006781b88019e1222006785828019e1352006780478019e13d20067852b8019e0446006781d18019e0c62006781d08019e0492006784f08267a00c300390030c2dd400c306f50030c0e2400c3038d0030c0e4400c303950030c30b400c30ad90030c1e2c00c303930030c0e3c00c3038b0030c18d400c301330030c090400c306a50030c1aa400c307230030c330400c309b50030c088c00c308b30030c229c00c306310030c245400c309b70030c0f3c00c3099f0030c009400c3007f0030c021400c306c30030c2c9400c309bd0030c127c00c306dd0030c20141965004d862c80136195a004d865c801360046004d85ba8013615b2004d83c5801360726004d837a801360712004d81ee801360072004d81c6801360722004d861680136071e004d81c5801360c6a004d809980136068e004d80f6801360482004d811f80136143e004d848680136135a004d8489801361222004d86608013607ae004d84d7801361532004d84fa8013612c2004d821080136120a004d8344801360af6004d865e80e8200730b75001cc1bd400730389001cc0e3400730391001cc30b400730ad9001cc1e2c00730393001cc0e3c0073038b001cc18d400730133001cc0d1c007301ed001cc09040073023f001cc1b6400730355001cc0d6c00730189001cc061c0073078d001cc1c04007307c7001cc1a3400730633001cc2a6400730961001cc044c00730921001cc082c00730849001cc308c00730421001cc17bc00730905001cc10c4007309ab001cc280c00730c5f001cc1c1c00730085038d4008e195a0023865c8008e03da002385ba8008e15b20023862c8008e0f16002381c98008e185a0023801c8008e0426002384f68008e0046004d81ee801360a62004d81c4801360722004d837280136068e004d8099801361086004d80268018614520061842880186086a00618199801861216006184d18018606460061858180186122200618660801860842006182bd801860746006184e58018613ba006180ed801860f5e00618238801861392006181ae8057a009b0c2d0026c2dd4009b0ad90026c1e2c009b03930026c0f74009b03890026c1b94009b08430026c04cc009b03470026c14c4009b03910026c084c009b01ed0026c0904009b023f0026c287c009b090d0026c26b4009b0cbb0026c090c009b09130026c2444009b0cc10026c1a84009b03d70026c07f4009b0a990026c24c4009b03330026c243c009b0a650026c168c009b01810026c298c009b01590026c055c009b081f0026c0eec009b0a690026c1504009b000f0026c2494009b004d024d4008e19720023801c8008e00e2002384f68008e00ea002381098008e195a002380f68008e16ea0023856c8008e18b2002383c58008e0726002381c78008e185a002380338008e00da002384108008e00460061826c80186068e0061809980186108600618030809c60dee02718514809c610a202718373809c6137e027181c8809c60666027184d1809c6160602718660809c602b2027180ab809c6122602718488809c60842027181ec809c615de027182bd809c6131a027181d1809c6002e027184ee809c604e2027381398194e016e07ea8030c316400c30cad0030c32e400c300390030c136400c308430030c04cc00c303470030c01b400c308210030c008c00c3023f0030c090400c302430030c019c00c300610329c01c40ca700750329c084c0ca701ed0329c2dd40ca70ad90329c1e2c0ca7090d0329c26b40ca709130329c24440ca70be50329c1a840ca70af30329c26240ca70cc10329c0ccc0ca7090f0329c29940ca703890329c27740ca70b2f0329c194c0dc306e1048fc298c123f0a17048fc24c4123f0cbb048fc30ac123f0157048fc07c4123f053f048fc274c123f0541048fc16d41319084380998210e068e084380f68210e16ea0843856c8210e0f16084381c98210e04820843836c8210e0d4e084383808210e0f8e084384288210e0666084380ab8210a09b3006d026cc019c09b309ed026cc084c09b30b75026cc2b6409b3078b026cc0e4c09b3038f026cc0e2c09b30c2d026cc1b9409b30627026cc0e2409b306d9026cc0e3409b306a3026cc2bcc09b30391026cc307c09b30323026cc0e8c09b30c13026cc15ec09b30421026cc1a9409b304d906084208603da082185ba8208615b2082183c58208607260821812082086185a0821850f8208614720821859d820860dee08218373820860266082181c8820860712082182ef8208616d20821860e82086198208218488820860842082185ab82086196e057a801cc32b400730cb9001cc07b400730b75001cc2b6400730c59001cc1e2c00730393001cc09040073023f001cc30b400730cbf001cc330c00730421001cc15ec00730ccd001cc0f7400730389001cc1b94007306e7001cc333c00730243001cc0084007309b7001cc331c007300390410c317c1043099f0410c332c1991003981c9800e607ba003981c4800e60dce00398010800e6068e00398498800e60a62003981c8800e60bda00398120800e6047e0039803c800e600fe003984c2800e619a200398111800e611660039864c800e60af200398251800e60dda0039852c800e603f600398017800e6005a003980ff800e60a9e00398207800e606660039801c82086006e082182b28208607ae082184108247e1342091f84d88247a19a300790668c008419a1) (ReplayFast.packedGroup 3 0x3981a3800e6195a00398120800e60072004d8026801860c66006180308019e0842006782f58019e0daa006786628019e120a006782bd8019e136e00678033801c6004a00718038801d6044600758459801d6122a00758654801d6074600758253801d609520075803a8024618be009184cf80246042200918163802460c62009181d880246142a009184d4802460ee60ad4803ac090400eb023f003ac021400eb006d003ac02440d21007185ba801c615b20071862c801c60f16007181c9801c600460071837a801c60712007181ee801c6071e007181c5801c6009a00718319801c6195a0071865c801c6007200718030801c60842007182f5801c60daa00718616801c60c6a00718662801c600ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f5001cc18d400730389001cc0d1c0073038d001cc0e44007300390026c084c009b0cab0026c210c009b06a30026c2bcc009b057b0026c0ccc009b0b030026c10841981003985ba800e600460039837a800e60712003981c6800e607220039856c800e618b2003983c5800e60726003981ee800e6197200398616800e6071e003981c5800e60c6a) (ReplayFast.packedGroup 1 0x11c2dd400470ad90011c31640047078b0011c0e4c0047038f0011c0e2c00470c2d0011c32b400470cb90011c008c0073))))
def a0 : List (Nat × Nat) := [(17,0xf10570200082030), (54,0x155028206e02f00f806002f010007c01c004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x159818680566129e01598308805660c7e015980918056603a2015981d8805660926015981d08056601960159811081c6202af03af00abc0d2402af089900abc04cc02af04e500abc0c7c02af024100abc2dd402af0ad900abc0d3c02af076d00abc2d2c02af035f00abc13dc02af082300abc283c02af0ab300abc048c02af084d00abc212c0ec9013b81a4804ee0482013b818b804ee067a013b8095804ee108a013b8455804ee1232034e8099c0df40267044d0099c0684026701cb0099c228c0267076d0099c1ae402670091044a4044e16ea0113856c8044e18b2011383c58044e0726011380118044e1072011385268044e185a011380288044e07ba011381c48044e0dca011382728044e06920113818f8044e009a011383cd8044e07220113849d8044e075e0113849e8044e041e011381208044e0d4a011383918044e0d7a0113820f8044e1146011383108044e0396011383768044e0d72011381628044e112a0113852a8044e03220113841d8044e02260133858f804ce114e01338048804ce0eda0133841e804ce108201338590804ce0af20133803f804ce007e0133803b804ce0fd20133815d804ce043a013382aa820b202270b750089c008c0227079b0089c0e4402270c590089c1c8c0227093b0089c0ebc022708a30089c0134022702410089c1a940227041f0089c2b640227078b0089c0e4c022708390089c293402270c2d0089c0144022703dd0089c0e24022706e50089c1394022706bd0089c072c022706b90089c2254022706210089c1bb4022702c50089c083c0227073f0089c31f40227093d0089c1ab4022703490089c0e54022703990089c0fec02270b3f0089c227c022700910089c1db40227083d0089c2d3c02270b370089c2ccc0741009180c880246063e009180cf80246108e009183b2802460ed60091842580246027604568026c2dd4009b00230026c1e6c009b03910026c3164009b093b0026c0ebc009b0ad90026c1e2c009b03930026c20e4009b093d0026c083c009b038f0026c0e2c009b02410026c08fc009b0c2d0026c086c009b09f90026c062c009b01870026c1a34009b08a30026c1084009b057b0026c0134012305dd0048c2b5c01230b1f0048c0e8c0123095f0048c0244022706f50089c18d4022709050089c1d340227031f0089c042c0227083d0089c2f640227083b0089c238c022703350089c2954022700c30089c0f5c022706d70089c0734022702c90089c0724022704270089c07a4176d010b80e18042e025e0ac28048c3164012300230048c24f40123021b0048c2dd40123079b0048c0e440123068d0048c10840123057b0048c09040123093b0048c0ebc0123020f0048c27e40123023f0048c062c01230ad90048c1e2c012303930048c20e40123004d0048c177401230b1f0048c0e8c0123095f0048c1b54012305eb0048c0624012301870048c258401230b9d0048c1b8c012303a10048c0ec4012302cd0048c0b1c012309e1003b4013618b2004d85ba801360046004d83cd801360722004d8346801360842004d82bd801360482004d811f80136030e004d80c4801361532004d81ac8013606b6004d81aa8013606ae004d80c58013613f2004d810d8013615b2004d83c5801360726004d841c80136127a004d810780136071e004d81c580136185a004d822380136009a0091837a802460c6a00918482802460e9a0091818f802460122010b83188042e00ea010b841e8042e0186010b841d8042e16a6010b85a180ec20187031f0061c0d2401870a550061c13bc0187074b0061c044c0ec9009185ba802460046009183cd8024607220091862c8024604820091811f802460312009180c38024612c200918346802460bde0091849e80246084200918026802460896009183838024615b2009183c58024607260091841c80246185a009181c78024607160091831a802460692009185aa80246088e009182bd8024606b2009181ab8024604360091849d80246058a009180388024601c2009180858024606f200918166802460742009182148024603a20091823a8024603c60091811c80246094e03a28038c2b6400e30b010038c01c406d50075819e8018200e30b750038c2b6400e304cf0038c030c00e302470038c033c0ac9004d862c8013616ea004d8011801360f36004d81c8801360d1a004d8210801360af6004d849d80136075e004d81078013615b2004d83c5801360726004d812080136149a004d8026801c60762007183d882f7a009b0ad90026c3164009b00230026c24f4009b021b0026c2dd4009b079b0026c0e44009b068d0026c111c009b02410026c08fc009b01890026c061c009b0b550026c2a64009b078b0026c0e4c009b00510026c0f74009b03890026c24c4009b05a30026c20e4009b03570026c0d54009b035b0026c30b4009b06e50026c013400e306ed0038c293400e3033d0038c018400e3083d0038c019c00e3018b0038c27e400e30b9b0038c2d0c00e302c90038c153c00e308e301eb4019e00fe006780708019e0af2006782518019e1306006781b58019e05ba006781718159200c303490030c04ac00c306d30030c044c0f11004d85ba8013615b2004d862c801360f16004d81c9801360046004d841c80136185a004d80288013607ba004d81c4801360dca004d81a480136149a004d818f801360f36004d81c8801360d1a004d849e80136088e004d8210801360af6004d849d80136075e004d811f801360482004d80c5801361146004d81ac80136030e004d81ad8013606ae004d84fc8013606a2004d810780136058a004d801c8013600ee004d815d80136059a004d8164801360d92004d81d08013604fe004d82148013610ce004d847180136110a004d80f1801360f62004d83b2801360276004d80c980136038e004d826f811ea00730241001cc08fc00730189001cc061c00730b55001cc1a3400730447001cc038400730983001cc0dac0073068d001cc086c00730a0d001cc030c00730bf3001cc033c0ac9) (ReplayFast.packedGroup 4 0x1ef0113007bc2dd401ef0ad9007bc316401ef078b007bc0e4c01ef0023007bc20e401ef0a4d007bc30b401ef0051007bc0f7401ef0389007bc1b9401ef04e5007bc0d2401ef004d007bc1e6c01ef0391007bc24f401ef020f007bc177401ef09a7007bc056401ef083d007bc2b8c01ef0021007bc03dc0303015f00c0c0cfc0303033d00c0c0cd4030306ed00c0c2c240303083b00c0c037c0c81015f81208057e108a015f81a78057e129e015f8471819ea01ef0c59007bc008c01ef093d007bc2dd401ef0ad9007bc1e2c01ef0393007bc013401ef0113007bc177401ef0159007bc20f401ef0021007bc1e6c01ef0391007bc269c01ef0421007bc15ec01ef0839007bc293401ef0c2d007bc014401ef03dd007bc0e2401ef06e5007bc139401ef0395007bc0e6401ef093b007bc0ebc01ef020f007bc090401ef037d007bc113401ef01a1007bc188401ef01cb007bc31ac01ef08a3007bc31f401ef073f007bc1bb401ef0b09007bc08bc01ef03b1007bc0e8401ef02c5007bc037c01ef00f700afc041c02bf02cd00afc179c166901598210805660af6015985ba8056615b2015983c58056607260159841c80566149a015986168056600a2015981ee805660712015983728056609ca015981a480566063e0159849d80566075e0159849e80566041e01598120805661132015980998056602760159837680566058a015980ab80566061e))
def a1 : List (Nat × Nat) := [(28,0xcba1c50a083541000610278080032011), (38,0x1e20d5057020008203e), (48,0x6e03601700ad04f8274132094), (51,0x6b10a082000c205e02a014009e03e010007c02200e), (56,0xd62160066032010006102f01500a004f0228104032010), (58,0x6e036015a0a904f8274132094), (72,0xee074039c1bc0d006783241780b005682a411c084), (97,0xf107202dc1600ad0548274132084), (123,0x3c41c00ae040010407c011), (133,0x3c41c20d5067831413e09d), (137,0x1ac01e20ae040010407c011), (153,0x38a0f106f033c1920bc05802b415209f), (157,0x38a0d406603201600ad054827c13a099), (171,0xd621c507883501800b005702b415209f04e821008203e), (175,0x7141e20d406603201780b805802b815a0a9)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93b0012c1e6c004b08390012c0ebc004b03910012c0094007f0213001fc01bc007f004f001fc0f74007f0389001fc20a4007f06f5001fc1b94007f0349001fc1394007f003f0026c013400a309f50028c1af400a3015f0028c108400a303c10028c0c9400a3033f0028c0cf400a303350028c15ec00a306ed0028c19f400a306a10028c28a400a303b10028c0e8c00a309e70028c08e400a301df0028c078400a303a10028c14dc00a30cb70028c08fc00a309a70028c177400a300cb0028c2c0400a301070028c03440a2d004d818f8013616ea004d856c801360f16004d81c98013606fa004d80d0801360396004d807b801361146004d835c8013614aa0a28801fc30b4007f0b75001fc2b64007f0c59001fc1e2c007f0393001fc008c007f0025001fc013c007f03dd001fc0e24007f06e5001fc1bd4007f0829001fc01cc007f079b001fc0e44007f093b001fc0ebc007f0839001fc24f4007f020f001fc0904007f023f001fc27e4007f018b001fc1a9c007f0187001fc1a34007f0c21001fc325c007f08e3001fc0cd4007f00c3001fc1084007f0851001fc0f5c007f06d7001fc1bb4007f057b001fc32d4007f0065001fc08ac007f03b1001fc1774007f03a3001fc032c007f0447001fc2f24007f0619001fc0c1c0741002585ba800960046002583cd8009607220025862c800961276002581d78009615b2002583c58009607260025841c80096127a0025810780096071e002581c58009604820025811f80096185a002580268009600a20025837a800960c6a002581c4800960e9a002581a48009609ca002581ee8009600ee002580d180096114e00258012800fe13ea003f835e800fe1532003f80af800fe0842003f8482800fe025e003f8344800fe067e003f819e800fe066a003f82bd800fe107a003f8318800fe1076003f81d8800fe0d16003f8320800fe0fce003f803f800fe007e00df81d18037e0fd200df80f28037e043a07ae8012c3164004b0b750012c008c004b093b0012c0ebc004b00770012c068c004b0ad90012c1e2c004b03930012c20e4004b00510012c1bd4004b074d0012c0c7c004b03890012c0f74004b0c2d0012c0e3c004b038b0012c18d4004b03490012c0134004b079b0012c0e44004b093d0012c083c004b02410012c0df4004b044d0012c1884004b01cb0012c03dc004b08a30012c2c7c004b06310012c1ae4004b073f0012c20f4004b0b210012c2954004b0025006fc20ec01bf0641006fc01fc01bf003f006fc0fc401bf07e9006fc17f401bf021d006fc18ec0f39007785ba801de15b20077862c801de0f16007781c9801de00a20077837a801de0712007781ee801de00460077841c801de0e9a00778616801de071e007781c5801de0c6a00778272801de069200778026801de0f36007781c8801de072a007781cc801de127a00778107801de04820077811f801de022600778210801de0bba007782bd801de02ae0077841e801de15c60077803b8037e13ea00df80af8037e067e00df819e8037e066a00df81d88037e0c6200df841d8037e167200df806f82bf200ef0c59003bc2dd400ef0023003bc1e6c00ef0391003bc24f400ef0ad9003bc1e2c00ef0393003bc055c00ef083d003bc2b8c00ef0113003bc108400ef057b003bc014400ef038f003bc0e2c00ef0905003bc20e400ef06f5003bc1d3400ef031f003bc24ec00ef03af003bc083c00ef023f003bc0df400ef044d003bc068400ef0621003bc072c00ef08a3003bc1cfc00ef0631003bc1ae400ef03a1003bc0b1400ef0a55003bc0b3400ef083b003bc2ba400ed015780898055e0842015782bd8055e0bba015785ba8055e15b20157862c8055e0f16015781c98055e00460157841c8055e00a20157837a8055e0e9a0157818f8055e185a015781c78055e07160157831a8055e09ca015781a48055e009a015783cd8055e07220157849d8055e075e0157849e8055e041e015781208055e047e015780ab8056601ee0159818780566061a015984a78056613ea0159809d8056616aa01598228805660c7e01598091805660bf2015983188056600e2015981178056603a2015981d8805660926015980838056607420159811081ef202270b750089c2b6402270c590089c1e2c022703930089c008c022708390089c0144022706f50089c1d340227031f0089c0e24022703dd0089c30b40227038f0089c0e2c022706350089c1394022703490089c01340227079b0089c0e44022703950089c0e64022703fb0089c24ec022703af0089c24f40227020f0089c0904022706a50089c1a5c022707230089c1af40227041f0089c228c022706210089c072c0227073f0089c18c4022706b90089c29540227083b0089c03dc0227083d0089c2bf40227007f0089c037c022703f10089c2d44022702cd0089c0e840af500f7844c804ca00a3004d0028c2dd400a300230028c1e6c00a303910028c316400a3093b0028c0ebc00a30ad90028c1e2c00a303930028c20e400a3093d0028c083c00a302410028c08fc00a30c2d0028c014401ef0a4d007bc0f7401ef0389007bc1b9401ef0349007bc139401ef0113007bc108401ef057b007bc03dc02b30b9d00acc0e8402b302cd00acc04bc02b3083d00acc008402b3015900c0c27d40303015f00c0c1a2c0303021100c0c0cf40303033500c0c01dc030306ed00c0c20ec0303007f03204056616ea0159856c8056618b2015983c58056607260159801180566041e0159849d8056610720159802680566149a015986168056600a2015981ee805660712015983728056602260159807b80566025e0159841e805660842015982bd80566075e015985ce805660742015981668056603460159849880566063e015983cd8056607220159849e8056604820159811f8056606fa01598226805660c42015980e58056611460159858f805660dda0159835c805661642015981628056614aa0159803b8056615d2083a8097c0d24025f02410097c04bc02b3015700acc169c129d) (ReplayFast.packedGroup 3 0x3f8094800fe0caa003f809e800fe03e6003f8215800fe0cce003f80b1800fe1866003f84b4800fe06c60aaa8012c0e2c004b050d0012c2384004b0a8f0012c0ea4004b0ad90012c0eac004b04eb0012c0204004b007b0012c0e94004b02c10012c008c004b07250012c21b4004b08e90012c108c004b08690012c0e9c004b0c2d0012c1b94004b0a8d0012c0f64004b0025001fc1894007f07f9001fc1484007f00cb05b840096066e0025818c80096035e0025808e8009612ea00258230800960b7a002580f9800960eca002583b8800960bc6002580a480096040a07a88011c30b400470b750011c2b6400470c590011c08fc004702410011c1e2c004703930011c008c004b020f0012c24f4004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe10026c020c009b00810026c01ec009b057b0026c24b4009b03d50026c00fc009b03bd0026c02f4009b08650026c0ed4009b07390026c032c009b052105bc400fe0342003f851f800fe09ae003f81d5800fe0246003f818e800fe0686003f8470800fe0e4a003f81d4800fe074e003f845f800fe0376003f81f9800fe12d6003f83b7800fe0eca) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa3f0026c0e6c009b03970026c0e4c009b038f0026c0094009b08df0026c1bb4009b050d0026c2384009b0a8f0026c0ea4009b0ad90026c0eac009b04eb0026c03d4009b) (ReplayFast.packedGroup 0 0x26c0e64009b03fb0026c16bc009b088d0026c008c009b))))))
def a2 : List (Nat × Nat) := [(17,0x7882b8100041), (18,0x17e83880f1070035419209f04e0200082011), (31,0x39f87102f011807883b81c00d506783341920c0057827c13a0800308080032011), (38,0x1da8d606872e807101e20ee070035419e0c904f8200082011), (123,0x38a0f106a033c1920bc05802b415209f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3430026c0e9c009b03370026c06bc009b00730026c01bc009b00250026c1b9c009b03a90026c2b64009b04eb0026c037c009b039b0026c0e5c009b03930026c0e3c009b021b0026c1434009b08e10026c2a3c009b01050026c03d4009b00830026c0204009b007f0026c21a4009b03a50026c0e64009b004d0083c0ec4020f03bd0083c0e84020f08750083c0c14020f00fb0083c0174020f00770083c2de4020f07cd0083c1e64020f07510083c1cd412f90077800b801de01ce04648039c0c7400e703630039c06f400e704050039c2d940919006f80d7801be063a006f81d5801be0686006f81d3801be0376006f80c1801be091a006f84b5801be065a006f82df801be171e07648026c0e64009b03fb0026c06bc009b03a70026c0cdc009b0c2d0026c1b94009b031d0026c0eac009b03430026c0e6c009b03970026c0e4c009b038f0026c086c009b03530026c0d44009b0a8f0026c0e94009b02c10026c1c94009b08e90026c1434009b04230026c21a4009b03a90026c2dd4009b0ad90026c15ec009b04450026c24b4009b09950026c0f54009b09990026c30c4009b01f90026c007c009b001b0026c07bc009b0a890026c0ee4009b0a8b0026c0814009b015d0026c180c009b04610026c2de4009b01f30026c004c009b05050026c1354009b005b0026c02f4009b051d0026c0ef4009b0a6f04b54009607520025856c800960756002582758009601be002581cd80096072e002581c980096071e002581c5800960436002582868009611c200258547800960212002580828009601ea002580418009601020025803d8009600f200258011800960e4a002584368009611d2002582118009610d2002581d380096041a0025803980096004a004d818e8013611be004d8026801be0712006f8438801be07b2006f81c6801be0722006f81ca801be0732006f8037801de079e00778083801de046200778457801de03ae007780c2801de06ca0077861c801de0226007780de801de00ee011d824680476043a05208089c1434022708690089c0e9402270aff0089c17640745010781c48041e071a010781c88041e072a010781cd8041e072e010781c98041e071e010783ab8041e01a2010781de8041e16c20107842b8041e0412010780fc8104a00df08e10037c0eac00df03a90037c28fc00df01d90037c164c00df0c390037c058c00df03630037c06f40a31004d81d48013615b2004d81d58013609d6004d806f801360736004d81cb801360726004d81c780136004a004d846f80136063a004d810d801360a1a004d8470801360106004d80408013600f6004d80118013610da004d843480136074a004d8106801360dda004d802880136009a006f81c8801be0462006f80eb801be03b2006f81ca801be079e006f81cc801be00de0107857f8041e0bb203a2806fc312c0bb900738011801ce029e00738547801ce07520073856c801ce075600738275801ce01060073803c801ce0e4a00738436801ce11d200738434801ce074e00738106801ce0736007381cb801ce0726007381c7801ce071600738012801ce11be00738026801ce071200738438801ce0eae007381ec801ce071a007384ed801ce0722007381ca801ce00e600df81e78037e01a200df81de8037e16c200df805a8037e002e00df81568037e0cba00df836e8037e0ed200df83e480f2a01a301230068c0c7401a303430068c06ec01a303f30068c25ac01a304890068c1dc401a307650068c07dc01a3013d0068c12cc01a302090208401de07f6007782bd801de1446007781ea801de0172065c8039c0e2400e7038d0039c0e4400e703950039c0e6400e700230039c21b400e703d90039c23a400e707570039c237c00e7038b0039c143400e708e10039c2a3c00e703a90039c2b6400e703ab0039c13ac00e701090039c041400e700f50039c020c00e700810039c0e9400e702c10039c1c9400e704230039c21a400e70a3f0039c046400e7004f0039c30e400e70a870039c0d8c00e701bd0039c288c00e705190039c199400e701630039c08140f51004d81cd80136072e004d81c980136071e004d80128013611be004d818e801360402004d82868013611c2004d8547801360752004d856c801360756004d8275801360106004d80408013600f6004d803c80136074a004d8160801360046004d8436801360846004d843480136041a004d8616801360dda004d8028801360722004d81ca801360732004d8026801ce079e00738037801ce0762007384ea801ce00e6007781de801de0b6e007783b4801de148e007781c3801de11160077830e81b7a00e703ab0039c048c00e7031d0039c0d0c00e703530039c2a3c00e707250039c0e9c00e70ad90039c069400e701bb0039c060c00e703f30039c25ac00e704890039c1dc400e707650039c07dc00e7013d0039c103400e704110039c002400e702090039c052c00e70b790039c119400e708810039c08bc08f1006f81cc801be07f6006f82d7801be111a006f810d801be151e006f81d4801be15b2006f81d5801be09d6006f8070801be00f2006f82bd801be188a006f8496801be07aa006f82db801be0ac2006f805c801be1306006f81de801be0d06006f810e801be16fe03b28026c008c009b020d0026c21b4009b03a90026c2b64009b03ab0026c13ac009b007b0026c0204009b00830026c0e6c009b03970026c0e4c009b038f0026c0094009b08df0026c0144009b03910026c0e54009b050d0026c2384009b01090026c108c009b004f0026401460dda0051854780146074a00518160801460752005185ba8014615b2005181c680146152e0051829f8014614d2005184ed80146056200518300801460b7200518527801460dbe005181c381da2009f01190027c28fc009f03ab0027c048c009f03430027c1c94009f03a90027c0e9c009f03a50027c0ec4009f07a30027c0e8c009f03630027c06f4009f05150027c03ac009f02390027c058c009f03670027c1ea4009f02230027c05740e39) (ReplayFast.packedGroup 3 0x11384968044e14e203d48026c0094009b06e70026c30b4009b06e50026c086c009b0a8f0026c0ea4009b0ad90026c0eac009b04eb0026c020c009b00810026c01fc009b03a50026c0b04009b00230026c1c94009b086d0026c23a4009b050d0026c21a4009b03a70026c0834009b0b750026c01bc009b004d0089c0e54022703910089c0e3402270a970089c14fc022709db0089c0ac4022701070089c1da4022703870089c1b7c022702ad0089c0bbc022702f10089c0bcc0227061d0089c16e4022704370089c12cc022704010089c150c0227002704cc4041e124a010781588041e0f26010783f68041e040a0a8a8026c10bc009b00230026c23a4009b086d0026c30b4009b06e50026c0eac009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1298275804a600fe012983e1804a6151e0129807a804a601060129803d804a60e72012983ac804a6017a012984c7804a6163a012985c180fba023b031d008ec0eac023b0343008ec0d44023b0725008ec0ea4023b03a7008ec06ec023b03fd008ec20cc023b048b008ec0454023b0161008ec1d9c023b0765008ec04f40f51011381fd8044e0af6) (ReplayFast.packedGroup 1 0x4a613b601298286804a615b201298211804a6074a01298434804a60ff2012981d4804a60756))))
def a3 : List (Nat × Nat) := [(18,0x1c407883801aa0c904f8200082011), (38,0x17403880f1070035419e0c904c8200082011), (39,0x1dac38817e07c03c41c00d5067830015e09f04e820007c020), (40,0x31a174038812c09404601e20a804c010405c011), (55,0xe2035419e0cd06482bc13a099), (57,0x1fa0d806a82f01700b205602a013a099), (59,0x4b00fa04d01800b4054011), (104,0x2580ee06a833417c0bb05b82bc13e09d01e00c005a024), (111,0xd621c40a083c41c0041), (131,0x2aa04b02500cf064830017c0bb05b82bc15809904800ec07003701800b4052011), (137,0x1da8d5e5d00e204782300e0010007c032011), (142,0xe203c41aa0cf06682bc14009d), (148,0xd5e5d00e202000f206102a013408202d00f8064022004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x181008ac045402c303bd00b0c02d402c3001700b0c215c02c3065d00b0c1f2402c30021031740456063a011581d5804560686011585ba804560a1a0115823e8045606a201158547804560e4a01158211804560752011581d38045615b2011580dd8045607fa01158419804560916011580fb80456022a016183b28058603fe016180b08064e081a0193809e8064e1636019380048064e0f52019383a88064e0c5a019380fc81b1202af050d00abc238402af0ad900abc0ea402af03ab00abc13ac02af007900abc01fc02af021b00abc037c02af039b00abc0e5c02af039300abc0e3c02af038b00abc009402af002300abc083402af004d00abc21c402af086d00abc0f6402af038900abc0e3402af039100abc0e5402af039900abc047402af03cf00abc061402af03b100abc23a402af075700abc2a3c02af00f500abc020c02af008100abc0e9402af02c100abc10bc02af03a700abc0cdc02af031900abc06bc02af015700c9c0d0c0327007300c9c0e840327030700c9c1f3c03270b6f00c9c0ef40327022b00c9c0694032701bb00c9c060c0327056700c9c118c0327096b00c9c04340ec9018581fd806160af6018581ea8061618760185805c80616174e065c80abc0e9c02af033700abc0e2402af038d00abc0e4402af039500abc0e6402af038b00abc2a3c02af050d00abc108c02af0c2d00abc2dd402af0ad900abc189c02af045b00abc008402af0ae700abc249c0949011d8026804760712011d81c6804760722011d81ca804760732011d81d48047615b2011d81d58047609d6011d806f804760736011d81cb804760726011d81c7804760046011d84368047607b2011d8474804760eae011d81068047610e2011d8012804760a1a011d847080476151e011d807a804760106011d80408047610d2011d81d28047616ea011d80ab8047608fa011d80c0804760686011d808e80616077a01858326806160f9e018583958061601ca018584bf8061611ee018581b180616037a018582718061602ca051480c0c0ea403030ad900c0c0eac030304eb00c0c037c0303039b00c0c0e5c0303039300c0c0e3c0303038b00c0c1434030308e100c0c2a3c0303008100c0c01ec030303a500c0c0b040303042300c0c21a4030303a700c0c008c03030c2d00c0c2a340303062500c0c1fe40303052100c0c032c16e1015784ed8055e0736015781cb8055e0726015781c78055e0716015785478055e07520157856c8055e0756015782758055e01ea015780418055e0102015781d28055e0582015783928055e0a1a015781d38055e185a015785ba8055e066e0157818c8055e035e015780838055e0ed2015780ab8060608b6018181e68060608ba0181836e8060603e605b880abc06bc02af03a700abc0cdc02af039900abc21a402af042f00abc0eac02af03a500abc0d0c02af006f00abc01cc02af03bd00abc193402af07cf00abc1cac02af00e504bf40136004a004d81d48013615b2004d81d58013609d6004d806f801360436004d82868013611c2004d8547801360212004d80828013601ea004d8041801360102004d803d8013600f2004d80118013610da004d8474801360846004d821780136074e004d810680136185a004d8372801360686004d818e80136009a015780c58055e072a015781c88055e071a0157854b8055e00a20157829f8055e066e015780d78055e0302015780398055e02ae018584578061603ae018580c28064e06ca0193861c8064e091a0193829e8064e10ba019380dd8064e10ae054280c5c0e640317015901e7406060a1a018184708060607620181802680606185a0181837280606063a018181d580606068601818012806060dce018181d48060615b2018182758060601be0181810d80606151e0181807a806060106018180408060600f2018181d2806060582018180118060610da0181847480606085e018181d380606041a0181819b80606035e0181803980606074201818183806060302018b80108062e02b2018b81cc8062e072a018b81c88062e071a018b854b8062e0a7e018b81588062e10ae018b85b78062e0a86018b81158062e034a018b80dd8062e0306018b82b38062e08c6018b84b58062e021a076480c0c0c1c030301af00c0c0c74030303ab00c0c0d0c030303a700c0c0e94030303cf00c0c0e540303039100c0c0e3403030a9700c0c14fc030302b100c0c1f3c03030b6f00c0c148c0303022b00c0c0694030301bb00c0c060c0303056700c0c118c0303096b00c0c04340ec90159837380566151e015981d48056615b2015981d58056609d60159803f805660846015981d28056610fe0159861380566188e058e80abc1b9c02af03a900abc2b6402af03ab00abc13ac02af00df00abc086c02af035300abc0d4402af0a8f00abc020c02af008100abc01fc02af007900abc0e9402af02c100abc008c02af086d00abc143402af042300abc21a402af020d00abc15ec02af012900abc0e5402af039100abc0e3402af0a9700abc14fc02af012f00abc14f402af087f00abc309c02af052d00abc16c402af03d500abc309402af00b9032e404be0752012f8492804be0562012f82bd804be0e4a012f8434804be074a012f81fd804be125a012f81ea804be0f26012f854a804be1332012f8102804be0a0a012f80fc804be041204108094c0e64025303cf0094c0fec02530c4701ea40136004a004d837380136185a004d8372801360752004d856c801360756004d82758013601be004d81cd80136072e004d81c980136071e004d810d8013606a6004d81a8801360a1a004d8470801360106004d80408013600fe004d803d80136074a004d8160801360046004d8436801360846004d843480136041a004d85ba80136009a0129823e804a60dda01298028804a61082012981c8804a60bee012981ca804a6073201298145804a60226012981d8804a60ff2012981e8804a6023a012981de804a6025e01298065804a602520157829082de2025f05250097c291c0fb9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d84628013616ee004d84c78013616fa004d858e801360dda004d8028801361082004d81c8801360f2e004d81ca801360732004d84968013617c6004d85b5801360ff2004d858b801360f5e004d830e801360446004d836580fba004b021b0012c1434004b08e10012c2a3c004b03a90012c2b64004b03ab0012c13ac004b00f50012c0224004b00830012c0204004b007f0012c01e4004b00230012c21b4004b08e90012c0e94004b020d0012c037c004b039b0012c0e5c004b03930012c0e3c004b038b0012c0094009b004d008ac0e24022b0871008ac1d5c022b03d9008ac0e34022b0391008ac0e54022b0399008ac0474022b03cf008ac0614022b03b1008ac1f34022b0799008ac055c022b) (ReplayFast.packedGroup 2 0x136151e004d81d48013615b2004d81d58013609d6004d8044801360106004d80408013600fe004d803d8013600f2004d803e80136074a004d8160801360046004d8436801360a1a004d82118013610d2004d810680136185a004d8372801361266004d85298013611b6))))
def a4 : List (Nat × Nat) := [(18,0xe203c41c00d50648200082011), (38,0xba01c407883841b00d00400150082011), (148,0x1c08d606872e807101c00ce04f0200082030), (151,0xed46af2e8071025812808f03b81c00af02a00e006002d014808003e011), (172,0xd5e5d00e2038013c08002a013c082011), (194,0xed46af2e9071023c11007002780a804f01680a4040011), (197,0x1ac0d0e5d00e2038019c09e0400150082011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x366802cc041400b300f5002cc01fc00b303a9002cc0e9c00b303a5002cc0c1c00b305ff002cc190c00b304ff002cc0c0c00b300ed002cc03bc00b3005900d5c1d440357073500d5c15640a35018381fd8060e0af6018384968060e188203d480abc0fec02af05af00abc223402af021b00abc238402af0a3f00abc237c02af004f00abc1bb402af057b00abc002c02af03d500abc281c02af066700abc174c07690025810d80096151e002581d48009615b2002581d58009609d6002580418009601020025803f800960046002584368009611d20025821180096041a0025811980096004a015780d38055e0356015780268055e02ae018380c1806de02c201b78210806de0af601b785f1806de16d601b780d2806de0f5e01b78111806de157a01b781c9806de071e01b78438806de15a603d880d2c2a3c034b03a900d2c2b64034b03ab00d2c13ac034b007f00d2c108c034b03a500d2c30b4034b019300d2c2b4c034b025d00d2c09b4034b002104304064e185a0193820e8064e15b2019381348064e0c46019380108218202c3038900b0c0e3402c3039100b0c0e5402c301ab00b0c069c02c3021b00b0c2a3c02c3042300b0c21a402c303a900b0c0e9402c30c2d00b0c2b6402c3039b00b0c0f3c02c3039700b0c0e4c02c3038f00b0c21c402c3038b00b0c1d5c02c303d900b0c276c02c3016100c9c1b740327060100c9c06440327076900c9c0e1c032703cd00c9c1b6c032708db00c9c00840327087f00c9c309c032703cb00c9c1bac0327064100c9c2dac0327022303d740646151e019181d28064605820191856c80646152a019182ed806460026040c80c1c0094030701ab00c1c069c030703a900c1c2b64030703ab00c1c13ac0307010900c1c108c030703a500c1c060c0323042100c8c15ec03230be300c8c2dac0323019100c9c0d0c032707af00c9c088c032701c100c9c1e8c032703a300c9c25a4032700eb00c9c08e406cd0191856c80646004a019180c1806460842019182bd8064616d6019185f18064602ae0191810d80646034e019180d580646009a01918547806460752019181d58064609d60191808480646020a0191807a8064601020191803f80646004601918474806460a1a019182118064610d2019181d280646041a0191811980646185a019180c98064615a6019183e6806460f32019184388064604ba019182a68064610e6019181c98064612de019181cb8064610be019180c8806960a8a01a5843a80696103a01a582f88069601d6036680c9c30b40327041d00c9c2b640327002500c9c060c0327042100c9c15ec03270b6b00c9c2f8c032705ef00c9c055c0327021b00c9c069c032701ab00c9c013403270a8f00c9c0ea4032703ab00c9c13ac0327010900c9c0414032700f500c9c02240327008300c9c01fc032703a500c9c0b040327002300c9c21b4032708e900c9c14340327042300c9c08cc0327054b00c9c188c032703d900c9c14a403270a1d00c9c25bc0327038f00c9c217c0327039300c9c0e5c0327019100c9c15140327019300d2c0afc034b02b500d2c21dc034b0c3100d2c0b64034b022300d2c17c4034b056500d2c200c1039019384348064e0756019381d48064e074a019383e78064e086e0193840e8064e00ba019382f88064e01d6036680c8c06ac032301b500c8c2dfc0323048500c8c07040f450183810d8060e004a018380d38060e0356018380268060e0712018381c68060e0722018381ca8060e0732018382868060e11c2018385478060e07520183856c8060e0756018382758060e01ea018380418060e01020183803d8060e0046018384368060e11d2018384348060e074a018381068060e0736018381cb8060e0726018381c78060e10e2018381c58060e0eae018381ec8060e02c20183836e8060e0302018381a18060e063a018380dc8060e0326018381de8060e0306019185bf80646032201a5824680696051a01a581b280696101e01a5861e81e8a0327064d00c9c1f3c0327072b00c9c08bc032700e500c9c25fc032701e900c9c0d8c08fd01918012806460046019181d48064615b2019181d58064609d60191803d80646010201918041806460436019180d380646035601918026806460736019181cb806460726019181c7806460716019184348064611d20191843680646151e019181068064610e2019180b0806460dba019180c08064603720191818e8064607b2019183ab806460712019181c6806460722019181ca806460732019181fd806460b5e019182868064611c20191807a80646074a0191816080646074e019180c18064616fe0191824680646046a019181b280646187a01918619806460f9a019183cc8064616de019181e3806460456019181e4806460322043e80c0c08340303087100c0c276c0303086d00c0c0e3c030303d900c0c2a3c030303a500c0c0b040303072500c0c23a40303050d00c0c0eac030303a900c0c0e9c03030c2d00c0c2dd40303011500c0c0f34030307690083405860736016181cb805860726016181c7805860eae016181a880586055a016182788058616c20161825980586045e016180c18058603ee0aa480abc086c02af002500abc069c02af01ab00abc013402af050d00abc238402af03a900abc2b6402af03ab00abc13ac02af010500abc03d402af008300abc020402af007b00abc008c02af086d00abc23a402af042300abc0e9c02af03a500abc083402af023300abc30b402af08c500abc237402af0a8d00abc045402af039300abc0e5c02af039b00abc108402af057b00abc2dac02af011d00abc151c02af0abd00abc088c02af095f00abc207402af080300abc0fdc0ac9011d85b580476147e011d80e1804760f46011d80db81212022b0a8f008ac0e94022b02c1008ac1434022b0423008ac21a4022b03a9008ac30b4022b0ad9008ac0e3c022b0871008ac0e2c022b0757008ac0f64022b09db008ac1894022b0601008ac1994022b0a4f008ac0aac022b0769008ac1b740799) (ReplayFast.packedGroup 3 0x55802a8156201df0c2d0077c1b9401df03a90077c2b6401df03ab0077c13ac01df00df0077c0e6c01df00250077c042401df00f50077c038401df00830077c020401df007b0077c008c01df086d0077c143401df04230077c083401df08df0077c014401df03910077c0e5401df03b70077c055c0731005981d5801660686005981cb801660726005981c7801660436005984708016602120059807a8016601c20059803d8016600f2005984368016611d2005981d2801660a7e0059829380166071a005981c880166072a005981db801660732005980ab801660dce005980c18016607620059802c803be074200ef847b803be06c600ef80de803be074600ef828a803be0c7a00ef8075803be0472))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x52f00abc15bc02af0c3700abc21e402af057500abc1b7c02af038700abc1da402af0c4100abc2a5402af050900abc01240a09005582bd8015601c2005580408015600fe005581d480156074e005581d280156152e005581c880156072a005581db8015607320055861b80156125a005584ca8015604fa00558618801560ad200558301801560a36) (ReplayFast.packedGroup 1 0xabc020c02af008100abc01fc02af007900abc23a402af086900abc0ea402af03a500abc083402af005500abc276c02af02b100abc249402af012f00abc0e6402af))))
def a5 : List (Nat × Nat) := [(18,0x7101e20d50648200082011), (42,0x76a344174038814107c03c41c00c805602000a803e01c00c005c02c014808003e011), (44,0x1a20ba01c40a083c41c00d506783201800af04e820007c03801800a0040011), (119,0xba01c407883801aa0cf04f8200082011), (138,0xc6c5d10e204b025011807882b015009c04c010405c011), (142,0x1dac3880f107083601aa0d006782bc13e020), (171,0x3b51a20ba01c40a083e01e20ee070032015e08002a00f8070030014808003e011), (176,0x6b02e8871025812808f03c41c20d506703241580a804f010405c011), (192,0xc6c5d12d4071025812808c03c419e0c90578270082011), (193,0x1da8d5e5d00880380092030016808003e011), (200,0xaa81c4094013c08202d014809002200a), (201,0x358847819c0a804f02700a804101d80dc050011), (210,0x6b10e203381580a804f02701000790380150082011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d900b2c0e6c02cb054700b2c0e3c02cb042100b2c0e4c02cb057b00b2c2af402cb054900b2c2f8c02cb068b00b2c033404ad016381ca8058e151e0163803c8058e185a016386248058e1266016383768058e0736016381e78058e0cae03b6809fc0164027f0055009fc0094027f021b009fc1434027f08e1009fc2a3c027f03a9009fc2b64027f03ab009fc13ac027f00f5009fc020c027f0081009fc01ec027f03a5009fc0b04027f0023009fc21b4027f08e9009fc108c027f03a7009fc0834027f0233009fc30b4027f06e5009fc2a34027f00dd009fc0e6c027f01a5009fc2374027f0115009fc0e4c027f0549009fc30dc027f00cd012a4016600aa00598012801660436005982868016611c2005985478016607520059856c80166075600598275801660212005980828016601ea005980448016600f2005981d280166058200598011801660e4a005984368016611d20059821180166074e00598106801660466005985ba8016603460059802c804fe01ba013f81cd804fe0842013f82bd804fe17c6013f85b5804fe0356013f846d804fe118a013f81a1804fe063a013f80da804fe0476013f862a804fe06c6013f84b4804fe14be013f840e804fe112a013f811c804fe02c6013f80b2804fe01d6013f809f806de06ce01b7842c806de0f5201b782f8806de03ee01b780fc806de09fa01b7824d806de04de01b7800480962036b042100dac15ec036b0b6b00dac2f8c036b03a100dac315c0f4501ad81b1813ca019b000b0066c03340ce101ab856c806ae00aa01ab8011806ae041a01ab8211806ae11d201ab8436806ae074a01ab8160806ae075201ab81d5806ae09d601ab8547806ae0a1a01ab8470806ae004a01ab80d1806ae00b201ab806e806ae073601ab8210806ae0af601ab85f1806ae046601ab8616806ae035601ad8569806b6186e026a80d5c30b40357041d00d5c2b640357005500d5c008c0357020d00d5c108c035708e900d5c21b4035703a500d5c0b04035703a900d5c0eac035704eb00d5c2a3c0357050d00d5c23840357002500d5c068c0357005900d5c03740357039b00d5c10840357057b00d5c2dac03570be300d5c01fc0357007900d5c152c035703d900d5c14a40357026500d5c28740357038f00d5c0e4c035701ab00d6c188c035b096f00d6c175c035b062500d6c02ec035b01ad00dac099c036b01b500dbc1214036f022300dbc0704036f0abf00dbc0d8c09e501ab8011806ae041a01ab8211806ae11d201ab8436806ae074a01ab8160806ae075201ab856c806ae075601ab8275806ae151e01ab8286806ae11c201ab8012806ae00aa01ab80d1806ae00b201ab806e806ae073601ab82f6806ae0a9601ab836e806ae185a01ab8132806ae084201ab82bd806ae17c601ab807a806ae00f601ab81d3806ae11ba01ab808e806ae083201ab810e806ae00160670802cc015400b30025002cc086c00b30a8f002cc0ea400b30ad9002cc0eac00b304eb002cc020c00b30081002cc01ec00b30023002cc21b400b303a5002cc083400b30c2d002cc1b9400b30c49002cc24cc00b3004d002cc236c00b3039b002cc087400b306ed002cc014400b30507002cc0e4400b3000b01db40156004a0055810d801560a1a0055847080156151e005581d48015615b2005581d58015609d6005580418015601020055803d80156074a00558160801560046005584368015611d20055821180156041a005586168015601be005581cd8015601ba005583728015600b2005580778015600aa01ab81d8806ae186e01ab81db806ae0a5e01ab81c8806ae031601ab846f8014200ab0023002ac23a400ab086d002ac143400ab08e1002ac086c00ab0025002ac0ea400ab0ad9002ac0eac00ab04eb002ac037c00ab020d002ac108c00ab03a5002ac0b0400ab0a8f002ac0e6c00ab00dd002ac016400ab00ef002ac30b400ab06e5002ac020c00ab0081002ac01ec00ab0079002ac0154035709db00d5c2494035701ab00dbc237c036f06e700dbc062c036f052f00dbc198c036f0183029e406ae151e01ab81d2806ae058201ab856c806ae0dda01ab8549806ae125a0a4e802ac0e6c00ab0081002ac01ec00ab0079002ac0e9c00ab03a5002ac2a5c00ab005500d5c0e44035706e700d5c0e54035703b700d5c237c0357039900d5c0f3c0357060b00d5c1bb40357092d00d5c1c7c0b4500ef8616803be0dca00ef81cd803be072e00ef81c9803be071e00ef8547803be075200ef856c803be075600ef8275803be01ea00ef803d803be00f200ef829f803be0a4e00ef81c6803be072200ef81ca803be076e00ef81cc803be031600ef81e7803be11be00ef832f803be0dda00ef8523803be125a00ef8005803be0cce03b0806ec0e5c01bb0393006ec0e3c01bb0109006ec041401bb0083006ec020401bb0869006ec0ea401bb03a7006ec0e9401bb0389006ec21c401bb0757006ec0f6401bb038d006ec0e4401bb0395006ec0edc01bb0399006ec15bc01bb0c37006ec15d401bb0503006ec0fec01bb03b1006ec015c01bb05af006ec30a401bb059d006ec223401bb060f006ec198401bb03b5006ec23dc0765005980118016603b2005981d48016615b2005981d58016609d60059806f80166073600598012801660436005982868016611c200598547801660212005981d28016605820059821180166041a00598616801660dca005981a18016600b200dd8077803760dce00dd80ab80376076200dd861b80376076e00dd829780376072200dd81cc80376152e00dd806e806ae074201ab847b806ae06c601ab80de806ae074601ab828a806ae0c7a01ab8075806ae04720366806ec0ea401bb0ad9006ec0eac01bb04eb006ec020c01bb0a8f006ec249401bb02b1006ec020401bb03a5006ec03d401bb0799006ec1f3401bb0105006ec0b0401bb050d006ec108c01bb0869006ec198401bb0751006ec25f401bb0735006ec232c01bb0997006ec10ec01bb0a95006ec176c01bb00dd00d5c004c09a9) (ReplayFast.packedGroup 3 0xa8f0012c0ea4004b0ad90012c0eac004b04eb0012c0e94004b02c10012c008c004b086d0012c23a4004b04230012c0834004b02330012c009400ab0055002cc0164027f013f00b1c236c02c7016500b1c058c034700dd00d1c0e6c0347042100d1c15ec03470be300d1c30dc03470ad300d1c15240347039304384058e0106016380408058e00f6016380288058e02c6039080b2c015402cb013f00b2c231402cb08db00b2c016402cb002500b2c086c02cb050d00b2c238402cb0a8f00b2c0ea402cb0ad900b2c0eac02cb04eb00b2c03d402cb007b00b2c0e9402cb02c100b2c008c02cb086d00b2c23a402cb042300b2c0e9c02cb020d00b2c14fc02cb038d00b2c0e4402cb016300b2c037402cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5581d2801560582005584368015611d2005582118015610d20055810680156185a00558372801560302005581c48015607b200558438801560eae0055836e80156071a005581568015604c2005582dc801560722005585b0801560966005581ca80156117a00558013801560056005581cc801560c4e005582ad82e0a004b050d0012c2384004b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5581d48015615b2005581d58015609d60055806f801560736005581cb801560726005581c78015607160055801280156151e005580418015601020055803f8015600f6) (ReplayFast.packedGroup 0 0x1560046005580ec8015609ae))))))
def a6 : List (Nat × Nat) := [(18,0x3880f106a8200082011), (42,0x1c4078838019e0c904e0200082011), (102,0x2f011805b82000f204901b8080032011), (110,0x1a20ba21c40a083e01e20c805602a010003e01c00c005c011), (119,0xd605d00e203e01c00ce06402b015008002a0104050011), (214,0x1fa0f1070835419a0bb), (218,0x35887102f817809d03f01e20e10678200070020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4581f080116008a0b86807dc03ec10e9019d80f7806760c06019d810282a2a00230a8f0008c0e94002302c10008c1434002304230008c0ea400230ad90008c02f4002300050008c1124002307ff0008c12640023001102ed4005600aa0015846f800560dce0015801180056004a001580ec800560342001580868005600b2001581d48005615b2001581d58005609d60015806f800560a1a0015847080056151e001580418005601020015803c80056074a001581608005611d20015821180056041a001585ba800560af6001580ce80056152e001581c880056072a001581cc80056077a0015807380056125a0015813e80056017a00158002800560892001583ff800560932001580088176a000b0a8f0002c0e94000b02c10002c1434000b04230002c21a4000b0ad90002c0014002b0015026a406760e4a019d8434806760756019d81d480676074e019d81d28067613b6019d815880676020e019d83b480676125a019d81c3806760a86019d836f80676055a04368073c2a3c01cf03a90073c2b6401cf03ab0073c13ac01cf00e10073c108c01cf08690073c0e6401cf03bd0073c0fec01cf03d50073c06ac01cf00bd0073c265401cf036b0073c1c2c01cf00cf02ae4016607560059802a801660686005981d48016615b2005982758016601be005981cd80166072e005981c980166004a005982868016611c200598547801660212005980828016601ea005980708016601060059803f8016600f6005981d2801660582005980118016610da005982118016610d200598106801660a7e005985bd80166071a005981c880166072a005981cc8016600b200e783768039e01ce019d81d8806760ff2019d80c0806760dce019d8420806760d26019d82fb80676021e019d830e806760dbe019d81c380676164e019d839c806760fba058e80c0c0eac0303034300c0c0684030301d900c0c135c0303072500c0c10bc030303a700c0c0e940303089900c0c28fc0303011900c0c048c03030c2f00c0c235c0303071d00c0c1e8c0303031b00c0c0c840303036100c0c056c066100e784368039e0a7e00e781c68039e072200e781ca8039e073200e781fd8039e041a00e781cd8039e072e00e781c98039e16f600e780ec8039e09ae00e782bd8039e022600e784968039e07aa00e783738039e0e7200e7851f8039e023200e784608039e04f600e781de8039e017a0864802cc008c00b3086d002cc14fc00b3038d002cc0e4400b30395002cc0e6400b3020d002cc0ea400b30ad9002cc0eac00b304eb002cc037c00b3039b002cc0e5c00b30393002cc2dec00b309db002cc015400b301a1002cc076400b30025002cc143400b308e1002cc2a3c00b30083002cc01fc00b30079002cc0e9400b302c1002cc223c00b30869002cc237c00b306e7002cc043400b303bd002cc039c00b30279002cc0ec400b306cd002cc02f400b3057b002cc24b400b3001f002cc006c00b3005900c0c1e840e2100e780118039e041a00e781d48039e15b200e781d58039e09d600e7806f8039e073600e781cb8039e072600e785bd8039e10da00e7829f8039e071a00e781c88039e072a00e780128039e03b200e780d08039e00aa00e780868039e077a00e7800b8039e11be00e783738039e073200e782868039e11c200e785478039e020a00e780708039e074a00e781608039e11d200e784348039e030200e780d18039e061200e780d58039e148e00e780ce8039e044600e780db8039e11ee00e781d08039e01ce05e480dbc0c5c036f04d700dbc03d4036f007900dbc223c036f086900dbc0eac036f03a700dbc0e94036f07a300dbc2d7c036f0a6b00dbc08ac036f021d00dbc0b54036f03e100dbc080c036f02b500dbc3144036f044900dbc0d84036f049b00dbc235c036f01f300dbc1d9c036f0b6d00dbc2d8c08c501ab805e822220347002300d1c0094034703a900d1c2b64034703ab00d1c13ac034700df00d1c0764034701a100d1c01540347020d00d1c0e6c0347039700d1c0e4c03470b7b00d1c21b40347053f00d1c0e340347039100d1c0e540347018100d1c0434034703bd00d1c237c034706e700d1c0e64034709db00d1c0d0c0347050d00d1c238403470a8f00d1c04240347010500d1c03d4034700e100d1c020c034703a500d1c0b04034708e900d1c108c0347086900d1c043c0347061d00d1c1b7c0347038700d1c1da40347019d00d1c18f4034703a300d1c23dc034703a100d1c19bc0347080b00d1c0fdc0b1d019d8547806760752019d856c806760756019d8275806760212019d8043806760106019d803f806760e4a019d8286806760846019d843480676074e019d81d28067616ea019d86188067603de019d8282806760ece019d85458067616ce019d802e8067600b6019d8102806760746019d8554806760c2a04a28087c0fec021f03a90087c0e94021f03d50087c25f4021f03a10087c23dc17b5010d818b8043609ae010d81d38043602ca010d844b8043616da010d80c780436021e010d8086806760ece019d83b280676032e019c80c0c237c030306e700c0c0e64030303fb00c0c0ea403030ad900c0c0eac030304eb00c0c03d4030300e100c0c020c0303007f00c0c0e94030302c100c0c223c0303086900c0c0e9c0303057b00c0c24b4030303d500c0c01640303092300c0c08dc0303013f00c0c088c0303016300c0c225c0303016500c0c0ef4030300bd044440596062e016581d5805960686016581d3805960366016584b98059612d6016585c781d9202c7012103b0404fe00fe013f8618804fe056a0570802cc0e6400b303fb002cc0f5400b3039d002cc135c00b30a8f002cc0e9400b302c1002cc143400b30423002cc21a400b303ab002cc0ea400b303a7002cc2b6400b30999002cc265400b301f9002cc007c00b3001b002cc112400b30a89002cc004c00b30505002cc0ee400b3005b002cc0db400b3051d002cc0da400b303d3002cc135400b3018f002cc02f400b3019d002cc065c0779) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x15802a800560342001580118005603b200158012800560a1a0015847080056151e001581d48005615b2001581d58005609d60015807a800560106001580408005600fe001581d2800560582001583928005611d2001582118005610d2001581d38005616ea0015846f80056021a0015837380056002a004581d8801160f9a004583cc80116033a0045801e8011613b60045815880116020e004583b480116070e0045836f80116055a00458179801160b720045821b801160966004582a180116080200458013801160056004582ad82e0a007b03a9001ec2b64007b03ab001ec13ac007b0081001ec0e94007b00f5001ec2a3c007b050d001ec2384007b03b1001ec1e64007b07cd001ec037c007b00e1001ec01fc007b0023001ec23a4007b0423001ec0834007b0a97001ec0e44007b0395001ec0e64007b03bd001ec039c007b061d001ec1b7c007b0387001ec00f4008b0b770022c1ddc008b07690022c06ac008b0b970022c1b2c008b063d0022c094c008b08f701d1400f60752003d856c800f60756003d8275800f60102003d81d2800f601ea003d8547800f60a1a003d8470800f60762003d83cc800f60f9a003d8084800f6020a003d8044800f6010e003d803f800f600f2003d8160800f60846003d8447800f610d2003d8119800f60022003d8618800f60ea2003d807d800f60742003d847b800f60746003d8075800f60c7a003d8435800f61482003d8184800f605aa003d801e8011616be) (ReplayFast.packedGroup 0 0x5600b2))))
def a7 : List (Nat × Nat) := [(2,0x7100a004d02080a4022005), (8,0x5540e204400c204d02080a403e011), (10,0xba01c4078838019e0c904c8200082011), (30,0x76b2e807101e20e0066020008202c014807c022004), (44,0xba01c4078838019e0c90400104050011), (115,0x1c08d606870e2038019808003c810403e011), (125,0xbe02000fa079035813407803b), (134,0x3880ee06a034019e0cd06482bc13a099), (135,0xed670235787102fc17c0bc05801e20e006002f010007902a00f8070020), (159,0x155028208003081780aa03c01d80e006e032016808003e011), (177,0x3d81bc0d7067832416e099), (178,0xe2036c19e0cd06482bc13a099), (192,0xed61c4078835019e0c9057827c13a020), (206,0x94033c1920c005f02ec16e0af056026412003801800a4022005), (213,0xb002000f206102a8134040011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cd001ec1b9c007b0c2d001ec1b94007b0343001ec037c007b0105001ec01fc007b02c1001ec108c007b088f001ec21a4007b0023001ec0834007b0a97001ec0e44007b0395001ec062c007b03cf001ec04a4007b02d1001ec0c24007b0c47001ec1cd4007b0717001ec291c007b0809001ec00f402b70b1100adc23dc02b703a100adc271c02b70b1900adc088402b701ff00adc00dc02b7096b00adc0fcc077500e5837380396075200e5856c80396075600e582758039601be00e5854780396010600e580408039600fe00e581d280396058200e5828680396084600e584478039610d200e5801180396041a00e582bd80396025200e581ca80396072200e5854b80396056200e584928039600aa00e5829e8039610fe00e5861380396032200e5861280396148a00e582d88039601ae0570802ac020c00ab0925002ac0ac400ab0081002ac24b400ab01b9002ac2a5400ab00490282400ce185a00338372800ce11be00338373800ce062e003381d3800ce066e0033800a800ce07520033856c800ce075600338275800ce01be003381cd800ce072e003381c9800ce0a1a00338470800ce151e0033807a800ce010e0033803f800ce00f2003381d2800ce058200338011800ce10da00338211800ce041a00338119800ce0a7e003385bd800ce071a003381c8800ce072a003381cc800ce0316003381e7800ce025200338145800ce05a200338623800ce004200338221800ce0c3a003382bd800ce114200338548800ce148e0033842b800ce0dbe003381de800ce070e00338022800ce04060033815a800ce0b7e00338404800ce16220033847b800ce074200338336800ce01da0033842d800ce10d6003383aa800ce043a003380fd800ce0066005584ba80e12008b03090022c0b44008b08a10022c03d4008b00830022c223c008b08690022c0ea4008b03a70022c0e94008b06010022c0f84008b02d50022c0aa4008b04c50022c2a9c008b00ed0022c015c1711001581d48005615b2001581d58005609d60015806f800560736001581cb800560726001581c780056071600158012800560a1a0015847080056151e0015808480056020a0015807a80056011200158042800560106001580408005600f6001581d2800560582001580118005610da00158474800560846001581068005603b20015802a8005606860015800a801160712004581ec8011610e2004583ab80116071a004584ed80116124a004581c880116072a004581cc80116008a00e580728056e02b601a380d180706076201c183e6807060f3201c180de807060ed201c180e08070e0ea201c383158070e163601c382908070e007607c080e0c1434038308e100e0c0ec4038303a900e0c2b64038303ab00e0c13ac038300df00e0c0e6c0383039700e0c0e4c0383038f00e0c0e2c0383010900e0c0414038300f500e0c03840383008100e0c01fc0383007b00e0c0e94038302c100e0c008c0383072500e0c108c038300c700e0c043c0383061d00e0c1b74038303cb00e0c14840383075903e04031e076200c780828031e01ea00c784478031e10d200c781d28031e061200c7806380706124601c182b9807060ae201c1853580706046e01c181118070611ee01c1823b8070604720b5c80dec1c94037b086900dec0ea4037b03a500dec1fb4037b076700dec2a1c10f501a381fd8068e011201a380418068e010201a3803f8068e00f601a381d48068e074a01a382bd8068e07aa01a380d1806f6037201bd8511806f60eb2066a80dcc020c0373092500dcc0204037307e300dcc1e4c03730a9500dcc010c0373089100dcc0bd40b3901b781d4806de15b201b781d5806de09d601b7807a806de010201b781d2806de0f9a01b783cc816720347057b00d1c0ea40347092500d1c21a4034703a500d1c2c6c0347004900d1c00ec0347050500d1c19ac03470a23054a4056e071e015b81c58056e0c5a015b802c8056e0012015b85278056e0762015b833381bca01cb03ab0072c0d0c01cb01a10072c076401cb04d70072c238401cb07250072c10bc01cb03a70072c0e9401cb08990072c28fc01cb01190072c048c01cb0c2f0072c30e401cb08d70072c1c7401cb031b0072c0c8401cb03610072c056c0661005981c78016607160059861f818b2008b00150022c0e24008b038d0022c0e44008b03950022c0e64008b00230022c0834008b03a90022c2b64008b03ab0022c13ac008b00df0022c0e6c008b03970022c0e4c008b08710022c276c008b08e90022c0e3c008b086d0022c1d5c008b03d90022c0154008b01a10022c0764008b038b0022c0094008b050d0022c2384008b0a8f0022c0424008b00f50022c020c008b00810022c0e94008b02c10022c1c94008b04230022c21a4008b03a70022c2dd4008b08df0022c0434008b01070022c2d84008b03bd0022c1da4008b02ad0022c0174008b00490022c1934008b07cf0022c0e1c008b00e50022c25fc008b06db0022c23dc008b0045002cc0ec400b303a3002cc1e6400b3086303a840116077a004581d48011615b2004581d58011609d6004580418011610d2004583268011601ca004581cc8011607f6004582d780116111a004585478011602120045804080116074a00458160801160a1a00458211801160af6004582ce8011618520045807380116156a0045826180ed2002b03ab000ac0154002b0343000ac0684002b0023000ac0764002b04d7000ac0094002b050d000ac2384002b0a8f000ac0ea4002b0ad9000ac13ac002b0109000ac0414002b00f5000ac020c002b0081000ac01fc002b007b000ac0e94002b02c1000ac1c94002b086d000ac108c002b042f000ac0e9c002b020d000ac0164002b00150022c1bb4008b00510022c0024008b03910022c16b4008b05b90022c0e54008b06df0022c0e64008b03870022c1da4008b08530022c1b9c008b08990022c28fc008b01190022c048c008b0c2f0022c30e4008b08d70022c1c74008b0c530022c0c84008b03610022c056c0661) (ReplayFast.packedGroup 4 0x570c2d0015c1b94005700150015c009400570a8f0015c0ea400570ad90015c0eac005704eb0015c020c005700810015c01e4005703a50015c0b04005700230015c1c940057050d0015c108c005708690015c0e9c0057020d0015c237c005703170015c00cc0057002b001ec0e64007b053d001ec2174007b0395001ec0e44007b0a97001ec0ac4007b01a3001ec215c007b0c25001ec150c007b02ad001ec16e4007b04b3001ec07cc007b01f7001ec172416d9002b8286800ae11c2002b8072800ae0762002b81d5800ae185a002b8372800ae0686002b8547800ae0752002b856c800ae09d6002b8084800ae020a002b807a800ae01c2002b8041800ae0102002b803c800ae074a002b8160800ae0046002b8392800ae0846002b8447800ae10d2002b801e800ae13b6002b8158800ae0346002b83b4800ae148e002b81c3800ae0dbe002b8156800ae0c3a002b82dc800ae0966002b8087800ae0056071080d1c2494034702b100d1c1e4c03470a9500d1c176c0347020500d1c004c0347050500d1c126c0347020900d1c07e40f51015b81d48056e15b2015b81d58056e09d6015b80418056e151e015b84928056e0562015b80408056e188e015b852380642007b028b001ec0ea4007b0ad9001ec0eac007b04eb001ec0204007b03a5001ec03d4007b0a8f001ec1434007b08e1001ec0394007b03b1001ec1e64007b))
def a8 : List (Nat × Nat) := [(10,0xe203c41c00cf0648200082011), (21,0x5d00e203c41c00c904c8200082011), (34,0x38195f838814107c02000f207002a80f8070030016809003e011), (42,0x3b51abcba014101e00ec07003701800b4052011), (44,0x3b518d8ba21c409704b02501180788278130038018008003c011), (99,0x76b0e205041f00f107702f810006102a80e0048020), (114,0x1da8ba01c4078838019c09e0400104052011), (173,0x1abcba01c4070027810004f02080b4052011), (209,0x2aa04b025011007882f815e03c01d80e006e03001680a4040011), (219,0x76a35787101000790350104060029), (222,0x5fa2e8955038812c09403b819e0c005782b0070030014809002200a)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d84368013611d2004d843480136041a004d81198013616ea004d80ec80136114e004d802580136009a01858090806160af6018585ca8061612ee018580db8061608420185808380616009201858330806160ed2018585b0806160c52018580f48292a024303ab0090c0e9c02430b6b0090c1214024309cb0090c226c0f45004d801180136002a004d80d3801360362004d80ec80136004a004d8453801360096004d8461801360056004d8547801360752004d856c801360756004d827580136020a004d807a801360112004d8042801360106004d81d2801360582004d8436801360466004d8616801360a96004d812f8013604a2004d81ec801360dba004d81c780136079a004d81c9801360ed2004d81cb801361716004d81cd8013616d6004d80da80136113604848025c0e9c009703370025c063c009701210025c25c4009705bd03b3400ae002a002b80d3800ae151e002b81d4800ae15b2002b81d5800ae09d6002b8044800ae0106002b8040800ae00fe002b803d800ae00f2002b803e800ae074a002b8160800ae0046002b8436800ae0a1a002b8211800ae10d2002b8106800ae185a002b8372800ae1266002b8529800ae11b6002b8462800ae16ee002b84c7800ae16fa002b858e800ae0dda002b8028800ae1082002b81c8800ae0f2e002b81ca800ae0732002b8496800ae17c6002b83fc800ae0d26002b858b800ae009a002b830e800ae043a002b82d980fba002b0215000ac1434002b08e1000ac2a3c002b03a9000ac2b64002b03ab000ac13ac002b0109000ac0414002b0089000ac020c002b0081000ac01ec002b0079000ac0e94002b02c1000ac008c002b0725000ac21b4002b08e9000ac108c002b0869000ac0e9c002b020d000ac037c002b039b000ac0e5c002b0393000ac0e3c002b038b000ac00540057002b0025c0e24009703d90025c21c4009707570025c0e34009709db0025c2494009701a30025c0e44009703950025c0e64009703cf0025c0fec0097003d0025c012c030b03d500c2c1ecc030b062b00c2c110c030b061d00c2c15ec030b071f00c2c1484030b000900c2c186c030b064f00c2c2a44030b07c100c2c0fe4030b004905b94012e13b6004b856c8012e0046004b81d28012e0752004b84348012e0e4a004b81608012e0756004b82758012e00f2004b80408012e0106004b85478012e0346004b83b48012e124a004b803d8012e0a1a004b82118012e111e004b81d38012e0466004b805c8012e0afa004b83888012e00960185836e8061607960185838f806160a4201858004806160c36018583328061607d601858065806160eba018581028061600860185821e8061603f20185817a806160f520185810481cb2007b0389001ec0e34007b0391001ec0e54007b0399001ec0fec007b09db001ec1da4007b03a9001ec2b64007b03ab001ec13ac007b0083001ec2a3c007b039b001ec0e5c007b0393001ec0e3c007b03d9001ec2494007b0757001ec0e2c007b0105001ec03d4007b0089001ec0204007b0423001ec21a4007b03a5001ec30b4007b003d00c2c0ec4030b07cd00c2c1e64030b018500dcc0f540373075100dcc187403730b1b00dcc01240373066100dcc1b74037301ff00dcc2d84037304b300dcc0e840373063900dcc07dc0373034d04154061603fa018581c380616151e018581d48061615b2018581d58061609d60185803f8061600f2018581d28061605820185821180616111e0185843480616185a0185805c806160afa018583888061600960185836e80616079a0185846f806160db6018580108061610fe01858613806160b02018581f7806160cb20185818080f82009703a90025c2b64009703ab0025c13ac009700890025c1434009704230025c21a4009702ad0025c187400970b830025c15840097087d0269400f607f6003d81d4800f615b2003d81d5800f609d6003d803f800f600f2003d81d2800f60582003d8447800f610d2003d8616800f60af6003d82c3800f607aa003d836e800f60172003d81e6800f60e22003d846f80612005700150015c0ea400570ad90015c0eac005704eb0015c037c0057050d0015c238400570a8f0015c0424005701050015c0224005700850015c020c005700810015c01ec005700790015c0e94005702c10015c008c005707250015c21b4005704230015c21a4005703a70015c0834005702330015c00ac007b06ed001ec0144007b0391001ec0e54007b0399001ec0f3c007b03fb001ec00f40097071f0025c1484009700090025c1034009705ad0025c16e4009706df0025c0e1c009707690025c293c009701a30025c168c009702a10025c1d6c009700b90025c0f5400970b850025c110c0097057b0025c2dcc0f81003d81d4800f615b2003d81d5800f609d6003d806f800f60736003d81cb800f60726003d8286800f611c2003d8011800f610da003d8106800f616f6003d84ed800f6007a004b83788012e0ed2004b84968012e070e004b81d88012e0dbe004b830e8310a007b0023001ec0834007b03a9001ec2b64007b03ab001ec13ac007b00df001ec0e6c007b0397001ec0e4c007b0b7b001ec0fec007b050d001ec2384007b0109001ec0414007b00f5001ec0224007b007b001ec21b4007b0423001ec0e9c007b03a5001ec00cc007b00b9001ec0f54007b0279001ec110c007b057b001ec00f4009702bd0025c0ad4009707ef0025c132c009707c10025c103c0097004705b9400f60a1a003d856c800f60846003d81d2800f610d2003d83fc800f607f6003d8019800f60172003d81ea800f60af6003d8221800f611c2003d8547800f60752003d81d5800f609d6003d8084800f6020a003d8044800f60106003d8447800f60c02003d8324800f60b96003d82c7800f6081a003d85b9800f60fbe003d8025800f60746003d83dd800f611ee03a08019c2a3c006703a90019c2b64006703ab0019c13ac006700790019c1434006704230019c1614006705cb0019c10340067075d0019c004c0b45) (ReplayFast.packedGroup 3 0x830022c01fc008b03a50022c0b04008b00230022c1c94008b086d0022c23a4008b02330022c152c008b02690022c097c008b02630022c0944008b025b0022c0f64008b06dd0022c0e3c008b03cd0022c0e4c008b07690022c0e5c008b0b8b0022c0e6c008b0b6b0022c1084008b01a50022c0114030b02b500c2c2024030b022300c2c036c030b03a300c2c075c1395004d81d3801360a1a004d8470801360846004d861680136004a004d800a801361186004d854680136083a004d80d8801360056004d81c480136071a004d81c880136072a004d81cc80136034e004d8547801360752004d856c801360756004d827580136020a004d8041801360102004d81d2801360582004d8011801360e4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14f84388053e172a014f81368053e0726014f85b58053e072e014f81cd8053e10e6014f83a38053e1582014f81d18053e029e018584598272a008b004d0022c0e9c008b050d0022c2384008b04230022c30b4008b00250022c0054008b08c30022c2a34008b08dd0022c00ac008b0a8f0022c0ea4008b0ad90022c0eac008b04eb0022c0214008b) (ReplayFast.packedGroup 1 0x14f81d48053e15b2014f81d58053e09d6014f80848053e0046014f83928053e11d2014f82118053e074e014f81d28053e041a014f81198053e185a))))
def a9 : List (Nat × Nat) := [(10,0x7101e20e00648200082011), (21,0x17403880f10648200082011), (25,0x5540e202000a004f02080b4032011), (30,0xd605d12aa87101f00e005602a0132080027810405a011), (34,0xe203c41920990400104050011), (37,0x3880ee06f03601ae0d0067832415e099), (38,0xe203c419e0c904c8200082011), (144,0x3b587101e20ee07083781b00d606a034017c020), (167,0xba21c407883841a80d00670270100079033019008202c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b0005c01e4001703a50005c0b040017057b0005c060c001705870005c0e74001703d50005c1b9c001706df0005c02fc001708df0005c106c00170c350005c002c005705a90015c173407a50015801280056151e001581d48005615b2001581d58005609d6001580848005601ea00158041800560102001580118005610da001584748005608460015843480056074a001581068005604660015800a800ae0056004581c480116071a004581c880116072a0045802680116010a004580228063e17c6018f85b58063e0f9a018f83cc8063e030a018f83d18063e0746018f808a8063e072e018f81c98063e10e2018f85698063e079e018f83a38063e0472018f802e8063e0c3e0b60808ac0e94022b039b008ac151c022b087303a340116010a0045802680116008a01158015804560712011581c6804560722011581ca8045607320115800a80456044a0115810a80456151e011581d48045615b2011581d58045609d6011580418045601020115803f8045600f60115803c80456074a01158160804560046011583928045610da011584748045608460115843480456041a0115811980456051e011582bd80456172a011584ef804560842011582bf804560346011581cd80456079e011581cb804560726011581c780456022a018f81c58063e118a018f85d38063e1446018f843f8063e184e018f82908063e105e018f858b816aa010b004d0042c0114010b002b0042c0054010b00250042c2a3c010b03a90042c2b64010b03ab0042c13ac010b01090042c020c010b007f0042c01e4010b00230042c21b4010b08e90042c1434010b04230042c152c010b03d90042c14a4010b038f0042c0e4c010b03970042c0e6c010b05470042c1084010b057b0042c2f8c010b0b6b0042c0214031f08c500c7c0614031f07a300c7c053c031f077900c7c25bc0f6901858392806160756018581d3806161166018580eb8272a029f039b00a7c1084029f057b00a7c2f8c029f086900a7c0eac029f03a900a7c0e94029f023300a7c08ec029f081d00a7c1d1c029f023900a7c0174029f061f00a7c1414029f0a5b02a24021615b200858210802160af6008585b58021617c6008581d4802160756008582758021600fe00858011802160e4a008582868021608460085843480216074e008581d280216185a008583128021612de008583fc802160c4e008585f7802161152008581d18021603ae09ca8026c0114009b002b0026c0054009b00250026c2a3c009b03a90026c2b64009b03ab0026c13ac009b01090026c0414009b00f50026c0224009b00810026c01ec009b03a50026c0b04009b00230026c23a4009b04230026c0e9c009b02330026c053c009b004d0042c0214030b039300c2c0e5c030b039b00c2c1084030b01b500c2c15ec030b023b00c2c2f8c030b081d00c2c1f34030b079900c2c2b4c030b0c4f00c2c03ac030b087300c2c1534030b0a4100c2c0d9c030b0bbf00c2c0b9c030b0695029040216004a0085800a80216114e008580118021603b200858022802160056008580d38021607520085856c802160756008582758021601ea008580418021601020085803d802160e4a008584368021611d2008581d380216041a0085808a80216010a018585f18061616d6018584e5806160f5e018583d18061607460185810e8061614ce0185855680616046a05128042c0054010b00230042c0834010b08e90042c21b4010b03a90042c2b64010b03ab0042c13ac010b007b0042c0204010b00830042c00ac010b00450042c0454010b08c50042c0e3c010b038b0042c21c4010b004d0042c0094010b014f0042c229c010b03890042c0e34010b03910042c0e54010b03990042c0fec010b05af0042c069c010b050d0042c2384010b0a8f0042c0224010b008500c2c0e94030b02c100c2c108c030b086900c2c15ec030b0a2300c2c0164030b052100c2c0874030b07af00c2c0794030b01e900c2c30cc030b01b700c2c2c5c030b004903cf40136004a004d800a801360056004d802280136029e004d8453801360046004d80ec80136034e004d82868013611c2004d8547801360752004d856c801360756004d82758013601ea004d8042801360106004d80408013600f2004d81d2801360582004d83928013611d2004d843480136074e004d8106801360466004d80d18013610e2004d85ca801360a9a004d85c6801360726004d85b580136072e004d84e5801360736004d83d1801360746004d8026806160f5e0185810e8061614ce0185855680616046a051280a7c229c029f002300a7c0764029f01a700a7c0ea4029f0ad900a7c0eac029f04eb00a7c0414029f00f500a7c0224029f03a500a7c0b04029f086d00a7c08cc029f054b00a7c0f64029f038f00a7c0e4c029f039700a7c0e6c029f042100a7c06d4029f057b00a7c08ec029f01e900a7c2f8c029f081d00a7c0134029f07af00a7c0874029f0a6700a7c2ab4029f023502894013615b2004d8210801360af6004d85f180136114e004d826b801360752004d81d58013609d6004d807a8013600fe004d8286801360846004d843480136074a004d8616801360c4a004d84b7801360ff2004d8418801360c4e004d8295801360232004d80c78066a008b002b0022c0e24008b038d0022c0e44008b03950022c0e64008b00150022c069c008b00250022c1434008b08e10022c2a3c008b03a90022c2b64008b03ab0022c13ac008b00f50022c020c008b00810022c01fc008b00790022c0e94008b02c10022c008c008b07250022c108c008b08690022c0e9c008b020d0022c08cc008b0c2d0022c2374008b08c30022c2a34008b004d0022c0114029f07cd00a7c1e64029f014f00c2c276c030b0ad300c2c0ac4030b01a300c2c0e6c030b03cf00c2c1bbc030b076900c2c0e5c030b002100c2c21fc030b0c2700c2c0f34030b039300c2c215c030b038f00c2c0e2c030b06dd00c2c1874030b04f100c2c161c030b051b00c2c08bc030b0b6b00c2c0c241731) (ReplayFast.packedGroup 3 0x45807a8011601c20045803d8011600f20045843480116074e0045829f8011616f2004581c68011613b6004581c880116072a004581db8011607320045800580116076200458066801160dda0045846f801160dce0045802280136017e004d8620801360f96004d83b48013601a6004d81c380136170606de8022c14fc008b038d0022c0e44008b03950022c0e64008b03fb0022c0424008b00f50022c01fc008b03a50022c09dc008b03d50022c2284008b002b0022c0e8c008b08f70022c0e84008b03070022c19b4008b00ed027f400ae074a002b8075800ae0fae002b828f800ae09fe002b81848163a001703fb0005c30b4001706e50005c2a3c001703a90005c2b64001703ab0005c13ac0017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4581c780116185a0045801180116041a004582118011611d20045843680116074a0045816080116151e004582868011611c20045800a8011601ba0045837280116004a) (ReplayFast.packedGroup 0 0x4581d48011615b2004581d58011609d60045806f801160736004581cb801160726))))
def a10 : List (Nat × Nat) := [(5,0x3b51abcba01c4070035019e080024810405a011), (10,0x3880f10648200082011), (21,0xd5e1c40bf05e023c0e004001fc0f206002480e004001f), (34,0xe203c41c00cf0400104050011), (138,0x1a2438817e06702000fe07903801980c803e), (167,0x344955038817e09604401fa0f1070820009e03e01800b4040011), (194,0x7102000ff07883841a80af)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d85b080136008e004d802e8013600b6004d828e80136009a007d8466801f61502007d8463801f614ea007d8126801f60e22007d83eb81baa009b01a10026c008c009b01d90026c23a4009b0b750026c0054009b06f50026c21b4009b038f0026c1d5c009b03d90026c2944009b05e10026c0e1c009b0be10026c2234009b03a90026c2b64009b03ab0026c13ac009b01050026c0e94009b02c10026c223c009b08690026c30b4009b004d003ec15c400fb05e9003ec036400fb03b3003ec23dc1505004d85ba8013612f2004d82bd801360dea004d81c480136071a004d81c880136072a004d81cc801360bc2004d81c3801360752004d856c801360756004d8275801360212004d80408013600fe004d81d280136185a004d84cc801360dd6004d80fc801360fa6004d83eb801360816004d85b382a0a008b03170022c0e9c008b03370022c23a4008b086d0022c0e6c008b03970022c0e4c008b038f0022c1d5c008b03d90022c0e24008b038d0022c0e44008b03950022c0e64008b07250022c21a4008b03a50022c086c008b006f0022c06bc008b09990022c2d84008b01f90022c0824008b07a90022c0814008b015d0022c12bc008b01f3023040096185a002585ba800960736002581cb800960726002581c78009607160025831a800960dea002583ab8009607b2002581d2800960582002582118009610d2002581d48009615b20025858d800960092002585708009616c200258527800960c620025803780432002b03a9000ac2b64002b03ab000ac13ac002b03a5000ac0b04002b0023000ac21b4002b08e9000ac1434002b0423000ac0834002b0a8f000ac2384002b0025000ac0054008b00450026c013400fb00dd003ec0e6c00fb0421003ec15ec00fb0085003ec2dac00fb007d0051c06140f450085856c80216008a0085801180216041a008582118021611d20085843680216074a00858160802160752008581d58021609d600858547802160a1a0085847080216002a008580268021601ba008581cd802160842008582bd8021617c60085811980216186e00858569802160a92008581c9821c200fb03a5003ec2b6400fb0045003ec008c00fb020d003ec108c00fb08e9003ec21b400fb02c1003ec0ea400fb03ab003ec13ac00fb0a8f003ec143400fb08e1003ec005400fb004d003ec037400fb039b003ec108400fb057b003ec2f8c00fb0233003ec08ec00fb081d003ec03ac00fb01e9003ec009400fb0109003ec03d400fb00a3003ec020c00fb0869003ec0f6400fb0529003ec0e3c00fb0393003ec152400fb04ff003ec0afc00fb0235003ec0c2400fb04f3003ec144c00fb03c1003ec151400fb0537003ec02ec00fb0017003ec16ec00fb07e1003ec0b7c00fb02e5003ec135400fb0a6d003ec0254098d004d802280136002a004d8547801360752004d856c801360756004d82758013601ea004d8041801360102004d803f8013600f6004d803c8013600fa004d81d2801360582004d80118013610da004d821180136074e004d810680136185a004d8372801361892004d85298013611b6004d81cd801360dda004d8028801360722004d81ca80136076e004d81cc80136019a004d85f1824b2008b00150022c1434008b08e10022c2a3c008b03a90022c2b64008b03ab0022c13ac008b00830022c0204008b007b0022c0e94008b02c10022c008c008b086d0022c23a4008b04230022c0834008b0c2d0022c037c008b039b0022c0374008b06e50022c0114009b004d0042c0214017f03b1005fc30dc017f052f005fc0edc017f0399005fc0f3c017f0391005fc2a5c017f0051005fc237c02b50085802680216008a0085861680216004600858106802160846008584748021610da008581d2802160582008581d48021615b2008581d58021609d600858547802160a1a0085847080216002a0085806f8021607360085806e802160dca008580418021601020085803d8021610d2008580728021611be008583768021600a2008581c880216072a008581db8021607320085861b802160be60085802a809f2009b00450026c0ea4009b0ad90026c0eac009b04eb0026c037c009b039b0026c0e5c009b03930026c0e3c009b00230026c0834009b04230026c23a4009b086d0026c0e94009b02c10026c2a3c009b050d0026c2384009b00150026c0374009b00790026c223c009b08690026c14fc009b0b790026c03bc009b038d0026c276c009b03910026c0e54009b03b70026c0f3c009b05830026c02dc009b065f0026c1614009b06f10026c1e840e21004581d580116185a0045801180116041a004582118011611d20045843680116074a004581608011607520045856c8011609d600458547801160a1a0045847080116002a0045806f8011607360045806e801160dca004581a180116004a0045808480116020a0045807a8011601c2004580418011601020045803d8011600f2004583928011610d2004580ec80116008a004d8042801360dce004d8026802fe076200bf861b802fe0a5e00bf81db802fe073200bf81c8802fe152e00bf84ed802fe056200bf80d1802fe0ed200bf8523802fe070e00bf8063802fe0dbe00bf830e8043a010b0c2d0042c1b94010b0a8f0042c0e94010b02c10042c21b4010b03ab0042c0834010b0ad90042c2264010b01190042c237c010b01230042c1c74010b06ed0042c0144010b08ff0042c07ec010b05210042c0024010b03910042c225c010b04970042c0e54010b03b70042c087c010b02d50042c0e64010b05f30042c17340b1d004d81068013611d2004d84368013601ba004d8070801360106004d80408013600f2004d839280136111e004d8434801360752004d81d28013602ae004d8026802160562008580d18021600aa008582b980216148a008581cc802160ad6052e8026c01e4009b088f0026c21a4009b0a970026c0e44009b03950026c0edc009b03990026c30dc009b092d0026c09f4009b00bf0026c24ac009b0a2d0026c0a4c0e21) (ReplayFast.packedGroup 3 0x9790022c0f54008b00450026c18c4009b0a4f0026c2b84009b00470026c2d84009b04b30026c0a74009b064b0026c18cc009b00d1045e4011616ea0045800a801160dea004581cd80116072e004581c98011614a2004580118011610da004581c78011607b2004581c480116071a004581c880116072a004581cc8011611d2004581d48011615b2004581d58011609d60045803d80116010200458041801160112004581068011610e2004580ec801160342004584bc80116004a004580db801160af6004586168011607160045831a801160eae004582f080116070e004580848011600fe004581d28011605820045821180116111e004584348011603fa0045846f801160c660045802280136021a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4eb0022c037c008b039b0022c0e5c008b03930022c0e3c008b038b0022c18d4008b08e90022c1bd4008b086d0022c1d5c008b03d90022c2944008b020d0022c21c4008b03890022c0e34008b03910022c0e54008b03990022c0fec008b00830022c0204008b007f0022c01ec008b03a50022c0b04008b07250022c21a4008b03a70022c15ec008b) (ReplayFast.packedGroup 1 0x22c008c008b01d90022c135c008b0c2d0022c2dd4008b00150022c0ea4008b0ad90022c0eac008b))))
def a11 : List (Nat × Nat) := [(10,0x1c40788200082011), (18,0x1ac0aa81c409d04b0250118077034019e0c905782b015006b02080c005a010), (34,0x3b507101e20e00678324100041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2581d28009601ea002585ba80096002a0025837a8009601be002581cd80096072e002581c98009614a2002580118009610da002581c78009607b2002580188009600b6002583cc800960f9a002586168009607160025831a80096068600258474800960eae002581068009610e200258082800960112002580418009608460025843480096004a00a782018029e163600a780248029e0cc200a780ff8029e16c200a782598029e049600a780fb820aa004b03a90012c2b64004b03ab0012c13ac004b00df0012c0e6c004b03970012c0e4c004b038f0012c0e2c004b00150012c2dd4004b0c2d0012c18d4004b08df0012c18cc004b03170012c0e9c004b03370012c0204004b03a50012c03d4004b06f50012c2944004b00230012c21b4004b03d90012c00c4004b005b0012c1e64004b07cd0012c0834004b08710012c108c004b02330012c0e24004b038d0012c0e44004b03950012c0e64004b09d70012c0094014f03cf0053c0d0c014f08e90053c1d5c014f01090053c0414014f00e10053c0224014f00830053c01fc014f02c10053c1434014f088f0053c21a4014f00d70053c15c4014f010f0053c1874014f06dd0053c2014014f00450053c0e8c014f08f70053c0e84014f03070053c1984014f04c90053c2154014f04c10053c1cd4014f03bd0053c185c014f02210053c265c014f0b230053c25ac014f021d0053c0a44014f03b90053c047c12e90045846480116137203fe8018c0ea400630ad90018c0eac006304eb0018c037c00630b750018c0054006306f50018c0e240063038d0018c0e44006303950018c0094006303cf0018c30b40063039b0018c0e5c006303930018c0e3c0063038b0018c18d4006300230018c23a40063086d0018c1d5c006303d90018c29440063020d0018c21c4006303990018c0fec006305e10018c0e1c00630be10018c2234006301090018c0384006300890018c020c006300810018c01fc0063007b0018c0e94006302c10018c1434006304230018c223c006308690018c15ec006309790018c0f54006300450018c18c400630a4f0018c2b84006300470018c185c00630b1b0018c140400630b610018c12d4006304b30018c08e4006301b70018c18cc006301f70018c048c006300bf0018c031c006308cd0018c231c0063024d0018c0354006301010018c15c4006308830018c1bac006305f50018c12e4006300f10018c00c4014f00a7027d4031e014603b2805fc03f4017f0103005fc220c0d8d00a381d58028e068600a3847b8028e037e00a383f28028e065e0488803ec0c7400fb01bb0244401160af6004581ce80116002a004585ba8011612f20045861680116071e004581c5801160c6a004580118011611d20045837a8011610da004583ab8011607b20045852880116041a00458438801160712004581c6801160722004581ca801160732004582f080116070e004585f080116111a004581d48011615b2004581d58011609d6004580848011600fe004581d280116058200458286801160846004584478011610d2004581198011603fa0045846f80116062e004583198011601ae004582b8801161332004584838011603de00458022801f600fa00a380428028e014600bf802e802fe017600bf8463823c201770a83005dc23dc076500a380438028e111e00a381d28028e008600a382e18028e009a00a380d480f4a010b07d70042c147c0dd5007d8616801f616ea007d800a801f6071e007d81c5801f60c6a007d818b801f6074e007d819b801f60756007d81a1801f60046007d8474801f60dea007d8436801f60eae007d81ec801f614a2007d8106801f610e2007d81c4801f6071a007d81c8801f6072a007d81cc801f60bc2007d81c3801f617c2007d8446801f60752007d856c801f609d6007d81d2801f60582007d8286801f60846007d8434801f6085e007d80d7801f600e6007d8026801f600ba007d81d9801f61702007d8463801f609b6007d8126801f6044e0c18802ec041400bb0083002ec0ea400bb0661002ec190c0b39004d81d380136066e004d804080136074a004d84ec801360086004d80fd80136095e004d80f981182008b057b0022c0ea4008b0ad90022c0eac008b04eb0022c0384008b00890022c020c008b04230022c21a4008b01b70022c2c6c008b00490022c1e7c008b01ff0022c12cc008b055d0022c07dc008b06c70022c088412d9002581d580096185a002585ba80096002a002581d48009615b2002582758009601be002581cd80096072e002581c980096071e002581c5800960c6a002581a180096004600258474800960dea00258436800960eae002581ec8009614a2002581068009610e2002581c480096071a002581c880096072a002581cc800960212002580828009601ea00258070800960112002580418009601020025803d80096074a00258160800960a1a0025821180096111e00258434800960466002580ec800960342002580228009600b6002584eb800960f9a002583cc80096009a00258318800960c9200258087800960c3a0025836e80096100a0025801280176149e005d839a80176060a0616802dc0ec400b708cd053f401360752004d856c801360756004d82758013601be004d81cd80136072e004d81c980136071e004d81c580136002a004d85ba80136185a004d831a8013611be004d831980136008a004d80d0801360046004d80ec801360dea004d84368013607b2004d852880136041a004d8438801360712004d81c6801360722004d81ca801360212004d80828013601ea004d8041801360102004d8474801360846004d843480136074a004d83e6801360f32004d80268016e021a005b85b08016e077a005b802e8016e0092005b843a8016e0806005b81d08016e10c6005b847b80e8a009b03a70026c0cdc009b03ab0026c0d0c009b03890026c0e34009b03910026c0e54009b08690026c10bc009b03a90026c01bc009b01af0026c2d84009b03bd0026c01cc009b005d0026c21d40741) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xbb8011802ee10da00bb81d4802ee15b200bb81d5802ee09d600bb806f802ee073600bb81cb802ee072600bb81c7802ee07b200bb8040802ee058200bb8474802ee0eae00bb8528802ee071200bb81c6802ee072200bb8012802ee076e00bb8281802ee00ae00bb8021802ee185a00bb81c5802ee0c6a00bb8106802ee10e200bb81ca802ee073200bb81fd802ee0bc200bb81c3802ee17c200bb8446802ee01ea00bb803d802ee0a1a00bb8119802ee0af600bb802e802ee07aa00bb82f9802ee0c6200bb846f802ee0c6600bb8018802ee014e00bb805d802fe118e08f08053c0424014f007f0053c223c014f08690053c0364014f05710042400c601c600318064811b2004b03ab0012c30b4004b0b750012c0054004b03a90012c2b64004b04eb0012c037c004b039b0012c0e5c004b03930012c0e3c004b038b0012c18d4004b03430012c008c004b08e90012c1bd4004b086d0012c1d5c004b03d90012c2944004b020d0012c21c4004b03890012c0e34004b03910012c0e54004b03990012c0424004b01050012c03d4004b00e10012c0224004b00830012c0204004b007b0012c0e94004b02c10012c1434004b04230012c223c004b08690012c08cc004b00310012c016c004b09d70012c1f34004b07990012c0094014f06310053c1924014f010f0053c1874014f06dd0053c2014014f0a4f0053c2b84014f06170053c2c6c014f0305039a4009607520025856c80096075600258275800960102) (ReplayFast.packedGroup 0 0x2ee074a00bb81d3802ee16ea00bb800a802ee0dea))))
def a12 : List (Nat × Nat) := [(18,0x3880f10700324100041), (24,0x5e010007903b0184092029), (34,0x3819a1c2fc0ce04001fc0cc06402f013c07c03b), (38,0x7102820d804c82500ce03e01c00c0052024), (45,0x76b0e203c40f0020), (46,0x76a357871028208003e819806002d), (62,0x1aa0cd05e027413408c), (66,0xed45a70e205f823c08003f815004001f), (81,0x7101fa0fa07c03c41c00cd060027413408c), (83,0x1da8b4e1c40a082000fe06101c009004001f), (93,0xed41c40788380100041)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780038011e0482004780118011e041a004786168011e017e004783728011e008e00d3806980356073200d581ca80356072200d5829a80356071a00d581a1803560ba200d584cd803560a8200d5829f80356075a00d581d78035602a200d5802082b7201a700bf0069c011c01a70c2d0069c1b9401a7057b0069c01e401a700070069c08fc01a700230069c2b6401a703fb0069c24b401a703d50069c031c01a703910069c14d401a7038d0069c0d0c01a7099b0069c150401a703ad0069c050c01a700b90069c167c01a701f70069c14fc01a701510069c0c7c080d00c782108031e000e00c7811f8031e004600c7856c8031e0d2e00c7805d8031e0b8e00c780298031e178603ac805fc15ec017f0421005fc0384017f0079005fc2dd4017f0ad9005fc001c017f078b005fc0e4c017f038f005fc0e2c017f023f005fc008c017f0c2d005fc0e24017f09ab005fc0f64017f03db005fc0e34017f03ad005fc0ebc017f0153005fc0e44017f0c71005fc2ef4017f0395005fc1a5c017f0bbb005fc084c017f0399005fc288c017f0625005fc290c18d1004782bd8011e0842004780038011e047e004780118011e15b200478023802fe0a7e00bf81c6802fe072200bf81ca802fe0d2e00bf81cc802fe07f600bf8496802fe07aa00bf805d802fe0b8e00bf8029802fe178603ac8029c15840b31004786168011e0dca004782bd8011e00fe004780038011e0482004780118011e02a6004780238014e0732005381ca8014e0722005381c68014e1336005382a08014e075a005381d78014e1782005381a48014e09ca00538020814ca008f00230023c054c008f0c2d0023c1b94008f00070023c10b4008f00470029c15ec00a700e10029c01e400a702410029c08fc00a70ad90029c0fec00a7092d0029c0f5400a70053005fc266c017f0541005fc0eb4017f03af005fc2f04017f031f005fc1394017f065b005fc02e4017f002f005fc1274017f0685005fc07cc017f0561005fc18fc017f059901404014e0af6005381fd8014e07aa005384968014e0842005381cd8014e01c2005380038014e00460053856c8014e071a005381c88014e0176005381db8014e00a600bf8376802fe16a200bf85e180eb201770421005dc1a5c017700e1005dc01e40177023f005dc28e401770721005dc15840177009503824014e071a005381c88014e0af6005381fd8014e07aa005384968014e0046005380a98014e000e005382168014e0842005385ba8014e15b2005383c58014e07260053811f8014e042a005380e58014e0222005382e38014e102a0053805e8014e026a005381ef8014e00be005380178014e17860a848023c15ec008f04210023c0384008f007f0023c01e4008f00070023c0904008f023f0023c008c008f0ad90023c3174008f00150023c0e44008f038d0023c0e24008f099b0023c1504008f053f0023c0eb4008f03af0023c0544008f0bc10023c0d24008f031f0023c1394008f05330023c0104008f03fb0023c24b4008f03d50023c196c008f00b90023c1264008f01f70023c1e54008f002f029a401060d620041835f8010613fa0041829d8010601ee00418310801060dce00418376801060042004184ad81902005f02b70017c017c005f02c90017c15ec005f00890017c01e4005f0ad90017c0fec005f092d0017c0f54005f065b0017c02e4005f04990017c1c5412a90015821080056000e001580118005615b2001581ca800560732001581fd8005607aa0015862d80056178603ac8003c008c000f020d0003c08cc000f0b750003c2b64000f03a90003c0eac000f08e90003c21b4000f04eb0003c01fc000f00150003c1bd4000f00070017c0104005f002f0023c014c008f0b910023c010c17c5002f8011800be041a002f8474800be0752002f856c800be0756002f8275800be00fe002f800a800be000e002f8020800be0106002f8040800be00f6002f8436800be0466002f8012800be17c6002f8021800be0562002f81d2800be0846002f8011800be041a002f8474800be0752002f856c800be0756002f8275800be00fe002f800a800be000e002f8020800be0466002f8436800be00f6002f8040800be0106002f8012800be17c6002f8021800be15a6002f81cd800be072e002f81c9800be071e002f81c5800be16ea002f8616800be0c6a002f846d800be0c62002f8462800be0c66002f80178011e0dea004781c48011e071a004781c88011e072a004781cc8011e13ae004785b58011e0582004784348011e0faa004781db8011e034e0047802b8011e162e0047830e8011e0dba004784028011e149e00478023802ee0c0a04b2802bc087c00af0375002bc299c00af022303d74010e16ea0043837a8010e0a1a004386168010e15b2004382a58010e048a004381ec8010e11b6004384628010e071e004383188010e0c66004381c98010e12de004381cd80e5a00830b750020c1bd4008308710020c3134008303930020c0e6c072d002585ba800960dea002581d2800960582002582118009610d2002581d480096185a0025856c800960af6002584bc80096172a00258210800960736002581cb800960726002581c7800960716002581ec800960eae0025831a8009611b600258462800960c620025831980096149e0025801780096008e00258302812ca000f0b750003c0054000f06f50003c0e24000f038d0003c0e44000f03950003c0e64000f03a90003c2b64000f03ab0003c13ac000f00f50003c0224000f00830003c0204000f03a50003c0b04000f00230003c21b4000f08e90003c1434000f04230003c21a4000f03a70003c0834000f02330003c037c000f039b0003c0e5c000f03930003c0e3c000f08710003c2944000f038b0003c0f64000f07570003c0094000f03b70003c21e4000f05030003c1b74000f00410003c010c000f00570003c02ec000f005b0003c275c000f07cd0003c181c000f00e30003c00c4000f08050003c001c017f0ab9005fc100c017f040f005fc2b841125) (ReplayFast.packedGroup 3 0x3b833f800ee12a6003b8643800ee15ca003b80fc800ee007600d9817080366144e0aba806ac076401ab0a39006ac0eb401ab0153006ac090401ab0219006ac02f401ab069b006ac2fec01ab0bff006ac28ec01ab017b04794034e075a00d3819c8034e068e00d3851c8034e143e00d381208034e16ea00d3818b8034e026200d385838034e0e0200d3850b8034e144e00d3845a8034e159e00d384138034e0a5e00d3845c8034e079e00d380bd823ca017f00e1005fc01fc017f0079005fc02e4017f065b005fc1614017f0685005fc191c017f05cb005fc264c017f0561005fc07cc017f06ed005fc1824017f0983005fc0cf4017f0317005fc1b9c017f021d005fc04ac08b9004782bd8011e00fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x92d001dc0fec007703d5001dc031c00770c2d001dc1b94007702cb001dc082c00770421001dc001c0077023f001dc008c00770ad9001dc10b4007700bf001dc0eb400770a1f001dc1b9c00770945001dc034c007706ed001dc00ec01b300bd006cc03541835003b8216800ee0af6003b81fd800ee07aa003b8070800ee0112003b811f800ee0d0a) (ReplayFast.packedGroup 0 0x1dc15ec0077))))
def a13 : List (Nat × Nat) := [(3,0xe203c4100041), (10,0x38119742c00f107002000f2041), (18,0xed41c409604a023c11807082b015007002080c005c010), (23,0xed46af2e805041c00ba05b013c08a04101d80dc060011), (29,0x76a35797402820f107002a410004101d80c005a011), (32,0x702357174038a11e078838019e0cc05e02c015a0a9027810406e011), (33,0xe204781c20a803c8104050010), (35,0xed4141078838010004101800b0050011), (41,0x7023579550282080030815009e04d02280c0040011), (43,0x8f04001c20d006482740b603e01d808003e016), (93,0x3811abccba5540e2850410006102480c0040011), (99,0x1c08d5e65d2aa05041e20800308104060011), (105,0x1ac038a0f105d02bc1580a904e826409c041), (106,0x1ac038a0f106782bc1520610288138082011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b6805bc1504016f0153005bc0ebc016f03ad005bc01fc016f0079005bc0904016f023f005bc196c016f0103005bc2614016f00b5005bc02dc024700b90091c02a4024702830091c2e84024708090091c03dc0dcd01118616804460dca011182a08044609ca011181a4804460046011180a980446000e011181d780446075a0111812080446047e0111856c80446134e011180818044612620111834680446177a0111835e8044601ee01118109831fa020705410081c0c7c020701530081c196c0207059f0081c1274020701f70081c07cc020708350081c1d2c020704070081c225402070afb0081c071c102900df80118037e02a600df80038037e075e00df81d68037e01c200df85ba8037e15b200df83c58037e072600df81208037e047e00df81c68037e072200df84d38037e01be010381eb8040e01e2010383738040e15c6010383818040e0202010380108040e18fe0103803381772020302130080c01a402030c0d01ef403c603b200f180b8803c6023200f18276803c60d7600f180a5803c6029200f1809b803c6027200f183b2803c6031a0894806fc0e3401bf0391006fc008c01bf0153006fc001c01bf03af006fc0eb401bf0109006fc038401bf0b75006fc2b6401bf078b006fc0e4c01bf0241006fc037c01e309310078c2c7401e3068d0078c1a9401e306af0078c1c8c01e3041f0078c1d9c01e30bd70078c22e401e30b490078c31fc01e307b10078c0ec401e300150078c1a5c17b900df82168037e075a00df81c68037e072200df84d38037e02a600df81d78037e00fe00df803c8037e16ea00df856c8037e0f1600df81c98037e048200df811f8037e12f600df832d8037e0b3e00df824e8037e008e00df821c8037e175a00df819a8037e127200df85eb831e2008f02c90023c0224008f0ad90023c0f7c008f005f0023c0adc008f071504aa400ee01c2003b803c800ee16ea003b856c800ee000e003b83c5800ee0726003b81c7800ee0716003b811f800ee0046003b82bd800ee0842003b8023800ee007600df81c48037e07b200df81c68037e072200df81ca8037e002a00df81cc8037e07f600df84078037e07aa00df80638037e01be00f185e2803c6178600f185d3803c60d5a00f18010803c60cfe00f183fe803c60c8e00f1804a8171a01bf0007006fc108401bf0723006fc203401bf039f006fc223401bf0395006fc0e6401bf03fb006fc1a5c01bf06af006fc1a9401bf068d006fc008c01bf0153006fc090401bf0ad9006fc0eb401bf03af006fc1e4401bf0561006fc107c01bf0767006fc1fcc01bf0b49006fc22e401bf07b1006fc084c01bf03b3006fc078c01bf03b5006fc164414f5003b8023800ee00f2003b8003800ee0482003b8011800ee15b2003b801d8037e073200df83558037e0d7e00df82a98037e072a00df84578037e072200df81c68037e0a7e00df806f803c601ca00f1807e803c60a7a00f1842e803c60d8200f18645803c610ae00f182c68171201bf0399006fc0e5401bf00df0078c14d401e300230078c054c01e303910078c0e3401e300070078c154c01e306bf0078c1aac01e300790078c090401e3023f0078c2b6401e303ad0078c0ebc01e306c10078c036401e3041f0078c2c4c01e308cf0078c23e401e30a450078c2d2401e302130078c1b9c01e307b10078c008401e307fd0078c120401e305c50078c31d40a8500df80118037e02a600df80038037e0d5600df84578037e073200df81ca8037e0aa600df835f8037e0d1e00df83588037e0aa200df803f8037e00f200df81208037e047e00df856c8037e085a00df806f803c601ca00f1829e803c60d8200f1806c803c6163a00f18522803c601e2010183768040601fa0101837380406128a0101842e8040610fe010183fe804060cae01018361804060c1a05ce807ec05ac142500f18616803c60dca00f180fe803c6142e00f18645803c61022085c8072c234401cb017b04794037e085a00df80a98037e073200df81ca8037e072200df83558037e115e00df835f8037e0d6200df829d8037e0aa600df86168037e0dca00df81658037e041600df803c8037e048200df856c8037e075a00df81d78037e0d8200df820f8037e0ece00df82c28037e117200df85658037e042600df806c8037e01be00e5806e8291201bf0089006fc298401bf098f006fc020c01bf0769006fc1e8401bf0387006fc1b7c01bf02ad006fc13c401bf072f006fc28dc01bf0437006fc12cc01bf022f006fc0ba401bf03c3006fc150c01bf01f7006fc06cc100100dd804480376010e00dd803f80376054a00dd8368803760c8a00dd8104803760dce00dd823480376175200dd8102803760ca20532806cc08fc01b3065b04c5400ee185a003b8372800ee008e003b8105800ee0af6003b8210800ee01c2003b803c800ee000e003b8011800ee15b2003b81fd800ee125a003b81ea800ee018e003b81c8800ee071a003b829f800ee007600d9829a80366017e00d981d680366143e00d980b3803660dce00d9806c803760dda00dd806e8037e104a00df860d8037e181206cc806ec001c01bb0a1f006ec1b9c01bb03ad006ec008c01bb0153006ec15ec01bb092d006ec0fec01bb03d5006ec031c01bb0391006ec30b401bb06e5006ec108401bb00e1006ec01ec01bb0241006ec08fc01bb0ad9006ec035401bb0c0d006ec1a1401bb0533006ec1be401bb0c87006ec2a8c089100d9800380366075a00d9819c80366004600d980b380366147200d9850f8036602a600d98616803660dca00d981208036616ea00d9856c80366026200d98219803660e0200d9848480366142200d980f38036603d600d984d980366159e00d9850b803660a5e00d9845c80366079e00d981bf8036601aa00d984e68259a017f0421005fc0384017f0079005fc08fc017f065f005fc02e4017f0589005fc296c017f059f005fc1614017f0685005fc2fec017f01f7005fc0eec017f0561005fc1fec017f0127005fc0dac017f06ed005fc088412d9) (ReplayFast.packedGroup 3 0x12782348049e026e0764805bc001c016f0241005bc008c016f0153005bc0ebc016f003b005bc037c016f0541005bc2f04016f0079005bc0444016f0391005bc14cc016f02c1005bc30b4016f06e5005bc1394016f0349005bc0eb4016f007f005bc08fc016f0ad9005bc0b24016f042d005bc2be4016f00b70093c319c024f0a470093c1c3c024f01230093c1b9c024f0c250093c21fc024f0c270093c18740a35012380038048e085a012381648048e0112012385308048e0a66012381608048e0046012380a98048e075e012380ec8048e075a012380708048e010e012381208048e15b20123808c8048e176a0123806e8048e0f7e012383b48048e070e0123836f8048e05560123830e8048e0fea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb75006fc2b6401bf078b006fc0e4c01bf023f006fc25ec01bf065b006fc167c01bf049d006fc011c01bf0baf006fc1b9c01bf0063063c402de004600b78003802de075e00b780ec802de185a00b78372802de007600b7803c802de02a600b7806f802de0a8200b7818f802de022200b7805b8049e0a6a012784438049e02860127831d8049e0ece) (ReplayFast.packedGroup 1 0x1bf042d006fc0eb401bf038d006fc0e4401bf09a7006fc0ebc01bf007f006fc01e401bf))))
def a14 : List (Nat × Nat) := [(29,0x76a0a083c41c008002080c0050011), (35,0x6362fc95502820ba05b014008203b018004401c00d), (91,0x6af2e805041e20e006002a410004101800b0050011), (95,0x1c08d5e5d02aa07142820bb04e82000c204f01800b4040011), (108,0x6ae2aa071422004f01800b4040011), (110,0x18d0ba0141077033c18a0ba05802bc15208e030813c08203e01e00ec026011), (111,0xbf25d02aa07142820f1070030015e0ad02080ec060011), (114,0x1e20e406a033c18a0c105782a4108041), (120,0x78833c18a0bb05782a413e045), (126,0x3b81c80c105782a413e084), (128,0xc6c5f906783141600af054810407e01f), (129,0x2fc15502200f106282f015e0a9028013c08a03001600a0040011), (136,0xcba5f82e804401e20e006002a410004101800b0050011), (145,0xd5e6342e815542820f106002d815209f04001840a805002080f8076011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x123842b8048e0932012383238048e01be012381098048e00c6012380348048e07ae012381ef8048e06460123857a8048e0182012384988048e0de20123839d8048e012a07048060c08fc018305890060c197c01830c0701dd40196000e006581d68019600760065805b8019601b60065829f80196071a006581c880196134e0065801180196075e006580ec80196185a006583728019601c2006585ba8019615b2006583c58019604820065800080196126200658378801960d1a00658352801960e460065844c80196024600658056801961306006580328030607ae00c180b880306192a00c1837680306125e00c181d880306190200c183d880306047a00c1860a81b8a00cb00070032c0eb400cb003b0032c02dc00cb00db0032c14fc00cb038d0032c0e4400cb09a70032c2b6400cb0c2d0032c1b9400cb00010032c1bc400cb00e10032c0ebc00cb00230032c048c00cb00ad0032c0dac00cb09830032c24c400cb068d0032c226400cb07230032c1abc00cb00790032c161400cb023f0032c162400cb02cb0032c076400cb009d0032c1cec00cb0b290032c030400cb03b10032c050c00cb006505e94050e000e014382168050e1262014381d68050e0212014380448050e0046014385308050e05c2014383f88050e0dda014385ea820fa013b0221004ec1bc4013b0b1d004ec263c013b0931004ec14fc013b038d004ec0e44013b0105004ec020c013b0217004ec005c013b066f004ec0274028704ad00a1c1e14028704f100a1c20dc028707a100a1c0d3402870c6100a1c22ec0287024f00a1c08a40287092f00a1c2254028703b100a1c1ec40e910123829f8048e071a012381c88048e1262012383528048e0d1a012380708048e00f20123811f8048e10ae012383238048e0e76012382c68048e012a012383768048e1032012380bc83252000300790000c269c000305850000c08fc000305890000c03840003065f0000c196c00030a5b0000c167c0003040f0000c171c000306470000c07dc000300010091c177402470b010091c07cc024706ed0091c329c0247021d0091c17e402470c8f0091c3234076100db80038036e075e00db81d68036e051600db80708036e00fe00db81208036e047e00db80118036e15b200db80a98036e01b6012381c88048e0246014383738050e0042014380ab8050e0d86014380a18052618ce01498523805260ed201498342805260c8a014983628052601ae014981c3805261306014981b5805260dbe0149816e8052605c60149830e8146a0287007900a1c2b64028703ad00a1c00840287085700a1c0e440287015300a1c0b2c028703af00a1c01fc0287023f00a1c197c0287013100a1c14d40287014300a4c16140293064700a4c264c0293064500a4c32240291015781098055e181a06f880a4c0eb40293002100a4c0ebc029304a500a4c191402930b1100a4c177402930bfb05894050e0a6a014380a98050e075e014380ec8050e075a014381208050e04320143805c8050e0152014380558050e0d36014382ee8050e1742014385fa8050e11ce0143856d8050e1626014383d882bfa02630ad90098c01e40263065f0098c0084026308570098c054c0263023f0098c16240263007f0098c018c0263013100a1c167c0287064700a1c3194028700d700a1c2c44028705dd00a1c322402870bfb00a1c2bb402870a1b0299404c60042013180a9804c603b201318120804c604320131805c804c601520131834d804c60bba01318404804c60946013185fa804c60a660131801b804c60ece013181dd804c6082a0131809a804c607ea01318234804c6029a08948091c036c024703910091c008c024701530091c0b2c024700070091c0ebc024701d90091c0eb4024700e10091c0224024700870091c09040247023f0091c2b6402470ba90091c03c4024705330091c14d402470af90091c2ed4024701310091c319c02470a470091c1a1402450131811f804c6075a0131803c804c615b2013182c4804c60596013181d7804c604820131832f804c60cb60131852d804c614360131810c804c6017201318054804c60156013182ee804c617420131857f804c617ea013183d88239a01b70007006dc0ebc01b703ad006dc038401b7007f006dc01e401b7023f006dc008c01b70ad9006dc269c01b70585006dc036c026306e70098c008402630ae30098c215c026304990098c191c026300df0098c084c026301270098c1694026300950098c24c40263070505234049e02a6012780ec8049e0482012786038049e1936012783b38049e0d3608b8806fc0eb401bf06e7006fc008401bf0ad9006fc31fc01bf05ed063c4036e004600db80a98036e000e00db81d78036e03b200db81d68036e185a00db83728036e01c200db81208036e15b200db808c8036e01b600df84988037e148e00df81cd8037e0d1a00df83528037e0e4600df820f8037e11ce00df845c8037e0f6200df80bc8037e076200df859f8037e176600df83e58037e039603b6806dc01e401b709a7006dc161401b7023f006dc162401b700e1006dc197c01b7065b006dc296c01b7040f006dc191c01b705c7006dc000401b701f3006dc177401b70b01006dc1bb401b7021d006dc0cf401b70317006dc04ac08b900b78011802de000e00b781d7802de03b200b781d6802de007600b78070802de16ea00b7856c802de0f1600b781c9802de071e00b7805b8036e0a7e00db82938036e071a00db80a88036e072200db84d38036e01be00db81eb8036e182e00db854d8036e042600db80b88036e074600db83738036e18fe00db806d8049e0042012782ee8049e0e060066806fc0e3401bf0391006fc008c01bf0151006fc001c01bf03af006fc0eb401bf0109006fc038401bf0b75006fc2b6401bf078b006fc0e4c01bf0241006fc0b2401bf00df0093c24c4024f0b1d0093c1a34024f06a50093c1abc024f07230093c1a5c024f0bbd0093c2f5c024f0c7f0093c05e4024f0bdd0093c2ee4024f00150093c23bc0761) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdb85f98036e03b200db834d80392016f0007005bc287c016f06e7005bc28e4016f0023005bc0554016f007f005bc01ec016f0b75005bc2b64016f078b005bc0e4c016f0241005bc08fc016f0c2d005bc0e34016f0391005bc2f0c016f0931005bc3294016f0b9f005bc301c016f0c9b005bc2fcc016f01d9005bc1d9c016f069b005bc3274016f0b2d005bc2d14016f08ed005bc0f7c016f03d7005bc088c016f0aa3061840196185a00658372801960076006580708019600fe0065803c8019616ea0065856c80196000e006583c58019607260065811f801960046006581d680196016e0065806d801960a7e006581c6801960722006584d3801960b0a006580328048e0dce012380108048e15c6) (ReplayFast.packedGroup 2 0x24700230091c0554024700070091c0904024701d90091c08640247069b0091c287c024706e70091c30b4024706e50091c08fc024702330091c2b64024700d50091c303c02470c9f037f4036e000e00db851c8036e143e00db80118036e02aa00db81208036e178600db86528036e173e00db86038036e1936))))
def a15 : List (Nat × Nat) := [(0,0x1daccba5d02aa07142820e004f827410004f01800b4040011), (50,0x1abcba0141078838018008002080c0050011), (78,0xed66af2e815542820f107203801a80a804f827410006402e816409a04501e00ec06002d0140044014004), (91,0x17e4ba014107883801820800270104060011), (96,0x32e955038a110045013c098030016808002200a), (109,0x1974ba00f107003041520800270104060011), (111,0xcba5d00e284781c00c004f020008203e018004401a009), (145,0x17402820f10678304152080030814409c04101f00c002200e), (147,0x65d0e283c419e0be05782a4098048), (152,0x6c331a155038a141078838019e0af054813c08203b01800b403e011), (171,0x63406783141600af054827808203f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23004dc25ec0137065b004dc167c0137049d004dc026c016f00b70069c149c01a7065f0069c215c01a707fb0069c2fcc191500b780fb802de072200b78616802de0dca00b781a3802de02aa00b785ba802de15b200b783c5802de048200b7841a802de115e00b78557802de0dce00b7863c802de042600b78031802de0f0e03d6804dc01e401370ad9004dc08fc0137065b004dc14fc0137038d004dc0e44013709a7004dc30b4013706e5004dc143c0137044d004dc27e4013706a5004dc328401370ca3004dc31dc04e90035804c800d600ca0035801d800d601c200358003800d6047e00358011800d6185a0035856c800d6016e003584cd800d601a600358633800d6148e00358342800d6006a009b80108026e0dce009b84038026e01aa009b85088026e03ce009b80f58026e06fe009b81be8026e0762009b83df8026e0f960966801ac034c006b0a47001ac001c006b0c67001ac24c4006b0339001ac008c006b0155001ac0384006b0079001ac08fc006b0c2d001ac2b64006b0857001ac1264006b0647001ac07dc006b01f3001ac1cdc006b00d5001ac1b9c006b00d7001ac260c006b036b001ac0254006b0221001ac2fa4006b05c7001ac1bec006b009b001ac0b14006b0035059840356115e00d5842480356185a00d5837280356068e00d581208035616ea00d5809680356100e00d5807e803560e0200d5824880356158a00d580f5803560a1e00d58092811aa01a700070069c08fc01a700790069c2b6401a705890069c212401a70c2d0069c1b9401a70b750069c25ec01a7065f0069c196c01a70a5b0069c034c01ab0585006ac191c01ab05cb006ac1dfc01ab070106454034e07f600d381458034e185a00d383728034e021200d380828034e01ea00d3803f8034e000e00d381208034e004600d381198034e15b200d3810c8034e017200d384d38034e0bba00d383d98034e07aa00d386448034e174200d385fa8034e088600d384578034e11ea00d3807e8034e142200d380f38034e03d600d384528034e0dce00d3804d8034e076200d385888034e074200d3864c8034e058e00d381838034e0c2600d3852c8034e0d320ac8805bc01e4016f0007005bc08fc016f0023005bc2b64016f038d005bc0e44016f09a7005bc02dc01a709310069c291c01a7068d0069c2f1401a706e70069c008401a707fd0069c322c01a7065702e3402de000e00b781c6802de072200b784d3802de067200b78011802de02aa00b78616802de0dca00b78070802de00fe00b7803c802de16ea00b7856c802de0f1600b781c9802de047e00b784bd802de0cb600b782cf802de093a00b780f9802de0e6e00b7805b8034e0dce00d3863c8034e042600d384f68034e00c600d380348034e074600d381eb8034e07be00d383e88034e0f8a00d380ee82252016f0339005bc0554016f0737005bc22bc016f023f005bc2f14016f0bab005bc04b4016f00fd005bc1774016f0b01005bc2f1c016f031b037e402660046009980328026602aa0099801d80266020a0099804180266000e0099812080266016e009984cd802660a7e0099804c8034e126200d385238034e01a600d584b280356174a00d584128035613a200d5810b803560cde00d581d08035603d609368069c24c401a700db0069c0e4401a703390069c082c01a700070069c287c01a706e70069c28e401a700230069c055401a70c2d0069c1b9401a701050069c020c01a700790069c090401a70b750069c2b6401a701d90069c28cc01a700d50069c0ec401a700d30091c085c024700170091c1ccc0247066f0091c1254024701f90091c0e84024701f30091c289c024701eb0091c2544024707370091c14cc024703a30091c2ff4024704410091c0684024706ed0091c27fc18d900d381208034e17f600d385ff8034e17d600e4804cc008c01330007004cc287c013300db004cc026c013306e7004cc08fc01330ad9004cc034c0133009900094026e0722009b819c8026e0426009b84f68026e128a009b837c8026e0746009b821c8026e0fa2009b83e28026e03ba0894804cc036c01330391004cc0b2c01330007004cc287c013306e7004cc020c01330241004cc08fc01330023004cc08640133009b004cc0264024701f90091c1124024701ef0091c1cf4024705fb0091c27140247022f0091c0dfc02470a5d0091c05ec1171009b84f68026e0df2009b81d18026e082a009b80f38297201330219004cc001c01330a39004cc008c01330155004cc30b4013306e5004cc08fc01330ad9004cc048c013305dd004cc0a1c01330825004cc306c013301cb004cc29cc013308af004cc026c0133009900a1c1cfc19610123810c8048e143e012383738048e047e0123805e8048e1836012384e28048e193e012381bf8048e165603a28069c036c01a703910069c082c01a700070069c287c01a706e70069c28e401a700230069c055401a700e10069c01e401a702410069c08fc01a70ad90069c076401a70a330069c055c01a703b10069c0b1c01a700130069c086401a700d30091c1a6c024705350091c300402470c090091c143c0247044d0091c27e40247012300a1c0a0c02870c7300a1c07ac17f90013803c8004e0286001382248004e06de00138009812520287007f00a1c01e40287049900a1c191c0287000f00a1c264c028705cb00a1c1284028706ed00a1c07fc143100d380118034e03b200d3806d8034e072200d380038034e143e00d383738034e02aa00d3803d8034e048200d3811f8034e185a00d385ba8034e15b200d3810c8034e0d3600d380698050e03f2014382248050e0052014383dc8050e03de0143814b8050e0a66014380728050e105a014380c48050e030e09fe8069c008c01a701550069c001c01a702410069c076401a702190069c1a6c01a7042d0069c036c01a703910069c287c01a701570069c02dc01a70a390069c30b401a706e50069c020c01a700790069c048c01a705dd0069c034c028706ed00a1c270c02870ba100a1c2fec01c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x53f004dc0e3401370391004dc269c0137009b004ec24c4013b0b77004ec2df4013b06f1004ec1a34013b06a5004ec1abc013b0723004ec1a5c013b08af004ec02dc013b06e7004ec1df4013b016b004ec2abc013b0771004ec2574013b0b41004ec245c013b0527004ec0f5c013b0a79004ec2064013b0b0f004ec26d4013b009d0069c1bb401a70a07039d402de0a7e00b781c6802de072200b78498802de0d1a00b78378802de134e00b7803c802de047e00b7856c802de004200b783fe802de191600b7832b81cea01370099004dc001c01370035004dc14fc0137038d004dc0e44013709a7004dc01940137007f004dc01e401370b75004dc2b640137078b004dc0e4c0137038f004dc08fc0137) (ReplayFast.packedGroup 2 0x1960d82006581cc80196072a006581c880196071a0065829f8019604820065811f8019601b2006582a08019606920102801ac30b4006b06e5001ac00ec006b00e1001ac2dd4006b0ad9001ac001c006b078b001ac0e4c006b038f001ac0904006b023f001ac008c006b0065001ac0554006b0099001ac090c006b09b7001ac00d40137))))
def a16 : List (Nat × Nat) := [(9,0x2e815502820c1028011407c030016808003e011), (26,0xd5e5d00a083c41c008002080c0050011), (50,0x357155038a11007882bc13a04f01800a0040011), (91,0xba05550e285041c00c1054020009e04101800a003e011), (106,0xba01c507883901c00c105782a413e041)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d007fc32bc01ff03d7007fc0e8c01ff0237007fc0e8401ff01e3007fc077c08e50049803c8012615b20049801a8012616ea00498003801260f16004981c980126071e0049804e8012607b6004981d68012610ae004981c480126071a004981c880126134e0049824e801260076004981208012607b2004980118012602a6004981d78012601a6004981d880126058e004980328012603b20049807a80126047e00498024803fe07ae00ff8076803fe07be00ff807f80496012a0125804b8049608da0125865780496046e01258075804960742012581d18049603be012580b98049603c60472807fc042401ff00f5007fc038401ff023f007fc2fa401ff0af7007fc2fac01ff05c7007fc2c4c01ff05dd007fc0e8c01ff0ab1007fc03ac0e8500ed80b7830320093003b0024c00d4009303890024c2dd400930ad90024c001c0093078b0024c0e4c0093038f0024c0f64009303ad0024c0ebc009300790024c019400930be70024c0904009300230024c054c009300d30024c0ec40093009d0024c0f6c009302cb0024c0e34009303910024c269c009305850024c1274009300ff0024c07cc009308570024c0b1c009300e10024c00540093061d0024c0e54009303990024c03d4009300830024c08fc0093042d0024c0494009303df0024c04b40093008d0024c160c009300950024c025c009309970024c11b4009304ab0024c03b4009302bf0024c22ec0093004900a1c2adc109d012d8216804b6075e012d80a9804b60482012d85f4804b615ee012d864d804b6024e012d82e3804b61692012d8243804b60bba012d80f182e4a024b061d0092c0764024b01530092c0424024b00f50092c0224024b00830092c08cc024b04390092c3034024b01350092c0cd4024b01770092c2054024b09390092c1154024b03a30092c08ac024b01c70092c1d9c024b02030092c15dc024b0a010092c2254024b04690092c2284024b05d90092c08b4024b02090092c0534024b06d10092c12d4024b07650092c0bdc024b01f10092c1eb4024b03ed025f403fe058e00ff8070803fe071a00ff81c8803fe002a00ff830e803fe004600ff80ec803fe072a00ff81cc803fe02a600ff8084803fe01ea00ff8044803fe010e00ff85ba803fe15b200ff8003803fe0f1600ff81c9803fe048200ff811f803fe175200ff8078803fe07be00ff81eb803fe176a00ff81d1803fe0aee00ff83a3803fe0fb200ff8075803fe01fe0125814c804960e8601258288804961176012582ec8049605fe0a34804ec0384013b0035004ec0e24013b038d004ec0e44013b003b004ec001c013b0241004ec2dd4013b0ad9004ec1e2c013b0393004ec0e3c013b03d9004ec008c013b0153004ec0ebc013b00d3004ec0ec4013b0015004ec1874013b0065004ec0eb4013b023f004ec2f04013b03df004ec0274024b00210092c02b4024b00af0092c0494025b00f10096c048c025b005f01eb4049616ea0125856c80496000e012583c5804960726012581c780496071601258379804960db6012584c1804960f9601258065804960ef6012583108106a024701d90091c054c024700890091c021c024700f10091c0f5c024702c90091c2ed415fd00d383d882f7a013b031f004ec0e44013b03ad004ec269c013b0153004ec01e4013b0b75004ec2b64013b078b004ec08fc013b0499004ec1274013b01f7004ec07cc013b0795004ec1684013b03d7004ec0ec4013b02c9004ec017c013b0099004ec0e84013b0963004ec026c013b05c7004ec08541761009b849f81772013301d1004cc0d2c08a10065801180196000e006581d78019603b20065801a801960712006581c6801960722006581d680196134e006585ba8019615b2006583c5801960726006581c78019607b2006580a9801960076006580848019601c20065803c8019604820065811f801960cb6006582cf801960b02006580fb8019600ca009981ed802660b0a0099832f8026614b60099864d80266024e009982e380266180e009985f9802660182009985a4802660426009982ee802660f6200998648802660762009982fc80266167a009981b5802660742009981108026603c60099839f8026603aa00998400802660746009980e580266032e009984b082ac200cb01f70032c054c00cb038d0032c0e4c00cb031f0032c2f0400cb07950032c011c07ad0035803c800d6000e00358120800d600460035856c800d6006a006581cc801960d560065835f801960aa6006581ca801960722006581c6801960a7e006580328026613360099806a8026601ca009983738026610ba0099829e8026610ae00998360802660b8a0099832b8322a00cb00230032c00d400cb03990032c0e5400cb03910032c0e3400cb053f0032c054c00cb00070032c1aac00cb08af0032c154c00cb06bf0032c30b400cb06e50032c00ec00cb00f50032c021c00cb007f0032c01e400cb02410032c08fc00cb0ad90032c0eb400cb03af0032c1b0400cb07670032c107c00cb08ad0032c2d2400cb02130032c1ec400cb03b10032c0b1c00cb0065004cc2ddc0133098f004cc2c7401330099004dc15040137009b004ec1b9c013b0021004ec1274013b0857004ec1714013b0543004ec0254013b0097004ec31d4013b069d01d04026e0762009b80a98026e0d56009b82a98026e115e009b81d78026e0ece009b84568026e0426009b81208026e0d7e009b820f8026e1692009b81cc8026e072a009b81c88026e0d1e009b86168026e0dca009b81068026e1752009b83898026e02f2009b82998026e0746009b859f8026e17da009b80e58026e0256009b8568827f201330153004cc1aac01330553004cc22bc01330767004cc22b401330213004cc0e6401330395004cc0e44013306bf004cc1a3c013306b1004cc30b4013306e5004cc090401330ad9004cc0d24013304e5004cc2f04013309fd004cc14cc01330621004cc03dc01330041004cc2104013306e7004cc187401330377004cc1d4c01330c27004cc0a9c07dd) (ReplayFast.packedGroup 3 0x78b0035c0e4c00d7038f0035c0e2c00d7023f0035c10b400d7006b007fc0f7c01ff0123007fc1bcc01ff07cb007fc04b401ff077b007fc19d401ff01cb007fc068401ff073f01d0401ae03b2006b80a9801ae175a006b809a801ae0db6006b8234801ae070e006b8104801ae0da207688024c00d400930b750024c2b64009300070024c1e2c009303930024c0e3c0093009d0024c0f6c0093003b0024c0904009303d90024c008c009301530024c0ebc009300d30024c0ec4009301d90024c0e240093038d0024c0e44009303ad0024c269c009300f50024c01e40093023f0024c1274009308570024c012400d702130035c303400d701270035c0f7c00d700950035c025c00d7005f0035c01ac01ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b856c801ae0f16006b81c9801ae071e006b81c5801ae047e006b8035803fe07ae00ff8078803fe01da00ff81c1803fe0db600ff81ef803fe040a00ff81c3803fe0b2a07688035c090400d701530035c0ebc00d700d30035c0ec400d702c70035c076400d7038d0035c0e4400d703ad0035c269c00d700e10035c022400d70b750035c2b6400d7) (ReplayFast.packedGroup 1 0x6b8120801ae02a6006b81d7801ae01a6006b81d8801ae058e006b80ec801ae071a006b8043801ae16ea))))
def a17 : List (Nat × Nat) := [(26,0x5d00a083c41c008002080c0050011), (36,0x2820f1070030010004101800a002200e), (50,0xaa8141078838018008002080c0050011), (53,0x1dacbf25550e285041e20e006002bc15208e037017808203e01e008803c011), (76,0x1fa0f105802b414808c), (77,0x35885041c007d03c8104076037), (78,0x2820f1070030015a08002080c0050011), (105,0x3e41e20cf06282c0152011), (118,0x33c18a0bb05b82c015e0a9)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f81208017e185a005f802f80196042e006582cb80196013e0065849880196148e006581b9801960d1a00658352801960e460065835e801960dce0065820f801960ece0c7a802fc30b400bf06e5002fc00d400bf0079002fc001c00bf03ad002fc269c00bf0ad9002fc127400bf0009002fc1bb400bf0317002fc07cc00bf0499002fc08fc00bf0985002fc182c00bf057d002fc008c00bf03af002fc076400bf00e1002fc01fc00bf0b75002fc1e2c00bf0393002fc171c00bf0c07002fc177400bf0931002fc2c0400bf0385002fc329c00bf065d002fc103c00bf021d002fc17e400bf029f002fc00ec00bf0049002fc1b9c00bf00df002fc1eac00bf0063002fc084c00bf09f1002fc0f7c00bf0c1702a04012602560049808d81d7a00770337001dc047c08c100358082800d601c200358041800d600f2003585ba800d615b200358003800d60f16003581c9800d6071e003581c5800d604820035811f800d600460035801d800d6006a004981c48012607b2004981c68012602a6004981c8801260092005f84d58017e0672005f802f8019603f2006585138019607be00658032801a60486006984d3801a60b1200698010801a60b46006980348022e042e008b800b8022e0abe008b80f98022e0e6e008b804b8022e0762008b800a8022e0c3a008b836e8022e0196008b83468022e0d4a008b85e28022e1172008b83798022e02f6008b83378022e126e03a08034c0e5400d303990034c042400d300e10034c2dd400d30ad90034c001c00d3078b0034c0e4c00d3038f0034c0e2c00d302410034c08fc00d300230034c01a4011702150045c02340117008b004ac0254013b0231004ec22bc013b01d7004ec0dfc013b0723004ec0e8c013b0aa1004ec17e4013b09ed03b14025615b20095801180256000e009585ba802560f16009581c980256071e009581c58025601c20095803480256042a0095811f802560482009581218025602a60095806480256013a0095804a80396153e00e581d88039614220a308064c09040193037f0064c114c0d350095800380256047e009581208025615b2009580118025616ea009583c5802560726009581c7802560716009580708025600d2009580458025604860095804e802560de60095854f802560d3e00958594802560192009580c4802560eea0a2e8034c171c00d30beb0034c17ac00d305ed0034c027400d307690034c1b6c070d0065802f8019603f20065801a8019616ea0065856c80196000e006583c5801960726006581c7801960092006584d5801960712006581c6801960722006580118019607b2006580a98019600760065808280196010600658120801961786006582ee8019600ca0069849a801a616ae0069840d801a6173e00698226801a606e200698457801a60cde00698469801a60742006980bd824da00cb00070032c008c00cb0bc30032c28e400cb01050032c038400cb00830032c090400cb023f0032c2b6400cb0a330032c019400d302170034c023c00d309490034c19bc00d305630034c0e8400d3095101d14019603b2006580a9801960482006585f980196180e0065864d801960d3600e4802fc2dd400bf0ad9002fc001c00bf078b002fc0e4c00bf038f002fc00d400bf03d9002fc012400bf0339002fc26ac00bf0389002fc0e3400bf0391002fc008c00bf0153002fc00ec00bf0079002fc0e2c00bf0241002fc08fc00bf0c2d002fc017c00cb02430032c269c00cb08570032c161400cb04990032c127400cb01f70032c07cc00cb07370032c22bc00cb006b0032c0f7c00cb00970032c0ec400cb00950032c197c00cb00c10032c172c00cb00650034c255400d30c070034c01a401d703d70075c03f401d706270075c1e940c590097819c8025e02a60097839b8025e115e009784248025e16ea0097856c8025e1422009785e78025e123a009780e48025e13760097831f8025e1462009784f58025e065a0730804ac0ce4012b0023004ac054c012b01f3004ac1cdc012b00f5004ac0384012b0b75004ac2b64012b0007004ac1e2c012b0393004ac0e3c012b038b004ac0904012b023f004ac0054012b061d004ac1b74012b00cb004ac1a34012b06a5004ac171c012b0095004bc025c01d7046d0075c32bc01d700eb007fc0e8401ff0ba301d14032e16ea00cb856c8032e0f1600cb81c98032e071e00cb81c58032e047e00cb86168032e0bd600cb82ee8032e160200cb850e8032e0ed200cb810e8032e019600ff822780f2a013b08af004ec0ce4013b0bc5004ec03f4013b0bc7004ec1774013b0af7004ec329c0d3d006b819c801ae02a6006b8120801ae02d2006b809a801ae144e006b8472801ae13de006b849c801ae062a006b8193801ae0eca006b81898142a00cb00230032c2dd400cb0ad90032c001c00cb078b0032c0e4c00cb038f0032c00d400cb03d90032c012400cb03390032c054c00cb00790032c0e2400cb038d0032c0e4400cb09ab0032c017c00cb09a70032c127400cb01f30032c1cdc00cb08af0032c161400cb08570032c038400cb007f0032c0e2c00cb023f0032c30b400cb065f0032c172c00cb09930032c171c00cb0c070032c177400cb0b010032c03f400cb06450032c087400cb062d0032c113c0c4d005f80a98017e0482005f856c8017e1472005f85e18017e0bba005f83668017e173e005f864d8017e17e6005f86038017e03b2005f834d80392009300350024c0e240093038d0024c0e44009300230024c2dd400930ad90024c001c0093078b0024c0e4c0093038f0024c0f64009301530024c00ec009300e10024c09040093023f0024c0eb4009303af0024c0764009300650024c034c009303b10024c00540093061d0024c0274009303db0024c0b2c00930049002fc07e400bf0021002fc02b400bf00af002fc01ac00bf0213002fc303400bf04ed002fc1aec00bf03df002fc04dc00bf0139002fc017c01ff089d007fc0f5c01ff00f1007fc052c01ff06f3007fc2a7c01ff0895007fc25240e45) (ReplayFast.packedGroup 3 0x230032c0ebc00cb01d90032c042400cb007f0032c2dd400cb078b0032c0e4c00cb038f0032c0e2c00cb02410032c30b400cb065d0032c0e1400cb03db0032c054400cb069b0032c23f400cb02130032c319400cb00650045c0f7c011700690045c189c0117062d0045c324c011703b10045c1c3401170b3d0045c0b84011703a10045c1d1c011704cd01d1401a615b20069803c801a60932006981c9801a6041a0069847c801a6008e0c0a8032c2ebc00cb06270032c18b400cb0317001d4017e006a005f803c8017e000e005f81d68017e134e005f856c8017e093a005f80048017e03e6005f824c8017e03ee005f811f8017e130a005f81ca8017e0732005f80118017e075e005f80ec8017e01c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b82fc8022e06d6008b81108022e0bda008b80a88022e0692008b847e8022e0da6008b81098022e00ce06da8032c2b6400cb00e10032c001c00cb03ad0032c17e400cb036b0032c088400cb023f0032c2c0400cb021d0032c108400cb057b0032c0e2400cb00790032c127400cb00090032c07cc00cb04990032c07dc00cb09850032c15f400cb) (ReplayFast.packedGroup 0 0x22e01c2))))
def a18 : List (Nat × Nat) := [(26,0xa083c41c008002080c0050011), (29,0x1b00b704c8250110087), (36,0x1b009f04e8264110087), (47,0x1974ba0141078838018008002080c002200e), (50,0x1ac4cba5d12aa05041e20d4068030010808003081500a004101800a402200e), (52,0x32f17e4aa8141072033c16c0b0057827c10805002080c002200e), (53,0x7141e20c105b82bc152088), (69,0x6b12e9169c2820f1072033c15e0ad04e826411808404001840a8050027808002200e), (100,0x1c507883b81ca0e00670320160090)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2d0046c1a34011b008d004bc1ecc012f03d5004bc1bcc012f061d004bc1b74012f0639004bc025c013b03db004ec1d5c013b0017004ec1f3c013b07c9004ec1e0c013b0c6103154025e0e46009783528025e075e009781d68025e0726009781068025e02a2009785de8025e18160097810982f72011b00070046c01e4011b00e10046c00d4011b03ad0046c017c011b00210046c2b64011b023f0046c196c011b03af0046c02b4011b00650046c022c011b03890046c1094011b02170046c2f9c011b09a70046c0b0c011b00830046c2dd4011b078b0046c0e4c011b038f0046c0dac011b06730046c033c011b008d004bc0f6c012f02cb036740236072a008d81cc80236000e008d856c8023601c2008d81d780236075a008d8056802360e06008d834680236077e008d8391802360d4a008d812080236083e008d835e80236015e008d80108023603f2008d80118023603b2008d80848023616ea008d83c5802360726008d81c7802360716008d80a880236177a008d863e802360426008d80468025e174e009783c08025e0762009782668025e0e7e0097800a8025e1796009780e28025e0aee009782548025e114200978074819da011b01510046c0ebc011b02410046c107c011b01d90046c2dd4011b0ad90046c1e2c011b03930046c0834011b08990046c2ebc011b0c0b0046c05e4011b03df0046c0b24011b0b3f0046c2bfc011b01950046c0714011b057b0046c067c011b08950046c06640789008b810b8022e072a008b81cc8022e075a008b84d38022e0586008b811f8022e185a008b856c8022e0dca008b83738022e1262008b85238022e125a008b83468022e06d6008b83398022e013e008b81d08022e0f92008b863081bb200cb00070032c2b6400cb00e10032c0ebc00cb03ad0032c017c00cb00ad0032c1c0c00cb00790032c08fc00cb065b0032c2f9c00cb001d0032c008400cb01f90032c00d400cb09a70032c15f400cb02c30032c020c00cb00810032c2dd400cb078b0032c0e4c00cb038f0032c0e2c00cb00230032c01940117008b0046c17ac011b05ed0046c1774011b0b010046c1da4011b03e30046c0e1c011b06db0046c0234012f02cb004bc0254012f02cf004bc0034012f009303ed4025614160095817b80256004e06868046c17b4011b05eb0046c0f8c011b03e50046c0e24011b038d0046c0764011b02c30046c01e4011b0b750046c2b64011b078b0046c0e4c011b038f0046c08fc011b020d0046c08cc011b0c2d0046c0f6c011b04bb0046c2fc4011b01510046c1754011b092b0046c1f24011b03df0046c0f5c011b02cf0046c1964011b02c90046c0adc011b02fb0046c0be407c1008b80328022e000e008b803c8022e075a008b856c8022e047e008b802f8022e0cb6008b85f38022e075e008b80568022e003a008b80108022e03f2008b81ca8022e0732008b81fd8022e006a008b84d38022e0afa008b80118022e03b2008b81618022e01c2008b80448022e0102008b85ba8022e0f16008b81c98022e071e008b81c58022e185a008b83468022e0e46008b82e38022e077a008b843c8022e001a008b836e8022e0abe008b80458023601c6008d8049802361306008d81ea802360de6008d831c802360886008d844c802361522008d83d880236169a008d857581b8a011702c30045c001c011705c70045c21e4011703890045c0e34011700230045c0ebc011701d90045c081c01170b750045c2b640117078b0045c0e4c0117038f0045c30b4011704b10045c11bc011707db0045c0ae4011707570045c0814011704bb0045c054401170bbd0045c0e0c011704690045c0f94011702130045c0f5c01170209036840196000e006581d780196075a0065802f80196015a0065803c8019615b20065811f801960cb60065801080196072a006581cc80196134e0065801a8019601c200658616801960dca006583738019612620065852380196125a006582e380196077a006584958019606d6006584c1801961652006582678019603ee0065811080196043a006581d8801960dda00658369801960b16006583d88019606820065819580196116e045e802fc001c00bf03ad002fc269c00bf00e1002fc01e400bf0241002fc08fc00bf0ad9002fc126400bf0065002fc023c00bf009f002fc017c011705dd0045c17e406d5005f80118017e00be008b85ba8022e15b2008b80038022e0f16008b81c98022e071e008b803c8022e075a008b80328022e10ae008b81ed8022e02a2008b811f8022e134e008b824c8022e0142008b804f8022e0482008b80478022e130a008b801a8022e0b2e008b82128022e042e008b81c48022e093a008b80048022e072a008b81cc8022e07f6008b81d78022e03b2008b807a8022e01c2008b80408022e0d1a008b83528022e0e46008b835e8022e177a008b820f8022e0426008b863e8022e0116008d81ef80236011a009583d98025607aa00958450802560886009582bd80256152200958658802560f320095839f80256038a06768046c008c011b01510046c001c011b03af0046c0764011b03ad0046c08fc011b0ad90046c0dac011b0a790046c1584011b04cd0046c32c40af5008b83b38022e15da008b80a08022e14f2008b846c8022e0c56008b854481d9200cb005f0032c00d400cb00790032c001c00cb03ad0032c269c00cb0ad90032c127400cb00090032c126400cb01f70032c08fc00cb09850032c182c00cb057d0032c0ebc00cb02c30032c081c00cb00e10032c020c00cb00810032c2dd400cb078b0032c0e4c00cb038f0032c0e2c00cb00230032c083400cb0c2d0032c326c00cb05c70032c2fcc00cb0c070032c17ac00cb05ed0032c177400cb0ca70032c019401170bbf0045c2fac01170a1d0045c1da4011703870045c022c011b03db0046c1d5c011b02cb0046c1614011b03e30046c0fa4011b03e70046c1964011b02cf0046c0bac011b02ed0046c1a04011b02f70046c0be4011b04e70046c1cb4011b03e10046c0adc09d1) (ReplayFast.packedGroup 3 0x5f803c8017e16ea005f856c8017e0f16005f81c98017e071e005f81c58017e047e005f86168017e134e005f802f8019600420065832d80196015a006580328022e0116008d82f5802360bda008d82ee802361602008d850e802360ed2008d81b5802361292008d810e80236070e008d804f802360db6008d82af802360f92008d80f980236191e0bbe8045c001c011700790045c0384011700350045c0eb40117005f0045c008401170ad90045c08fc0117065b0045c0ebc011700ad0045c01940117008b0046c0e24011b04250046c085c011b07030046c0e54011b03990046c0fec011b09a70046c081c011b01090046c020c011b0b750046c1e2c011b03930046c0e3c011b038b0046c008c011b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38d0032c0e2400cb06e50032c076400cb02410032c083400cb00b90032c15f400cb065d0032c167c00cb040f0032c150400cb01f70032c0a7c00cb01510032c0d2400cb08350032c23f400cb02130032c1b1400cb06e70032c2ebc00cb05d50032c1c4c00cb05330032c0b2400cb02b7038a4017e000e005f81d78017e075a005f801a8017e01c2) (ReplayFast.packedGroup 0 0x32c1d9c00cb0ad90032c08fc00cb065b0032c261400cb0c2d0032c0e4400cb))))
def a19 : List (Nat × Nat) := [(47,0x65d0a083c41c00c00400104060011), (50,0x32e155038a13a08f04401e20cf05782100c204f02080c0052011), (74,0x4b025006502280f007003001680a402200f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x650054c1b9c015306630054c0084015300d70054c1274015309830054c2644015300090054c1da4015303870054c1b7c015302ef0054c0aac015302af0054c0bc4015302cf0054c12dc0153099d0054c18dc015300f301f040196000e0065811f8019615b200658342801960596006581d68019617ce006581c880196071a006581d780196058600658032802a6015a00a98057802a6012a00a984c1802a6043a00a9805480316001a00c5804981f6a015300230054c001c015303af0054c0464015303910054c0e34015303890054c2c740153098f0054c2ddc01530c2d0054c1b940153023f0054c0834015305c50054c2fa401530af70054c0b3c0153092d0054c02a4018b012b0062c3254018b05570062c2c54018b0ac70062c1c4c018b05330062c0e8c018b0b0d0055c2b6401570981053d402a6071200a98161802a6040e00a985ba802a615b200a98376802a614d200a982d6802a60b7203e28032c30b400cb03890032c1b9400cb00070032c0ebc00cb03ad0032c081c00cb00230032c2dd400cb0ad90032c182c00cb049d0032c171400cb0be90032c2bdc00cb01f30032c29a400cb03170032c04ac00cb0c950032c2b1c00cb00650054c205c015303290054c087408b900a5800380296075a00a5802f80296072200a581c680296071200a5801b8029618ce00a58616802960dca00a581d780296006a00a581618029601c200a5804480296010e00a580408029600fe00a5803c80296004600a582a08029602a200a581a480296014a00a98523802a60b8a00a982a1802a6001a00a982b6802a603a600a9808b802a6045600a98228802a6040604b08052c0e44014b038d0052c1504014b00070052c0eb4014b0be70052c0e24014b098f0052c2ddc014b023f0052c30b4014b0ad90052c1a14014b00a50054c1b9c015306630054c0084015300d70054c12640153099104d240296185a00a581c880296071a00a581c4802960dca00a581a480296004600a580a880296000e00a581d78029603b200a581d68029615b200a5808c80296175e00a582ea802960a6600a5857c802960a6a00a5816480296176a00a5803280296015a00a580578029606d600a5811080296013a00a5857b8022a013b092b004ec133c013b01f7004ec1b4c0dd9008b81d78022e0482008b82e28022e17d2008b85f58022e125a008b820f8022e0e4e008b847582bfa00cb0c2d0032c0e2400cb06e50032c081c00cb023f0032c2dd400cb0ad90032c182c00cb04990032c127400cb05c50032c07dc00cb0a690032c29e400cb02210369400de185a0037802f800de0722003781c6800de071200378372800de000e003781d7800de075a0037801a800de040e00378070800de01120037803f800de00f200378120800de047e00378011800de16ea0037856c800de0cb60037801b801960bba0065805c801960d0a006580328022e0cba008b824e8022e0bf2008b81878022e0a82008b85348022e06d6008b80a88022e0692008b84438022e0442008b83698022e0dce008b84a28019a006f0007001bc00d4006f0ad9001bc01e4006f03ad001bc08fc006f065b001bc182c006f05c5001bc0a2c006f0985001bc017c006f0391001bc0e34006f0389001bc008c006f03af001bc0764006f0089001bc01fc006f0bfb001bc0194006f0c89001bc00dc0117057d0045c19740117059f0045c12740117040f0045c1504011702a10045c0a7c011701510045c23f4011702130045c018c011706e70045c319401170b110045c2a6c01170aed0045c14d4011705330045c0b24011702b704814018e0426006381c88018e041a006385d78018e0e26006382998018e05920063815b8240a006f0007001bc00d4006f0ad9001bc01e4006f03ad001bc08fc006f065b001bc182c006f05c5001bc008c006f007f001bc0224006f03af001bc017c006f0bfb001bc0194006f07b3001bc2284006f0c89001bc0fec006f03d5001bc14e4006f0767001bc2ffc006f0985001bc30b4006f0391001bc0e34006f0389001bc1b94006f0083001bc0204006f007b001bc02a4006f00a5001bc00dc00c705410031c0b2c00c702b10031c022c00c706e70031c023400c709450031c1be400c70063004ec084c012f0323004bc020c012f0af5004bc0eec012f0765004bc2b84012f000f004bc13e4012f013d004bc08240f51008d81c4802360dce008d82a0802360562008d8165802360586008d81038023615b2008d85ad802360946008d857080236081e008d814d819a2011702b10045c001c01170ad90045c0eb40117023f0045c196c0117060b0045c1714011709850045c30b4011703910045c0e34011703890045c1b94011700230045c0ebc011701d90045c0b0c011702070045c0834011702330045c2dd4011708990045c022c011b0c950046c1c24011b06ed0046c29a4011b01fb0046c157c011b0a0b0046c1f6c011b04af0046c255c011b04830046c003c011b022b0046c0bf4011b02050046c2a54011b06770046c2674011b05330046c105c011b00c501e94022e0562008b81c88022e041a008b83898022e02ea008b84928022e152a0532801bc001c006f03ad001bc0ebc006f00a9001bc0904006f041f001bc0fec006f0023001bc01e4006f007f001bc0224006f0035001bc017c006f0065001bc0f54006f057b001bc2b64006f023f001bc196c006f0985001bc0e44006f038d001bc0e24006f00f5001bc0544006f08fd001bc084c006f008b001bc1b9c006f0579001bc128c006f008d001bc2024006f0037004bc14cc012f03bb004bc050411b1008d80118023602a2008d81fd8023607aa008d82bd80236000e008d81d78023603b2008d81d6802360482008d811f802360a6a008d856e802361536008d83948023617f2008d81698023605ae008d8475829aa011702130045c0544011703ad0045c0ebc011700ab0045c02a4011703910045c09040117020d0045c2ebc011707130045c05e4011705330045c0b2401170bf90045c23ac15fd) (ReplayFast.packedGroup 4 0x19600460065800380196075e0065808c801960722006581c68019607120065849880196075a0065805a80196185a006583728019603b20065812080196047e006585ba8019615b2006580a8801960692006585d7801960baa006582998019615f20065829a801960592006585da8019600ca00a5805680296015e00a581b580296130600a5811080296013e00a5810e802960abe00a580f98029614d200a5864780296025600a5857f80296158a00a583af8029614920acc8032c001c00cb00230032c2ebc00cb0c2d0032c0e2400cb06e50032c0d2400cb01510032c02d400cb02410032c08fc00cb0b750032c2b6400cb04990032c127400cb01f70032c027c00cb01f30032c29a400cb08350032c1b1c00cb0a790032c04ac00cb021d0032c154c00cb0acd03af400de185a0037802f800de0722003781c6800de071200378372800de004600378003800de075e003780ec800de075a0037801a800de01020037803c800de15b20037801b8019618ce0065805280196056200658032802a6148e00a98355802a60d7e00a982e2802a60a8600a98331802a60f4e00a98373802a6145600a9844c802a60f6200a985a6802a615d606e28032c0ac400cb02cb0032c001c00cb00790032c0eb400cb0be70032c0e4400cb038d0032c0e2400cb02c30032c042400cb00e10032c020c00cb00810032c01fc00cb007b0032c08fc00cb02330032c30b400cb0ad90032c1a1400cb))
def a20 : List (Nat × Nat) := [(27,0x14107883801800800260104060011), (49,0x32e07142740f106782fc15e0ad04f810405401a), (50,0x65c2aa858027413608803c41800ad054027c1000610268104060011), (69,0xba05550e283f81e20c005802100dc05e026012008203e01e00dc060011), (70,0x2fc155025812808f02b013c08002f010407c030014804401c004), (75,0x15502820f105f02ec16e0af04e823810804a01e00e806002d012004401c004), (78,0x2e805802200dc05e027c13a080030817809e04901800a4040011), (85,0x35785f818008003f81c80dc06403081780a004101f00ec06e030)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f849282a52003b0219000ec0034003b0391000ec0e34003b0389000ec001c003b0a1f000ec1b9c003b0c2d000ec1b94003b0023000ec005c003b0155000ec00d4003b02c3000ec0204003b0241000ec017c003b01d9000ec0074003f069b000fc007c00cb001b0032c112400cb00290032c102c00cb02b30032c28ec00cb04b10032c05ec00cb022b027a4017e000e005f851c8017e0046005f81198017e136e005f860d8017e138a005f81b88017e06fe005f85048017e022e005f84588017e0512005f80f58017e180606fe800ec01e4003b0ad9000ec001c003b023f000ec2614003b0219000ec0e44003b038d000ec0e24003b0a1f000ec1b9c003b0a39000ec30b4003b06e5000ec0d1c003b0023000ec0554003b007f000ec0904003b0b75000ec0764003b069b000ec007400bf050f002fc113400bf09f9002fc27cc00bf030f002fc0c4400bf0bfb002fc221c00bf0b07002fc29dc00bf0099002fc327c00bf017d002fc05fc00bf0af1002fc0a1400bf0901045a4007602aa001d80ec800760d36001d81c880076041a001d856c800761476001d86008007613c6001d84ac8007602f6001d829a80076129a001d84a58007614fa02848006c008c001b00170006c0554001b00350006c0b0c001b02070006c0204001b00790006c2dd4001b0ad90006c001c001b078b0006c0e4c001b038f0006c0e54001b03990006c00dc001b001d0006c1774001b06a50006c1c8c001b05c70006c1d04001b08af0006c198c001b000d002fc182c00bf0a47002fc1bcc00bf01f9002fc05ac00bf0aaf002fc0e0400bf0205051e4007600f2001d800b80076006e001d856c80076006a001d800380076134e001d82be80076047e001d8120800760486001d84db80076072a001d81cc800760046001d80aa800760586001d81038007601c2001d8044800760106001d80408007600f6001d85ba800760f16001d81c980076071e001d86538007600be001d85f380076013e001d80fc800760042001d800e8019600ca0087804a8021e0416008781588021e010e0093856f8024e0142009380068024e0a06009382588024e040a0093804980296103200a580eb8029602da03808050c08fc014305c70050c0b3c014305eb01f14021e02aa008784988021e0dce008783918021e0b8e008780b58021e115e008782818021e040a03808032c2f9c00cb023f0032c090400cb02430032c26dc00cb01550032c0b0c00cb0b750032c2b6400cb078b0032c0e4c00cb038f0032c30b400cb00650043c0e24010f03db0043c0e34010f00870050c2a7c014306ef0050c0dc40143037f0050c045c0143048f0050c1dec0143091b0050c2d1c014302090050c21e40143092b0050c0f5c014304bb0050c1b4407c9009f85ba8027e15b2009f83c58027e0726009f81c78027e0716009f811f8027e185a009f83058027e093a009f82e38027e03e6009f80048027e1602009f850e8027e177e009f810e8113a010f03450043c2f9c010f01550043c0b0c010f02410043c30b4010f0ad90043c021c013f0879004fc182c013f092b004fc0074013f01f7004fc12ec013f0835004fc0f94013f08af004fc17ac013f06a505574021e180e008785f58021e115e0aae8032c2f9c00cb01550032c0b0c00cb02410032c30b400cb0ad90032c1b9400cb09310032c2ddc00cb068d0032c1a9400cb07230032c171c00cb08af0032c198c00cb08790032c24ac00cb077d0032c1b9c00cb04bb0032c250c00cb03e50032c26d400cb0a2103764017e15b2005f80038017e01c2005f800b8017e006e005f86538017e00f2005f801a8017e134e005f82be8017e047e005f81208017e0486005f81ca8017e0732005f80118017e02aa005f80598017e16ea005f83c58017e0726005f81c78017e185a005f82e08017e0e82005f832d8017e0cba005f82cf8017e018e005f85808017e0bf2005f83058017e130a005f824e8017e03ee005f84d28017e0af6005f83fb8017e06d6005f85f98017e180e005f80048017e0546005f81188017e1916005f80588017e07b6005f816d8017e068a005f84f28017e106a005f81d08017e03d60bcc801bc008c006f0155001bc001c006f0241001bc08cc006f0a39001bc2f0c006f0b9f001bc326c006f0bf3001bc301c006f0421001bc0764006f069b001bc1d9c006f0a3b001bc15ec006f0c01001bc05b4006f017b001bc0e8c006f0c05001bc2704006f0bf7001bc1edc006f034f001bc300c006f0a0901d84005e006a001780438005e01060017803c8005e000e001781208005e047e001780118005e15b2001781d68005e075e001780ec8005e00be001781c88005e071a001781c48005e006e0017810b8005e0e7a001782cb8005e016a001780328005e148e001785228005e0d560017835f8005e0aa6001784fe8005e083e0017800b8027e0dce009f80108027e0932009f842b8027e03ee009f804f80286014200a582a08029602a200a5863e8029611fa00a5810980296196200a580e8802960e7e00a5840980296038a00a580a382252002f0217000bc0e44002f038d000bc0e24002f0ad9000bc08fc002f073d000bc165c002f0a47000bc27f4002f0553000bc1afc002f0c2d000bc1b94002f0207000bc2dd4002f00a5000bc1504002f02b1000bc005c015307cf0054c157c015307830054c318c14d100a581c880296071a00a581c480296148e00a5835f802960d5600a58120802960aa600a5820f802960ece00a5810b8029613fa00a585bb802960e7a00a58616802960dca00a580ec8029602a200a585d7802960baa00a5863e8029611fa00a582998029615f200a5829a80296145600a580bc802960dd200a582048029617da00a5863181e0a00cb00070032c0eb400cb00b50032c2b6400cb00790032c08fc00cb073d0032c165c00cb03910032c0e3400cb03890032c0ebc00cb02070032c038400cb00890032c021c00cb00830032c1ff400cb06e70032c0194014b05410052c0b2c014b08570052c02b40d9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6580328021e152a008783598017a00cb09250032c003c00cb05350032c126c00cb0b450032c285c0e9d005f83348017e0776005f81028017e08ce005f818a80e02003f0079000fc2b64003f0007000fc08fc003f0985000fc0034003f0391000fc0e34003f001d000fc1504003f0219000fc28e4003f05c5000fc0e24003f0a1f000fc1b9c003f0c2d000fc1b94003f0023000fc005c003f0155000fc00d4003f02c3000fc020c003f0081000fc01fc003f0241000fc08cc003f01d9000fc1a6c003f001f002fc143c00bf044d002fc27e400bf09f3002fc2fec00bf008d002fc327c00bf0223002fc273400bf06ff002fc05b41615001f81588007e0722001f81068007e1802001f84f18007e0a6a) (ReplayFast.packedGroup 2 0x1f801a8007e001a001f81c88007e071a001f800e8007e0a82001f81588007e185a001f81c48007e0dca001f80118007e002e001f80aa8007e0586001f80418007e0102001f803c8007e000e001f811f8007e041a001f856c8007e130a001f800f80196138a006581b88019606fe0065828780196115e))))
def a21 : List (Nat × Nat) := [(6,0x65d0a083c41c00800260104060011), (11,0xa083c41c00c00400104060011), (14,0x5540a083c41c00ad04001840a204e0260104060011), (15,0x5540a083c41c0080030814409c04c02080c002200e), (27,0x65d0a083c41c00c10400138098041), (47,0xaa812807702f81600af04200e00600290120044014004), (80,0xcba1c50320150098048011002800c004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x221004e4009e0562002780b58009e03f2002783a28009e0702002781048009e040a002782598009e004e04ae8032c0d1c00cb01550032c090400cb001d0032c00b400cb08350032c2fac00cb01f70495400b6115e08d4800ec0d1c003b0241000ec143c003b09f9000ec0c6c003b030f000ec0c44003b009904fb4003e0722000f81c68003e02aa000f81618003e040e000f80418003e0102000f803c8003e0482000f811f8003e041a000f856c8003e0cb6000f83058003e130a000f800f8003e0b8a000f810c8003e0172000f81fd8003e0bba000f83d98003e07aa000f86448003e1742000f85fd8003e0886000f84578003e003a000f81588003e001e002d854a800b60d66005e8007c30b4001f03910007c0e34001f03890007c1b94001f02070007c2dd4001f0ad90007c2494001f000f0016c14d4005b055f0016c2d14005b0a170534400a60562002980b5800a612ba0029802f800a6124a0534800ec22bc003b028b000ec01e4003b0ad9000ec196c003b0c2d000ec0e44003b038d000ec0e24003b06e5000ec0554003b0541000ec2abc003b06e7000ec27ec003b001d0014c326400530a170014c2c440053016d046a400760a82001d803c8007615b2001d832d80076130a001d81c4800760102001d803f800760466001d85ba800760dda001d8534800761662001d82af80076005a001d80fb80076081e001d863780076053e001d84a68007609a208a4800dc003400370391000dc0e3400370389000dc005c00370089000dc01fc0037007b000dc001c00370241000dc08fc00370023000dc083400370c2d000dc2b6400370a1f000dc28e4003706e7000dc00740037001b0014c177400530c890014c2e8400530c1b0014c2fec005308af0014c107c00530c010014c278c005308ed0014c3214005305350014c088c00530aa30618400761472001d82e280076143e001d81c880076071a001d81c48007602aa001d85ba8007615b2001d83c5800760482001d85d280076125a001d85f48007615ee001d85f5800761802001d83b380076083e001d85a3800761282001d829a800761476001d85308007602da001d80bd800760746001d84e0800760f1e001d807c80076153a001d80e780e820037000d000dc0e440037038d000dc0e2400370007000dc287c003706e7000dc005c00370035000dc01e40037023f000dc2b640037001d000dc007c0037001b0014c1124005305db0014c0a540929001f81c48007e040e001f86168007e16ea001f856c8007e093a001f80048007e14d2001f86458007e0efe001f819d82f42003b000d000ec0e44003b038d000ec0e24003b0007000ec287c003b06e7000ec005c003b0035000ec0b0c003b0083000ec0204003b023f000ec008c003b0219000ec0074003f0541000fc0b2c003f02b1000fc007c005301f90014c006c005304490014c00a400cb06690032c141400cb05fb0032c12c400cb02050032c082400cb022f0032c08ac00cb07a90032c05ec06f5) (ReplayFast.packedGroup 4 0x1982b1800660dfe001981d18006603ae001980b68006616b20019847d80066144a0019822c800660412001984378006602aa001981c080066005a0019833c80066028a0019835a800660616001984e781372001f00bd0007c1084001f057b0007c320c12910009850f800260e7a0009810b8002602aa00098103800260482000986168002616ea0009856c8002600060009805e800260032000982ee800260936000985e18002603e6000980048003e0bb6000f81c88003e03ea000f81c68003e0712000f85348003e0dca000f83738003e0efe000f819d8003e062e000f85e88003e089e000f82708003e06ba000f80fd8003e112e000f84a38003e130e000f81878003e0416000f850b8003e13f6000f84948003e0a6a000f82cd8246a000704990001c12740007000302da400360046000d800b8003602aa000d801a800360586000d8070800360106000d80408003600f2000d8003800360482000d811f80036185a000d856c80036001a000f81c88003e071a000f81c48003e0dca000f800d8003e0486000f84db8003e001e0021863380086003e002180fc800860042006583be801960dce006580b58019600ca007b8523801ee0d56007b82a9801ee115e007b8016801ee004e07768032c0e2400cb00210032c1b9c00cb016b0032c07e400cb0c670032c0d1c00cb01550032c08fc00cb06850032c019400f70541003dc009c00f708af003dc075c00f706ab003dc2fac00f70a79003dc1efc00f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9811f80026001a00098047800260e7a0009801180026002e000980aa80026006a000981038002601c2000980418002600fe0009803c8002616ea0009856c800260f16000981c980026071e00098119800260012001980fc80066089200198373800660712001981c6800660722001985e1800660842001982ee800660af600198007800660446) (ReplayFast.packedGroup 0 0xcc28740033044f05df40026000e0009850f800260482))))
def a22 : List (Nat × Nat) := [(1,0x554088014009a030014808002200e), (4,0x5540a083c41c00800270104060011), (6,0xa083c41c00800260104060011), (7,0xd62160062830410006102f0134040011), (12,0x3589748aaa0d80608220038018), (14,0x1c507883801820b0056828013a085), (15,0x17e038a11007003040a004101800a402200e), (19,0x25812807703041600af04f80f007003001680a402200f), (20,0x65c2aa04b02500ee07203041600af04f821007003001680a4022004), (22,0x7883901820be05782b411c084)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1641 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1641 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1641 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1641 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1641 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1641 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1641 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1641 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1641 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1641 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1641 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1641 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1641 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1641 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1641 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1641 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1641 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1641 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1641 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1641 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1641 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1641 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1641 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1641 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1641 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1641 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1641 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1641 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1641 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1641 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1641 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1641 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1641 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1641 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1641 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1641 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1641 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1641 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1641 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1641 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1641 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1641 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1641 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1641 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1641 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1641 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1641 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1641 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1641 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1641 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1641 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1641 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1641 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1641 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1641 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1641 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1641 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1641 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1641 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1641 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1641 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1641 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1641 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1641 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1641 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1641 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1641 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1641 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1641 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1641 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1641 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1641 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1641 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1641 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1641 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1641 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1641 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1641 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1641 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1641 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1641 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1641 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1641 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1641 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1641 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1641 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1641 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1641 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1641 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1641 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1641 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1641 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1641 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1641 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1641 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1641 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1641 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1641 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1641 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1641 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1641 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1641 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1641 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1641 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1641 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1641 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1641 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1641 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1641 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1641 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1641 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1641 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1641 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1641 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1641 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1641 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1641 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1641 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1641 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1641 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1641 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1641 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1641 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1641 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1641 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1641 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1641 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1641 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1641 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1641 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1641 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1641 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1641 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1641 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1641 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1641 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1641 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1641 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1641 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1641 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1641 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1641 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1641 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1641 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1641 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1641 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1641 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1641 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1641 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1641 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1641 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1641 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1641 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1641 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1641 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1641 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1641 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1641 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1641 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1641 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1641 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1641 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1641 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1641 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1641 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1641 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1641 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1641 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1641 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1641 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 3, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1641 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10883) : outRef i%2≠0 → outRef i/2<1641 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he85_128 : i<8192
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
      · by_cases he106_117 : i<7488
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
          · by_cases he111_114 : i<7296
            · by_cases he111_112 : i<7168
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
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
              · by_cases he115_116 : i<7424
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
        · by_cases he117_122 : i<7808
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
          · by_cases he122_125 : i<8000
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
    · by_cases he128_149 : i<9536
      · by_cases he128_138 : i<8832
        · by_cases he128_133 : i<8512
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
              · by_cases he131_132 : i<8448
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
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
        · by_cases he138_143 : i<9152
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
          · by_cases he143_146 : i<9344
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
      · by_cases he149_160 : i<10240
        · by_cases he149_154 : i<9856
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
          · by_cases he154_157 : i<10048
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
        · by_cases he160_165 : i<10560
          · by_cases he160_162 : i<10368
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · by_cases he163_164 : i<10496
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
          · by_cases he165_168 : i<10752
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10883 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10883 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10883 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10883 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10883 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10883 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10883 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10883 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10883 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10883 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10883 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10883 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10883 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10883 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10883 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10883 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10883 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10883 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10883 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10883 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10883 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10883 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10883 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10883 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10883 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 41, newAt (1600+i.val)<10883 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1641) : newAt i<10883 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
