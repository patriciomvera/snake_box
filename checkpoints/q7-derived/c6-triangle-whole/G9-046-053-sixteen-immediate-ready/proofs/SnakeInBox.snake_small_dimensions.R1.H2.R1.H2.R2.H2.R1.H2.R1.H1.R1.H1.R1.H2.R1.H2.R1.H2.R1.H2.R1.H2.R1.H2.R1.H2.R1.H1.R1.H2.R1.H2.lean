import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x166c2dc182458917f8f3c3ca414b141014a1400148172c5cc1720108171c107171859c03004fc02fc4f913c84f113c0f4914d853701b853101b452f3c8450513f44f80de037904081010dc03100c44062018430501580fa08e005103d4145050013b03a00e703980b602c00af0108041 else 0x2170f4d0e983a120c88020d6c7fc20b42f221387fa20acf963dc4f423cbc84f0454114203c11120300c21ee407601d4f8a3db8f633d50f3f3cb070b10044021024652100c40a194c40c19546f03d2c39e184839918407300e7060f1aa86a70d505a00d386ec0d4059e1bac6a61a8c2d7) else (if page < 3 then 0x2a34d332a285142c2cc662c18c223050b3f2bccacc2990fba3ed8f9a23ac7393ee4fb53e64f5a23586fc3d38fb43eb8fa93e60f733d10f3121b067f19f067b19e868e21e469021f4861218c6171880836187883425105a416ac80716a492d3eb4f973dc8f433cc087010784222168424 else 0x3c1cdfe3804ecd3c0cce43270c973aa0eda3a98c533a30e8b3b18e8a300cc023a88b193a50e602a48e4432d0cbb36a8cbd36b0cc036b8df9387cc943644c8e363ce1b3248d8e31d8dd43140d603124df43134d3d2eb8d1e2d28d1c3468d1835ccd6e35b4d55345cd152b5cd133434d3b)) else (if page < 6 then (if page < 5 then 0xa542940a4428e0a302840a0c28009f8271371869c342c4ef27949da27289b02580952252894024d091023dc8ee2244868205c76a1cf07011a6067018905d416c05420e2035f0c802f609a4154031ce553968ef2396cef33c78eeb3c4cf203894e273b78e283b7cf0e3b58f083844ed5 else 0x22cc8b113281470dd40bc0c2410303e4071019406301100400130fd83f5cfd33f489ba24048ba22e48b5210484020f083920607e31f887271c8c71e1b706d61b5063e18e063518c862f18b862a18a45ee17a45e8179857115ac56915583de0f643d60f483cf0f383cb0f283c20ee83b6) else (if page < 7 then 0x286ccec33ec70235487b4003c8c02964cfc1b2818727a447e37e00013a74e9c3c34d4639f8f023510eff3c00edc30c0c2e3b1cec833fcc8c2d14c45310cad23058b0329eca782984a4429b05d2251c5d12050943150093114fc92c14485111440812237431e23287d523148b822d08b2 else 0xa988b03f1003103609a63c60dc71fcc848399c43810e4711113033d0a047912844a2a376cb1f186824b33b45a63264c3208f0c5a38ac72c214cce8160033805c4fd40980a09191ca2809386d73f641e83874cc42828cd13b0ceb23ba4a222890a2e2868ddd268423905e46dd009c88d))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3694def30e8c3c2bb8aeb35b032213104bb12e84b812dc4be00705b6048008e0230996265c913250891124603b10ecc4c8131c3920d148ac2370fd520a0fd020a4fd11b406e91cb8fcf1cb4fce18986b7189c6b615f4fcb17d4fca3f18fc73c5090724208a8212484a1fd06ea1ae02a5 else 0x61808001e418b0bdc483120811a01f048027ac38c3878dfb3044aef2ae8d6a3ba0e3e3900c5d3600bc81e28c6339784f300100d52cb469d297cb862e04b802ae0b362a68ce53810d2c390ce3f2d8cc0f2abccd43364e0338b4eb72c9ce4138b852a35a078f1e2cd4f3928c34361cdc8) else (if page < 11 then 0x27549c611b013c073c54605746f9117445205d450c1ddcdeb05dc29a147c197078446615e41f705649f40c349f90d489f528649fc27c861c16c82df32accac144cc5828747801e080961c1c70a118c6b211a04611d047430824519079412807a402c089822408a07b60d8c3bf0e24194 else 0x260c43521803f510f01da05b88fc07e087405941bf071816907101e707241d9216058f06841c8067415f16401fd38f417a07bc44f215060221546d53c7c2f505d016205c89d905eccf505e09a3083c21026a044706a4211106c42028ac9a0113861907b01e0119c1cc07388c105f417e)) else (if page < 14 then (if page < 13 then 0xb2c2ca0600cf22f5cda72fd0c5f35fcbd92fd4c4f05c0b7832b41ae06dccb62fdccbe2dc0abb2ea47811f9c65d197065a07fc59107f81840a34205163866c07781851538545075873e0af81ed1e14be02fec88c154027a15c81bb17681bc159820a06e41dd1568cc7223888b33c4dd7 else 0x11682c31a5c16705a0182059889026d419a2dd43ac2e20651248c62117601d1157488836e0bf311b82e91a2419b1a502822ff4c8806342500808c623320cc9331478326c81fc18d868811641d0094c1f1158c25421b824705848890fb4978275caa32e4c1923698db62fe878e2760cca) else (if page < 15 then 0x800436168843709a84442f781c32e68450180044b114c52d150c6040b1860611544690b082c10b1443f21982c00ea059410f847b10e85952f0844211004432b188a911e086b20bc2b519dc47c0f0c8a615489b326dce210e385bd07001d7074887709586cb2308b5f046cdad155018c else 0x3f744751c9026820f4b0e115895e2dc4d5e0f54cae0eb4458121846f115c95b185060e0ef84880fac3aa0fc854711145df15105e311507601a1c446114442e1178613257c54f11b463c11ac76108d4d303924ef510c8433338caa437b0d692a80b2332e04701224bfc))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3f1854617ec46c1500bd80990b600998c97111461d06cc4700980d7411b41c6000425d11bcbbe3718b5c14a83f00e901b4075853d06fc29f14fccb306dc3b110b43bc09842e406884611e041630fc41a32d0caa221586e40950d9b2f70e2711b8cb82114cd511805e40b0047211cc177 else 0x750fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f181913f187480e9cfc63f18fc63f18fc63f18fc63f186183f18fc63f18fc61600fc63f18cdc3f18fc60674fc63f18fc63f18fc60654fc63f18fc63f1825f3f18fc63f18fc63f18fc63f18fc6) else (if page < 3 then 0xb3cfc63f18fc6065cfc608bcfc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f181c53f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc60944fc6 else 0x3f18fc60724fc63f18fc63f18fc63f1874e3f18fc63f18fc60730fc63f18fc63f18fc617c0fc61d3cfc63f18c713f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18374)) else (if page < 6 then (if page < 5 then 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f182593f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6 else 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6) else (if page < 7 then 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6 else 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6 else 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6) else (if page < 11 then 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6 else 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6)) else (if page < 14 then (if page < 13 then 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6 else 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6) else (if page < 15 then 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6 else 0x3f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc63f18fc6))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0xe204101880a7880c405a011e204101880b7880c405e029e203101780b65e11f978447680b404a00dda03d0168097d016809401bb405a02b012da02b0128037f01d80bc057ac07602f015eb01d80b4057d80b405600bd602f01680aef01680ac017d80bc05a02be206901880a7480a404a009d2039014809790148094013c80c4052025d202901380979014809c04b880a404e025938497f01b80bc04f9c06e02f013ee02f013801f380dc052027dc052027003ee02f014809e4a109a503280b404b4a06501480969405a029012fe03b00f806ed80ec03e01bb601f00d802fb00f806c017d807c03a01bfc06e01f00bd701b807c02f5c03e017003ee01f00b801f700f806402f3c05e00f003cf017803c0173c05e011007cf008803c00f3c02200f005cd016807401b3405a011006cd00e804401b3402200d005da011006802fa011006802e480a4022009920190088026900c804401348044012007c8044012007,0xb080ada0aac0a7e0a500a220a0c09f609c8099a096d093f091208e508b70889085c082e080107d407a60778074a071d06f006c2069506680652062505f705ca059c056f0542052c04fd04ce049f04720444041603e903bc038f03610333030602d902ab027d024f022101f301c501970169013b010e00e200b400860059002c0000) else (0x30817c0b604fae8497e81840ba01dc205d0268077e81840ba04df206102c8127081640ae019e20610288127881840a204de20510278047881840a204fe205102781278814409e04da785069e12fa7847e9e111e206f028813f5813c09600bb604f025802f5816c09e04b9e04d025802f5813c09a04b920470228026c812408e045ce04f023801eb813c08e007a084ee8212fa084b682129a0847e821118203f01e80e7f01b80bc03ff80ec05e01ffc07603700ffe03b01b80be080fc05e01f8203f01b807e080fc06e02f8203f01d807e080fc07602f8203f01d80de7a125fa04101e8077e810407a02d8203d0168077e80f407602dfa04101e80ee080f407601d8203d01d80b7d80fc076033fc07a03b019f902080e4033e4082039014c101c80a4033e408203901bc101c80dc03304072037014c101f80e406fdc07e037019fe03901b80cf880c4052011,0xa5a0a2c0a1609e809ba098c095e0930090208d408a60878084a081c080607f007da07c407960768073a070c06de06b006820654062605f805e205cc05b605a0058a05740546051904ec04bf049204640436040803da03ac037e0368033a030c02de02b002820254022601f801cb019d016f0141011300e500b70089005b002e0000)) else (if page < 3 then (0x5b82bc14e087e705782a414f5e0a9053821eb41520a5012ed82ec13608bbb04f82741373e09d04d822f5c16e09f04bdb827c132097cd056824411b9a091046822f24152091044e48244112087be85c6fa161be8507e81d40da05dfa07b03580eef2171bc8586f2141bc84a7c81d40d2059f207702b80deea125b88586e214fb88536e2141b884bee211fb88446e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3881bc0d2031e206f0348147881bc0da031e206f0368147881bc0ce04fe206f035813f881b409a02dfa07103680b7e81c40da04de206d03580b7881b40d604dfa07103681af881a4092029f207103480a7c81c40d2049e206903380a7c81c40d2067b0853ec2141b084bec211fb084470817c0b2051c205f027807f0817c0ae01fc205f02b813f0817c0b601f,0xabb0a8c0a5d0a2e09ff09d009a109720943091408e508b6088708580842082c081607e807ba07a4078e077807620734070606f006da06c406ae06980682066c065605f2058e052a04c604620434040603d803aa037c034e032002f202c402960268023a020c01de01b001820154013e0128011200fc00e600b8008a005c002e0000) else (0x3e41ee0f5074ff83dc1ae0b7ff07c83dc16ffe0f907b835ffc1f20f7073c041c20dd050fe83841ba09de106e833413bfa0e106e8337f41c20dd06df083741b60cde106c8324133f20e106c8327e41b20d7064fc83841b20d7e106c835c193c20d106682474419e0cd048f083741a20cddb066832c117d60db066832fa41920c7062eb832418e0878083fc1820bfff05f82bc13ffe0bf05b827ffc17e0b7057ff82fc17609fff05f82ec15ffe0c105f827ffc1820bf057ff830417e0b7ff06082fc177fa0c105e8277f41820bd056e082f415a09dfd05e82ec15bfa0c105e82ef0417a0bb04ee082f41760adfb05d82cc137f60bd05d82cfe41820b904cfc83041720a9c105c82a4133f20c105c82df041720b704cdc82dc1660a7af055829c11fda0b10568296c415a0a5046de82c415a0a5ed05682ac14b620ad0558297ac1760af055f582bc15a0abbb05782b4157820b905882a7a41720a9052f482c41520a5b10548294113720b10548296c41520a7052f382dc15e0a7,0xbc20b930b640b350b060ad70aa70a780a490a1a09eb09bc098d095e092f090008d108a208730844081507e607b707880758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x3f012007c0087c02400f0010e004801800212005500867024009c010ba04800e80216c09001b0042b812002e0085602400580109e0480078021b30596cc065a5052694049fe07ffd03efc81e7dc0efde06fed036f581afa40d3ce067e1030ef817f740bba2051cf027e5812efc07f7603bb701bd880c6bc05f5a02dab015d480a69c04f3601b9900ccb805e440231e00f8d006c48026020ff0708306020ff07c8306020ff07c8386020ff07e8306020ff07e8386020ff07e83e7fc1f60f706fff83ec1ee0ef8083fc1fa0fbff07d836c177fe0fb07582effc1f60eb06dff83f41f60bbff07e83ec1b7fe0fd07d83ae020f907a8366020f907a83a7e41ee0f505cfc83dc1ea0d9,0x832080307d407a507830754072506f606c7069806690653063d0627061105fc05e705d205bd05a80593057e05690554053f052a0515050004eb04d604c104ac04970482046d04580443042e0419040403ef03da03c503b0039b03860356032602f602c6029602660237020801d801a9017a014b011c00ed00be008e005e002f0000) else (0xb6055ae055940477403a00dba01d00dd900c8027900c805eb00d802eb007802e3809c00f1c02e0079c02e007b802400fe009003d801f8b1c0f811bbf621ac7581a77f01f007c03c7e03800f8060fc03e0157e00f0055e00300157f019c07c0277c03380f004ee0067018009d9c05502767033009c04cc802a81233819004e0247c02e80f003ae005d01800759c0ba02700eb8016c06001b5b015406d9c0b602700dbe015c0780177002b80c002eae02a80bb3815c04e0176602b809802ec8057012005d740ae01d00bad815c0360177e02b00f802ce00560180059580550166702b009c02ce005401800519c0a802700a3201500480145702a005c028fc04f01f003dc009e030007a780aa01ece04f013803d9809e026007b2013c04800f5d027807401eb604f00d803d5c09e017007ab013c02c00f54027805001e,0x9dc09c809b409a10980095f093e091e08fe08de08bd089c087c085d083f082e081607fe07e607ce079f0770074e072c070a06db06ac067d065b062c060a05db05ac057d054e051f04fd04ce049f0470044e041f03f003c1039203630334030502e302b402850256022701f801c9019a01780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x1c20b40508244109fe0ef07202bc145fe0ef072033c1457804001e40ec0680308124071a505682a74a0c1020f203501980c8022005001abf81579819c0c8063821ba81cc0e405169406b1e02f008003e01a00b003a8811408604258010006102d81600a0020d982ec16fa505afd83ac197de0eb065fd83bc1d7ee0e7053f7839c18fee0ef073f4839c14fee0e9073f5839fec1be0dbf706b825f641ae097f706c835f6c1af4a0a3dd05082768413a08dd90508266e4142099a104c822684132097cb047822f1c11e087a7047821e3c112087a5042c5821f781ac057ec0de06bda06b015ed035812f781b40d7bc0ce027ee06f033e9033809f781a40cfd40ca025da065012e90328096f816c0977c0ba05bbe05700bf702f815ef815c08f7c0b2057ea055ba055b2055,0x945090908cd0891082d080a07e70792077a073e070f06f906a20673061c05f905e305c1059f057d055b0539051704f504d304be049c047a045804360421040c03ea03c803a6038403620340031e02fc02da02b802a3028e026d024c022b020a01e901c801a70186016501440123010200e100c0009f007e005d003c002800140000) else (0x2bf0240021b10d36054afc555aa8086042001aaa022810800ad906940e9b20d283d2e816c0b4059d7f0640122bf833809dc80cc062da60a0030010003e01d80c0052020f006002000f2071037014007c0300148082020ff07082a00f804101cda60a0030010003e01b80c005a020b5057f06002b007a018b5014006002a013c09004000f806e030008600102d014209f0488212000f507203841bc0d005a02801090107f83d41c80e105a6802a414a0a004882381197007802000e206e034014005b55005e01f007c001fe0ee072037817c0b70515c01e008003881b80d8050014c001c20de06c034013ba504e0262aa013c02200fbe05e02ec1640aa04d7e83e81e80ec06e02f2bf82e8075c0090038814409fa507203041620af05162205400a2d30070031698aa81100388140052020008803b771ac6aa013c05e00fcf051024411e084afe0ae0174001c20d006082f816809f042554027807c01f6c05a02b00dba01c0e5c06b02780c005e02d013003b660ff07c03b81cc0de06d82f8177fe0df04fd7828813e08f0424001c20de0668324141b40d6ff06f833ffc1c20dfb404e0260109820b4050827c109c20c105a0284109820b40508244109f80f807a8390169f00f507202d00e955005e011007e942200b602800d8060020008803b4a0b6035019806d550014006e006703300e2051,0xf9a0f750f500f380f060ed40eb10e8e0e5f0e3a0e150df30d800cf60c9f0c2c0be00b530b3e0b020a910a4709f1098d095b08f708930849082607f407ab0762073d070106b70692066d05fa05e205b00574054f04eb04b9048a0472040e039d037b033f02f502e002be029c026d023101f501b9017d0141010f009e0061003c0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x7f82fc1680b3057fc03dc1cc0d605b7c03641ac0c804c7c03801b20d604c75036819c0cb0456d03381980cb0456582e81580abe406a03301900a803401100700317503901a80cc0640114fc0e406a03301900453303901a80cc06401149c0e406a03301900452503901a80cc06401152c0e406a03301900453f011002800d4107501e80dc06c03581280554104e017007802000e80680197104c016007002000c80580114104c016007002000c8058011da8e82072e86072e8470307503900d4064e8071707501aba11c0c1cc0e403301938b1bb41c8064ba45a7051027804401eba00a204f008803d748b520a20115d02d3828804569813801cb4c09800c6b106d01680a9bb8d8a0da02d6ec362e5f06601334e197f4e19cc19804cd34673c420ba05b00e806d978c420b601b62305d00eb2f188f2f188417403ace4621bf20b405700d005d7ec168034c440b405700d005d888bf20b401a5fa2e882a00517e8ba77e8ba20ac0165f82e8da82b5da62bfe901e1c08dda0e00306ef07001835883580ac054d6069b067013b4e833809d97c190048c460b601b62005a00d2b51554120010,0xd1f0ce30ca70c6b0c2f0bf30bb70b880b190acf0a850a3b09f109a7095d092d08c908650801079d07780760071406e206960664061805d905a705750550052b04f904c704af048a04720440042803e903b70392037a0348033002f102cc028d025b0229021101df01c701af01970181014f012a00f800c600a1007c005700320000) else (0x8f00f804001f00d005801d1002800c0040011007002220030010004401c00c0044780bc03e010007c02c00e8f017807c02000f806802d6004001840bc05c0280082c008003081780b00500104400a0030010004401c00c88014006002000880300116004001840b80580280083b817c0b0057829810c084ae03700f805d02d0130039fe0fd077038417c0bbff07d03e41bc0c105bfb03781b00d7063025b2815409a0470230117d00d8068032418c088fa07703b01d60ca0554001fe0fa07b03b81bdfe0fa07b03b81bc0be8003fc1f40ee06f02fbe817c0bc05d82a8135f80c005e82e81680acf006883381980c804840017c0b80580280081f40de06e036c19409aec06e034019a0ca0624900c803401600a004b0802400a00300090035280d405a026012c015d80bc05802b415408c9901c807403601a00cf1814c096047022010fdc0be05802bc15408eee05f02bc1540a60477702c015e0aa053023ba01b00d00648310111d80dc068033419408cd0058024411c08c0447202d01580a8052828a000f907a03a01b00b8ee05f02c015e0aa0534001fe0fa07b03b817d0007f83d81dc0de05f6f02f813e09a04b023bd817c0b805b829812dd00b805802a414c088e106f03701b00d00504001c20de06e0360141f20f607a03a01b00b88003f41f40ec06e02f2000e106f03701b00d0dc05e028013a09a0464001fe0fa07b037817d0007e83e81e80dc05e7302d81500a7043009be817c0bc05d82c81550005f02f01700b002040017c0bc0580280081f00f007483981c80a88083f01f00f00700303001720b605a02a0131f80f007683a81c80acff06082fc1680b3,0x12ec1295123e11e71190113910e2108b10340fdd0f860f300ed90e900e470dfe0db50d6c0d230cd90c900c460bfd0bb40b6b0b210ad80a8f0a4509fb09b10968091e08d5088c084307fa07b10768071f06d6068c064305f905af0566051d04d4048b044103f803ae0364031b02d10287023e01f501ab0161011800ce0085003c0000)) else (if page < 11 then (0x1d041f807ce820f803c6942800c005b02a010007d01f00c00416982000e106f030010005101b80c005a025010007c02200df006002000e206e03400f806002f016808001da503901a80cc06401600a2d3047822005001f00dc06002000f804401ddac2f00e106c8324100076034010406f6982800c004001f407c03701800834a14007e030016c08001f00c005a020b4c554088014006002d010004401d0007f83f41f00f607703b01c80d705d02dc1680b0053029414409d0200096000ff07d03e41c20d905f02d014408403f0102020ff07c03c01dc0e006f031c1800be05b55408f82400dc05001f00c005e020008803ba019a0c906082d01600a90510244108010f804001e40dc06803381840ae04f01c009b3810006e03081780b6050027808003600ea703380e406e02f015009e04d024808801d4008083fc1800a803000f80760300107703a01820b705802bc15208f04200a2aa04b80dc03e01d80c005e0290075a62aa04400a0030010006c02200ee406802d01600a5050024411c084aa814e03701780ae04f00f806c02fa506f02f81440a004f82381097804001e40ec06803080dc033dc0de06783241440910470213401680af05682881400910427f838416e0b4051027c11c084ff05b82d014409f0488238109d08e060b405282100d4066016cb80e206701f00dc06002f0155c01e008003881b809a02d008c001fe0ee07202dc14409f8003fc1dc0e405d828813fea0b605a02cc14a075012ff83f417c0bb0550274135c80b405882bc14a09104240017c0bc05482941400408003fc16e0b005482800812803400e00600290130022f008003c81d80d005801c5e010007903b01d00d0038a0030010003e01c00c00417403e01e00ea07203200d2800c004000f807803001050018008001e00e0060020be02000fa07a03601700797c04001f40f407403600f25c06e01f00c005e02a0074b80dc03e01800bc0540269701b806002f015009801d2c03600f006002d01500325c06e01f00c005e0260074980cc036014009c044006a701b80bc050027811801d4e037014009e04a023003a9c06e02f014009e04a0075300d805c02801340940449d01e807c03c01d80a80353e03f00fc074036017007a7807c01e80e806802c00e4780bc03e010007c03400e,0x1a291a0419df196118a0180917b2172516a5163215b41541144e13b6132b129e1214118a110010750ff70f7a0f070e940e240db10d4d0ce90c860c230bc00b5d0af70a930a2f09d80981092b08d5087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x78030015c08f038e942800c0057020007c03001700a4041d08e060e403881bc0c804fb002000fa06102d814004001fb4c14006002000fa03e01800a4041ac42e208003701840a8050027808001dc0cb4c554078039010007d03881b80a0030014808002200ee821a508003fc1c80e104f81f00f0060d284b81c80ce037013807c03001780a401da508003fc1c20ce04881f00e2060028d540a704b81e0071037014009e03e01800bc058028010004401d69818009004001b807c03001780a404a0200076002000dc03e01b80c005e029010003b4a1400970440180080037014006002f014808002200eb803c01c809004001c40dc05002780e806c03001780b005202000769422206e03681980c8050027812007403001780b004c00ef0072033812008003881b80a004e01d00d8060029010003b58858029c08003701840a8050027808001dac40c205f02a013f8185c01ea0f007202000ea0710370140060029afe1a50a0030010006e02f00f806002f014808003e00eddc5540d2833818009e04001b807c03001780a404000eaa806e02f014009e03e015809c04001f0075540a081b807c03001780a404a020008803b8185c01e00e404001f40e206e02800c0053d08e0655409703900dc06401f00c005e0290076941fe0fd07c83b81c80de05f5a6078030010007103601a00a003e018008002200ef007003381800ac04f02000e206e02f00c005e0280076942800c004001e40d203e01800b4041a508003841bc091038814409fc0c2e00f004001e40e206e02800c005bbbc34a0ff07a83901bc091038814409fc00ce05b01c40a2036d906941fa0f9e006701c40a2011f004001c40dc05001e80c005a020008803aaa05c40dc05001800bc05a025010004401de00b604001c40dc05001b00c005e02d010004401da507f83bc1c20de05f02ec16e0a903eda60a0044018008002800f8060020008803bfc1f60f7072031c1455502e206e02800f806002f010004401d0107e83d41c80b403a69425c0b603701a407c03001780b401dc0c2820f004001c40dc03e01800bc05a00ee820f503e01e00eb6982800f506002b810007501f00c005c02d0105a6097830010005e01f00c004001f0077032aa069425c08403881b807c03001780b401dac40be054027807f771b140be04f00fc001f20e106f03401680a00426940e7e00c004001f40e206e02800f806002d0107423818694108071037813c05b4107802000e4071037014007c03001780b005000ec4612e07f82fc0dc06401800bc05a0220075a60a0030010007901f00ec060020f0067030017408404001c40dc04e01f00c005e02d010003bc018008003881b80a003e01800bc05a0200075a602ae942200ac0388124060020008803ad304400e2049018008002200e,0x1fab1f6f1ef11e981e341dc11d411c801c001b751af71a29198f19121860178716c8160a157d153e14a413f0133c12af1222119510fb10970ff00f3f0ec10e5d0ddd0d5d0d140ce40ca80c1e0b910aed0a6f09e20999091908cf085107c4078506eb066b05d10592055304ef04d9044f03e9034402b70244018600ef00d700660000))) else (if page < 14 then (if page < 13 then (0x1bb8d8a1a504001f40c205002780c0040011ddc6c50d282000f2061028013c060020008e220d284400a0030010004401d0007f83f41dc0e406f02f8145a506f02f813e091d284001fe0e405f02ec16e0afd283fc1c80be0578247fc1fa0c105d82bc15a09ad283fc1c80df06082dc1600af0566941fe0c104f82474a0ff072030415e091ff06f03601ae0c605b8266d304400a0030014808002200e8003fc1c80de06782f814408ed284001c20de06883241820bd05b82a413fbb8d8a5a608f013c07c02000f803b771b14b4c11e02f00f804001f0076941fe0e407082bc13fa50720304162091d2833c1820be04ff7039016e0b0057829413e08ee807203601920c60447f83c01c80e106082a013e08f8002f81700ad0528280081a6c2000f807203841bc0a003c01c40da0660320122d3869417409e01f80bed3869416c09e01f80bf660e004f018007e02fd9869425c0e403700f806002f014803ae00fc07c03c01c808003881b80a0030014e9425c0e405d01b807c03001780a401d69c3661a508802780c205001f80c005e0110076942c00fc07c02781200800308140021a5088038013c09003881800a00290075c01ea0f0072032010007503881b80a0030014e941c80ce03881bc05f88c29c12608003fc1fa0e706f02f80dc06602f81500a004f01f80bc050027011003b5896982e208003701840a8050027804401d74434a02c0146940aa02c0146942c014e04001b80d406603201840bc054028013c04000ebe02000fa06c02f816c079a50b004041fe0c1040014005802800f8046aa069429c06e03201780a805002780b005000e8003fc1820bb05802b4140040d284001c20de0648280123a508003fc1c20cd06082474e86941fe0ce06082440e2051c441a501600a34a09001600a0021c5c34a10107f83040f807103681a4051a7434a14e06701b80d406902a014005a01f0076942000ff072030415809101b00b2aa04b80dc04b01b80c005e01f00769c0d283a01820910260120051a50b8838019c0ac04f02000dc050016003aaa04b80dc03701800bc05a01f00769d0b8833810006e03081500a00200075c01f00f004001f40e206e02800c0051a507f83f41820b605982a4141a741c00ce03881474a0ff07083381820910388146000ff07c839019e0be0516942000ff072033c1820b3,0x1a951a08197b191518b11874181017c6177016ff16c21678162215bc155814cd145a13e7139d1360132312c01277121411bd111610ca107e10340fb60f2b0ead0e130d950d170c7f0c350b260a990a670a3709780921089607fc0798074106ea068406520615059504fb048a041703b1032602b3023301b50151011200ae00570000) else (0x1e00e407003381800a0048823810006e03000f806002f01055407802000dc05002680c005e02d0100047c015c090018f803901c20de060824010006e028013c07403601800bc058029010004401de0080037014007c03001780a40400110076942000de05001f40e206e03681a40a004f01780a002200ee0662207802b80dc05001f00c0050020008803b5803c019c090028f410d283841820bd05481f00f1e00c004f02000dc03e01800bc05a02000f003b4a0e105f027c11de00c0057027812008003700f806002000f6941dc0e405f02c015e08ec440f005700c405f88834a065e060f007503900da02dc440f005700c4059c0c1ea0f007202b815009004001d40dc04f01800b804000ec440f005700c40519c0c804801c40a3a507e83901c20c105f02c34a0ee07202f815e091f0072038012008003701800bc04f0180082e883c0062011ba20f002080c7c01c80ce04f024010006e02f00c004001e0077e02b815007c03880c76609001d00d8021a5072038419e0c1048c001fa0f907603841bc0bc05c828013b7009703c01c20b805b02b81520a004001f40dc05101f00c005a01f00b803b4a0e0067018003e00ff507803901c009e04802000ea06e030013c0600290077d03841bc0db0668328135a5080030417c0b305802b4141a507c83841820be05802b4141a5080030417c0b305802a4141f20e106082f81600a905001034a10006082f81600a905001f00f1a509703900dc05a02b00f806002f014803b4a0ae02d015805de00ae02080c74a14006002b815008001f00c005c020a083c018009004001b807c03001780b404000ead40ae048007c01fc0cc4455409703c015c06e01f00c005000ecbc1a505d010407a028ad40ce048007c01f9c09003881540a3a506702b005801f007c7c18008002800f8060029012808002200ece06602400e2051ddc0f006702400bc03e018008003fe0070d283fc1f80f807783901c20c105f02a413e07dd284001f80fa07c83a01c80e105f02ec1700b6055028013e0990478222000ff07d03bc1c80de06e036419a0c806082f816e0ac051024011f0007d03c81a00c205e02b814007002000f806801da508003fc1f80f9072037c1820be05d82d815fa508003fc1f80f907703901be0c105f02e816e0b0d284001c80c105f02f0123a508003fc1fa0f907202f816e0b00206942000ff07e03e41de0e8072038417c0b805b82a414c07dd284001fe0e406f030415e0a0,0x1bf51b371aaa1a7b198918ff184017a617671701166a162d15a3154c150d14e8149c145d139c135d132112ca128011f611c4119210fb10b21075102b0fad0eba0e700dbf0d690d050ca10c3d0bda0b690ade0aa10a7209f4095c091d08900844080507c9077f06f406b806450630059804b203d90335029d01f801a1012300640000)) else (if page < 15 then (0x174425c0f0072030417e06e01800bc05200ed605a60d2839019c0c005f827c10006e01800bc052020d283b81c80d006402bc12208e02601200536a0afe140060020007c03b01800a4041a506702b813c00fba0110078027812005001480834a0e406802bc140091f0070033815c09e03701800a203e01800a004000ef0060024411f8881e00c0057024010006e01f00c005a020d905c01e00d104882000dc06002800c005b69822009002800c005e02d0105d00d2844013c09002800c005a020b803c010006e02800c005802b014009f4a0ae01700b005197c2e00f0070837814008003e01b80a0030016f032e816982e00f006002fc15e080037014005a020008f030d905c01e0080037014006002db083c0180080037014007c02d0105a6078030010006503081780a003e0180082d303c016c080037014007c03001780b4040011d625a62aa02000e206e03081500a004f0148080023ac4b4c55404001b80c2054028013c06002d0100047771b142c00f0067024010006e030814009e0300148083a01c5c0e206f027eee3628694180080030814009e03e01800a0040011e825a60d2850018009e04000f8060029010007b8185c01e00e406082f81220800370140060029d62160078039019c09004001f40dc06102f014009e030014808358969834a160072030417c0ad04882000c205d02c814009e020e06161078039017c0af04001b80a003e01800a4041c0c2e00f0072030417c0af04001b80a0030014f803b01c80e006e033819a0ca05b82bc15a0a70486b10b003c016c09004001b80c2054028013c06c0290106b0078033812008003701840bc0300148082c20f006002000dc05001f00a4041500a70508240113ac4b4c07903081740b2054d625a60b002000fa06102e81640a80500278082e00f004001b80ca050d625a603081740b2054026d841e00ac04001780a003001600a004001f008dc01e00800328140061ac4b5057f0b002000fa06102f01500a0020d2839019e0c105f00b803dac40b405602a5c01e00e406082f815209104001e00dc05001800b4051d0434a0c105f02c01520a003e01e3a0840418207c03c6cc34a0fd07d03b01b80c105de940f807503201840b405902a0072e206e03601ac0ba05b0157170b803c018008003701840bc05002780e806c03001680a004000ed2858029c08003701a80d206403081780a8050027808001da50b8833812008003701840a8050018008001d9c09003881840a3ac034a0ce00f803f4a05501d00db771b140b4056d283901a00c1048823b11069415c090037014007c030015008001c00cd2839019e0c105f02bf8b85c02020f0060824410006e02800c005a028a701c80dc05e02d01500a004f011006c02e00e,0x1f291e9c1de81d5d1cdd1ca01c3a1bf01b4c1b1d1a901a05199f192c18ae187117d7172316b0163f15b21518147113ca131612d71230119610fc102e0f600eb90e1f0d7b0cc70c3a0bc90b8d0b340a9a0a5009f7095f09150888083107ff074d06da069b063705c6056f049403d5033d030102c2029202600216017c013200980000) else (0x1a507f83c01c80de06002f81760b7057827fc01c80c005d02dc15e090040014007e020f0072033817406f03200ebc019c09e04801bc0c800ffc06703300e206d0277f83e81dc0ec075837817c0b7055022fc01c80c005b824010003f0168083c01c80ce05702b00dfa507f837817c0bb05b82b81580a904f823bfc1f80f007703901c00de06002f81760b7054e70278120071028807bfc1fa0f007203781800be05d02dc15e0ac04ff803901be0ce04802000dc030010007b8b85c01e00e4064830017c0bb05b82bc120080037814005a0208083c01dc0e406f03241800be05d82dc14c09004001bc0d20640280082020fd07803b81c80e006f033817c0b704802000de0660320140060020f007203201800be05d82dc15e09004001bc0a805001680838b86c81fa0f006701e00dfe00ce06401bc09002df006702e80de03a016f8033813c06f016807bc01c80cf06002000415501e00c004001b80a003e01800bc05a02000fe942800c005d027810003e01800b004001ed625a60b002000c2054028013409202000ff8033019006d0348190058028f0064030015c080037014007c02e01600834a0ae054827808203f0165041e00ae04802000dc05001f00c0058028fc07802a00da0690320124059f80f006002b8120080037014007c02d0105b02b813c04101ff80240082031d285001800ba05b02000ea03e01800b0041a50a003001740b604000f806002d0106942800ff07703841800b6057820007c03001600a00417e0b4c1a50a0030010003e01b80c0041f80ba02080f405b7441e00e405701befc0694058028bf01a50a003001740b604000f8060020fc06602b80e206d0175d00d2850416c09e048014007c0300105d02b813c04101fdc025011007802000de05002480e0060029010004401f8e0b6054029e020ff07e03dc1e00e00606cc34a0fc07a8393c01c80c004f824010006f02800a0041e00e406002b815a09004001bc0a00280107e03ec1c00dd050ff83f41e00ee07403901c00de068833817c0af05602ac1420900447c03dc18e0b6d906941fe0fa07b832c17c0bc05982ab4a0fb074039c1c80d806482f816c09f0470223c01d80e006e034419c0ca04802334a10007f83b81c80b304feb007c03c01c80e0067024010006f0320140060020fe07800834a0e4068033c182091,0x1a8919fe1974191e18c8187f18021792174916be162715de154714ca13fc131612301172111910d01087103e0ff50f5b0ed00e430de00d560cff0c740c110b870b4b0b1c0a910a13096108e108a50866083407b4076b06eb06af05fd05ce0577053a04bd043303f7031f02f0027201da016a0113006c004a0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1020 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4061 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x2000000000000000000000000000000000000000008001001040000001488080008000000000000000000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4062 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4062 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4062 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4062 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4062 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4062 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4062 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4062 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4062 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4062 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4062 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4062 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4062 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4062 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4062 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 60, refAt (960+i.val)<4062 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1020) : refAt i<4062 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4062, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1020) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4062, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1020
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2da811ec08f408c703ed0231c09dc08c702af0231c0fec0711023d8081808f60156023d800d809d2020703af0081c09c4020703fb01e3403fe0fd600ff8122803fe07ba00ff83db803fe048200ff83e6803fe0f0600ff8131803fe082600ff81b0803fe06d600ff8201803fe085200ff821a803fe04ce00ff81a1803fe04ca00ff817d803fe047a00ff83fa803fe048600ff833a803fe06c600ff8386803fe07e600ff81fa803fe07fa00ff81eb803fe062e00ff807f8040e049e010381d08040e08c601038081811be098e046f8085811be04be046f8205811be0812046f8165811be051e046f81da811be0872046f8279811be09ea046f816f811be085a046f81d3811be0842046f820c811be088e046f839a811be0b46046f82fc811be01f6046f8392811be01e603b8812fc10f404bf0413012fc099404bf0317012fc1a5404bf0595012fc115c04bf0267012fc0d0c04bf02fb012fc0dac04bf0361012fc04ac04bf012d012fc17ec04bf046f012fc0b7c04bf0411012fc0ed404bf02db012fc1e1404bf0439012fc097c0a0b042d0282c14940a0b04210282c19fc0a0b04190282c0ffc0a0b0447020a4131e082604c782368131e081204c7813b8131e087204c78216819ea08db06950236c104c08db05950236c115c08db036b0236c0d8408db012b0236c04b408db05fb0236c15d408db02df0236c1dd408db03b50236c106408db02db0236c108408db043902164040e0f06010381d08040e049e010382098040e0e1a0103834a8040e0fbe010383088040e02760103809c8040e087e010381bb8040e05ce01038081811b60da6046d830e811b60bb2046d839d811b605be03b4821fc104c087f0265021fc0c5c087f0267021fc0d0c087f0595021fc0dac087f0361021fc12c4087f026f021fc0a8c087f0237021fc1324087f072d021fc053c087f04f3021fc13d4087f0153021fc057c0a4900ff8209803fe04ca00ff83fa803fe06c600ff81fa803fe062e00ff83c1803fe048a00ff833a803fe04ce00ff81a1803fe06fa00ff81ee803fe0f6e00ff83e6803fe0d2a00ff81b0803fe06d600ff8201803fe085200ff821a803fe0b2a00ff822b803fe01fe043f8263810fe06ee043f80c7810fe08da043f821f8141608160505814d81416076a0505816f81416036e0505809b8141606320505808e8141608a20505816181416030207da80dbc104c036f026500dbc0fd4036f031700dbc0d84036f03f300dbc0f5c036f059500dbc115c036f025900dbc0c84036f045500dbc0844036f04dd00dbc1364036f079b00dbc06dc0a0b078d0247410fe01fe043f83c1810fe048a043f83fa810fe0fee043f8209810fe04ca043f81b1810fe07ea043f818b810fe0fd6043f834a810fe0b2a043f822b810fe06d6043f81b0810fe0256043f8096810fe0bf6043f821f814160aea0505816f814160216050583ba81416076a0505820c8141605b605058210814160872042c8236c104c08db07830236c098c08db07cd0236c090408db023d0236c1fd408db02430236c091408db07f70236c118c08db03dd0236c1edc08db014d0236c050408db043f0236c102408db02770236c10e408db042d033d410fe01fe043f8209810fe04ca043f83fa810fe06c6043f81fa810fe062e043f81b0810fe06d6043f8201810fe0852043f821a810fe0482043f8121810fe0e1a043f81fe810fe087a043f8227810fe0f06043f8122810fe0cea043f81f9810fe07ae043f8133810fe0686043f81be810fe047a043f81ee810fe0f6e043f83e6810fe04c6043f834a810fe0b2a043f822b810fe05f6043f8095810fe025a043f82fd810fe0e9e043f8236810fe0fb2043f816f810fe0822043f8282810fe0f36043f82bf810fe09b2043f82fc810fe0426043e8263c03fc098f04130263c0994098f07f50263c0d8c098f03f50263c0c5c098f07830263c0d84098f02450263c19d4098f03f30263c0f5c098f02670263c0d0c098f037d0263c1fac098f03dd0263c1edc098f07cd0263c1a54098f04b10263c0a7c098f07e50263c04b40fb100ff8209803fe0f0600ff8131803fe0f9a00ff8120803fe047a00ff83fa803fe048600ff8122803fe0fee00ff8231803fe06c200ff833a803fe06c600ff81f9803fe07ae00ff81b5803fe080600ff8214803fe086a00ff8386803fe07fa00ff81fa803fe0fd600ff81ee803fe0f6e00ff834a803fe0c2200ff809c803fe0c7a00ff81bb803fe01fe04c781738131e020604c7813d8131e0c3a04c780838131e0bb204c7839d8131e05be03b48173c1a5405cf05df014d4040e0826010381b08040e06d6010382018040e08520103821a8040e07fa010383088040e01fe0103834a8040e0272010381328040e062e0103801d8040e0bb20103802b8040e0d7e0103816f8040e09fa0103808581d4200770695001dc104c00770267001dc0d0c00770265001dc0bec0077036b001dc18cc0077029d001dc132400770447001dc041c0077003b0081c1054020703fb0081c18a4020701130081c0384020700df0081c13cc020704fd0081c1604020705530081c0bd4020704c70081c0b9c06d100ff834a803fe051e00ff8149803fe050200ff8366803fe0bb200ff807f8040e0206069d816f81c2a0c7b0783031ec09140c7b07f5031ec1fdc0c7b0413031ec09940c7b0363031ec0fd40c7b0317031ec0d840c7b0675031ec0fcc0c7b03d7031ec099c0c7b0343031ec0df40c7b07eb031ec0f740c7b07b7031ec1f340c7b0595031ec0dac0c7b04b1031ec0a0c0c7b026f031ec0a7c0c7b02a3031ec08dc0c7b07e5031ec041c0c7b04c9031ec1cb40c7b0261031ec13cc0c7b014f031ec054c0a490611834a818460826061180a0818460c22063d8389818f606ee063d831e80a7208c702670231c0d0c08c702650231c0bec08c703610231c0dac08c704250231c107408c704490231c105c08c706a10231c0a3c08c7026d0231c141408c700170231c006408c506118141818460d3a061083fbc1fdc0825) (ReplayFast.packedGroup 3 0x14f0237c105408df04390237c0fec08df02db0237c0ed408df040f0237c176c08df06290237c044c08df04f30237c13d408df07330237c054c0a4903b380a080ece028a03b380a380ece0e2603b382f280ece054603b381bb80a720037001b01d9c1004076502bf83e680afe07ba02bf815f811be057a046f805580aba057f03dd015fc1f34057f023d015fc1edc057f0695015fc104c057f0463015fc02ac057f070d015fc10bc057f02bf0237c187c08df071302f14118e0d2a046382098118e04ce046381a18118e04ca0463817d8118e06d6046381b08118e0846046382138118e0562046381d78118e04e2046383b18118e0566046382168118e0832046381fd8118e0872046382238118e0eaa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x46f820e811be0892046f820b811be08c6046f800d811be08de04c783898131e0766027a8237c104c08df02670237c0d0c08df02650237c0bec08df03610237c0dac08df04250237c107408df04490237c105c08df001b0237c0c5c08df070d0237c1a5408df05950237c04e408df05e30237c18cc08df061f0237c132408df04470237c10b408df) (ReplayFast.packedGroup 1 0x46f8209811be0e1a046f81ee811be0f6e046f83e6811be04ce046f81a1811be04ca046f817d811be06c2046f81b5811be084a))))
def a0 : List (Nat × Nat) := [(13,0x56a048013c05e00f), (29,0x78038015008003701900a805002780c0058028010007c02200e), (127,0x1e00e406002dc15e090040014007e020), (129,0xae048013c05c00f), (219,0x1c0c36410107f83c01dc0e406f030017c0bb05682a80de06d), (286,0x3381740ae048010407e00f), (303,0x6c507803901c00ce04802000ea06f028013c060020), (351,0x1e00e407003001740ae04802000dc05001f80d8058020), (371,0x1e00e406702a0120080037014009c03a01b00c004000e), (473,0xd285c41c00ce060024010006e02a014006002f016008002200e), (543,0x3c01c80e0056024010007503681a40bc05001800b004001f), (561,0x3c01c00ae04802000dc05002780b8058020), (566,0x4401e00e404f02400de064028013c058020), (567,0x3c01c80e006002b812008003a81b80a004f01d00d8058020), (776,0x2e20f0070033813c09004001b80a805001800b004000e), (1019,0x1fe0f007203781800be05d82dc15e09f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e7821c80b9e05b602e781da80b9e05be02e7813c80b9e0b3602e7821280b9e083a02e7822480b9e082e02e7835080b9e07ba02e783db80b9e0f0602e7834a80b9e0b2602e7813f80b9e05ae02e7836480b9e04ea02e783ae80b9e09ce02e78389809ea05af03dd016bc099405af02fb016bc165405af0099016bc148c05af00c1016bc039405af0501016bc13e405af00310380409be002e026f83c1809be0396026f807f809be07ba026f83db809be0f9a026f8209809be06c2026f80b9809be00a6026f813780b5e057e02d7830f80b5e003202d7821780b5e0cea02d781b180b5e07ae03f2815fc1a54057f0413015fc0994057f05b7015fc148c057f00bf015fc051c057f04f1015fc01c40275026f81ee809be0f6e026f807f809be0826026f83e6809be002e026f80b9809be00a6026f83c1809be0396026f8133809be0686026f81be809be0d2a026f8132809be05f6026f813780afe0c6602bf830f80afe003202bf822380afe085a02bf81cb80afe087202bf81e780afe05b602bf811080afe043a02bf81da80afe05be02bf81d380afe0afa02bf82bf80afe0b1602bf80a38182a00a706950029c104c00a702650029c014c057f0139015fc0154057f0057015fc149c057f00bf027e4014e0282005380a38014e09fa005380298149a04df03dd0137c1a5404df04130137c099404df00990137c148c04df00bf0137c051c04df04f10137c01c4027501738133805ce068601738132805ce05f6017381b0805ce06d601738212805ce083a01738224805ce082e01738350805ce078e01738226805ce082a03fa800bc1e0c002f01cb000bc03fc002f03dd000bc1edc002f07cd000bc1a54002f0413000bc1654002f0457000bc099c002f0343000bc0994002f02fb000bc0dac002f0361000bc0e84002f07f7000bc005c02e7079700b9c00dc02e705fb00b9c1fcc02e702df00b9c0ed402e702db00b9c10e402e7042d00b9c108402e7041900b9c111c02e7041500b9c0fa402e703fb00b9c0ffc02e700bf00b9c0f1c076d001783c18005e0396001781d08005e0fee001782098005e04ce001781968005e0686001781cf8005e06fa0017832b8005e0cba0017807f8005e07ba001783db8005e0f9a0017834a8005e04ca0017817d8005e06c2001781b58005e084a0017820e8005e0892001782018005e08520017821a8005e0b2a0017822b8005e057e0017800b805ce07fe0173813c805ce04f60173813a805ce0c3a01738137805ce0ef2017381fe805ce006e0173839c805ce032a017380a3805ce0ea20173825d805ce02720173816f805ce03020173808b81142002f0783000bc072c002f03a1000bc1fdc002f0173000bc0f1c002f0017016bc0f0407f50173815f805ce0f0601738209805ce04ce017381a1805ce06fa0173829d805ce065a017381cf805ce0cae017380e5805ce0742017382a6805ce0cba0173807f805ce07ba017383db805ce0f9a0173834a805ce06c201738132805ce00320173811b805ce0962017380ca805ce033a017380cd805ce0976017380c0805ce02fe0173839b805ce06da017381b3805ce0fda0173810a805ce0f26017381af805ce041e017383c4805ce09c20173839f805ce0736017380b980b5e07d602d781e480b5e067a02d7833480b5e06de02d7825b80b5e04aa02d7809c80b5e028202d780a380b5e09fa02d780298149a00330413000cc099c00330343000cc0994003302fb000cc18c400330633000cc187c00330447000cc10b400330415000cc10e4003303fb000cc0b6c003303b5000cc103c003305db000cc1d6400330629000cc037c003300e502d74005e057e001782098005e04ce001781968005e0686001781cf8005e0f06001781be8005e0cae001780e58005e01fe001781ee8005e0f6e0017834a8005e04ca0017817d8005e06c2001781b58005e084a0017820e8005e0892001782ca8005e0032001781e38005e002e02d781fd80b5e082a02d7822380b5e0c6602d7820d80b5e006e02d783bc80b5e032a02d780a380b5e097602d7809c80b5e030202d7808b80b5e06da02d7812b80dca057f0783015fc072c057f03a1015fc1fdc057f0413015fc1974057f00ff015fc0f74057f07b7015fc1a54057f0361015fc0dac057f0403015fc10a4057f0435015fc099c057f0265015fc08ec057f0035015fc164c057f07e1015fc0b54057f057f015fc0b5c057f027f015fc0ff4057f03a7015fc0b7c0e9900ff83e6803fe07ba00ff83c1803fe0d2a00ff8209803fe04ce00ff81a1803fe065a00ff81b0803fe01fe02bf838880afe0de202bf81da80afe081e02bf815f80b9e0bfe02e782a280b9e0fc602e7805980b9e055e02e78076809c2057f0695015fc1c44057f06f1015fc0ed4057f040f015fc0e5c057f0245015fc0904057f0413015fc099c057f0343015fc0d84057f037d015fc1974057f03cf015fc1f8c057f03d7015fc02b4057f03f3015fc1b24057f0363015fc03b4057900ff83f5803fe0f9a00ff834a803fe082600ff82ca803fe08ae00ff81b5803fe06c200ff8133803fe04ca00ff807f80afe057e02e7831c80b9e055e02e7821180b9e0ec602e7821680b9e006e02e7821c80b9e0bf602e7816d80b9e05be03b4815fc1a54057f00ff015fc17fc057f07eb015fc0f74057f07b7015fc0904057f07cd015fc1e0c057f0413015fc0d84057f036b015fc1094057f041d015fc099c057f0343015fc0cb4057f0265015fc0bec057f02bf0173c151405cf07a10173c1ddc05cf07c10173c090c05cf03630173c0b9c098f03f30263c0fd4098f046f0263c02cc098f026d0263c1134098f02810263c199c098f014102f1411be0826046f81b5811be06c2046f8211811be0dba046f8216811be05be046f821c811be076a02da815fc03fc057f07eb015fc0f74057f07b7015fc0904057f07cd015fc104c057f02bf0237c090c08df03630237c0fd408df046f0263c0fb4098f029f0263c09dc098f02af0263c0fec098f03770263c0e2405cd) (ReplayFast.packedGroup 3 0x26f8224809be082e026f813780b9e07fe02e7813c80b9e04da02e7820a80b9e0d4202e7822380b9e083202e7821080b9e085a02e7821c80b9e05b602e781da80b9e05be02e7817380fae0c6603eb81b780fae0d9203eb813a80fae07e603eb81fa80fae0cea03eb82ec80fae07ae061081b7c0d8406df036b01b7c099c06df034301b7c099406df02fb01b7c105406df044701b7c106406df042101b7c10b406df043901b7c0b6c06df059b01b7c109406df041d01b7c112406df059501b7c1de406df00c101b7c039406df050101b7c13e406df0031038040b9e082602e781b080b9e06d602e7813380b9e068602e7813280b9e05f602e781ff80b9e082a02e7822380b9e083202e7821080b9e085a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5910173c1f3c05cf02df0173c0ed405cf06970173c0b6c05cf05990173c10e405cf03fd0173c10b405cf05850173c108405cf04190223409be002e026f83c1809be0396026f8209809be04ce026f81a1809be06fa026f807f809be07ba026f83db809be0482026f83e6809be0d2a026f8132809be05f6026f81b0809be06d6026f8212809be083a) (ReplayFast.packedGroup 1 0x5cf06950173c104c05cf03610173c0dac05cf04030173c10a405cf04350173c165405cf04570173c099c05cf03430173c0cb405cf02650173c0bec05cf))))
def a1 : List (Nat × Nat) := [(11,0x3c01c80c005b82bc13e090040014009e020), (12,0x1e00e006002000dc05002780f806002c014008002200e), (41,0x3c0180080037014007c030014808002200e), (127,0x7803901800b7048020007e020), (185,0x69419c09e048013c02200f), (311,0x3c01c80c005b82bc120080037014009e020), (351,0x3c0180080037014007c030016808002200e), (363,0x69418008003701780a805002780f8076030016808003e00e), (371,0x1e00ce04f02400de04f01f00c005a020), (439,0x15fc34a0c004001b80a805002780f8076030014808003e00e), (567,0x1ea0f007202b815009004001d40dc04f01800b804000e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f90047c1404011f054f0047c00c40e490017807f8005e07ba001783db8005e0f9a0017834a8005e0826001781338005e0686001781328005e05f60017800b8023e011e0181831c806060f56018183f480606055e01818138806060206018182238060606ee018183ca806060d560181805f8199a011f00170047c03fc011f03dd0047c1edc011f07cd0047c104c011f03610047c0dac011f04030047c10a4011f04350047c023c030303ed00c0c102c0303040900c0c09dc030302af00c0c0fec030303b500c0c10e40303038900c0c0b7c0303042d00c0c014c0de5008f800b8023e01fe008f81ee8023e0f6e008f81208023e0f9a008f834a8023e0826008f81338023e0686008f81328023e05f6008f81b08023e06d6008f82128023e083a008f82248023e082e008f82ca8023e08ae008f8047806060eee018183748060601320181804d8060607fe018182008060604f201818138806060c3a018181b7806060baa0181801b806060bc60181816f80606028a05cc804dc0264013703dd004dc1edc01370695004dc104c01370267004dc0d0c01370265004dc0bec01370053004dc1d8c013707bf004dc18cc01370447004dc1054013705af004dc0fec01370073004dc037c0bd5009981ee802660f6e0099834a802660b0e0099815f809c2011f06950047c005c011f05ff0047c03fc011f03dd0047c1edc011f02410047c1f34011f07830047c104c011f02670047c0d0c011f02650047c0bec011f03610047c0dac011f04250047c1074011f04490047c105c011f032d0047c1514011f008f004cc118c0133001b004cc0264013703ff004dc100401370279004dc09ec0137061d004dc1c4c013705e3004dc1554013700c703bc402660dee00188047c1e0c011f01cd0047c0e84011f06950047c005c011f05ff0047c03fc011f03dd0047c1edc011f04130047c099c011f03430047c0d84011f023b0047c1db4011f07bb0047c12c4011f042d0047c1f9c011f04390047c10bc011f02db0047c0264011f03b50047c148c011f02df0047c051c011f03a70047c1704011f013b0047c15f4011f06e10047c07ec011f05cb0047c086c011f035b024a4005e01fe001781ee8005e0f6e001783e68005e0826001781b08005e06d6001782018005e08520017821a8005e04ce001781a18005e04ca0017817d8005e002e008f82058023e0812008f813b8023e076a008f821c8023e05be008f82168023e05c2008f82108023e0dc6008f820c8023e088e008f80478026e0136018183f8806060cf60181805f806060a4e018180c0809be0c3e026f81f4809be0bee026f8048809be0fe6026f8167809be06c607d480c0c03fc030303dd00c0c1edc0303041300c0c1f340303001700c0c09dc0303040900c0c10e40303042d00c0c023c030306e300c0c026c030307f100c0c19ec030300bf00c0c148c0303014100c0c0d840303036b00c0c100c0303042900c0c10d40303040b00c0c0ed4030302df00c0c0b84030302c900c0c1e0c030301cb00c0c099c0303026500c0c00d4030306a300c0c1f740fad009b80478026e0826009b81338026e0686009b81328026e05f6009b81b08026e06d6009b83e68026e002e009b82048026e0872009b82168026e0842009b820c8026e088e009b83718026e0806009b82148026e086a009b82058026e076a009b816f8026e0f06009b80e58026e06fa009b807f8026e07ba009b83db8026e0d2a009b82ca8026e08ae009b81968026e0742009b832e8026e073e009b82a68026e0cae009b83fb8026e0a76009b83cb8026e057a009b811b8026e07d2009b82588026e028e009b80ca8026e033a009b825d8026e0302009b80bf8026e06da009b82288026e06ce009b808b8026e0fda009b809b8026e042a009b83c98026e06be009b839f81fba011f04130047c0d84011f036b0047c1f34011f00170047c1024011f04390047c10b4011f04210047c09dc011f00ff0047c0f74011f07b70047c099c011f03430047c0994011f02fb0047c1094011f041d0047c1124011f04170047c023c0137028f004dc1a8401370053004dc0afc0f51008f82098023e04ce008f81a18023e04ca008f817d8023e06c2008f81b58023e0f9a008f800b8023e0812008f821c8023e085a008f82108023e0832008f82238023e0806008f82148023e086a008f82058023e076a008f816f8023e0f06008f80e58023e06fa008f807f8023e07ba008f83db8023e0d2a008f81d08023e0fee008f815e8023e011e009b830f8026e07ce009b81f48026e059a009b80a38026e0b96009b82e780b3a011f07830047c072c011f03a10047c1fdc011f00170047c03fc011f03dd0047c1edc011f07cd0047c1a54011f023b0047c164c011f07e101674005e0f06001780e58005e0826001781338005e0686001781be8005e01fe001781ee8005e0f6e001781208005e0f9a0017834a8005e06c2001781b58005e0806001782148005e086a001782ca8005e08ae001781328005e002e008f81378023e05ce008f80478026e0c3a009b813c8026e04da009b801b8026e07fa009b82fd8026e05be009b82cc81a5a011f07cd0047c0f74011f07b70047c0b9c011f06950047c04b4011f012b0047c104c011f03610047c0dac011f04030047c10a4011f04350047c1654011f04570047c099c011f03430047c0994011f02fb0047c05cc011f03130047c00dc011f069b0047c17ec011f046d0047c0b7c011f00bf0047c0ed4011f05270047c0b6c011f008f004dc024401370439004dc10b40137009b0169c108405a7070d0169c106405a703fd0169c111c05a7044b0169c16640cbd009b81ee8026e0f6e009b82918026e0f9a009b83c18026e0826009b81328026e05f6009b82ca8026e06d6009b81218026e0f92009b804e8026e013602d3834b80b4e08e202d3816980b56049e02d582e580b52062706950189c104c062702670189c0d0c062702650189c0bec062705950189c18cc062705750189c111c06270313018ac0c540b91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x37d0001c0f3c000703d70001c0fcc000703630001c0b7c000703a70001c08840007057d0001c08740007057f0001c0994000702fb0001c0dac000704250001c1074000704490001c105c0007065d0001c1f8c000706a10001c1b64000706990001c1a7c0007024b0001c03fc000703dd0001c1edc000702410001c1654000704570001c0cb40007008f0001c0fb4000704090001c09dc000702bd0001c0fec000704390001c02740007042d0001c148c000706e30001c0304000700c30001c051c000700630001c187c000700910001c046c0007013d0001c047c000704550001c0604000704ff0001c14040007022f0001c0c340007040d0001c07f4000701e10001c138c000701d30001c0fe4000702e90001c000c0a59018181cb80606046601818018806060882018180f580606041e018180eb8133202ff023500bfc05fc0303052d00c0c000c07f1006380b08018e028e006380628018e074e006382bf8018e0d2a006382098018e0b2a0063822b8018e04ce006381968018e06c20063811d8018e024e0063809e8018e022a006382a08018e04ae006380318060602ba018182418060608c20181828a806060a3e0181812380606045201818126812d2011f03dd0047c1edc011f06950047c104c011f02670047c0d0c011f02650047c0bec011f03610047c0dac011f04250047c1074011f04490047c105c011f00ed0047c166c011f04010047c1b24011f009d0047c148c011f00c10047c0394011f) (ReplayFast.packedGroup 1 0x704130001c1e0c000703610001c1a54000707cd0001c005c000707110001c1bc4000703b50001c103c000703970001c099c000703430001c072c0007))))
def a2 : List (Nat × Nat) := [(1,0xf0072030016e0af04802000dc020), (11,0x7803901800b704802000a0020), (49,0xe0614107e03c01c80d006682000f206e01e00ec06002d), (76,0x3c01800ae04802000dc05001f00b404000e), (77,0x78030015c09004001b80a004f01f008002200e), (191,0x15502500b7057829c10806801c00c0052011), (192,0x6b107f83ac1c20cd02a00ec03e01b), (393,0xf006002000d406602800f806002c014008002200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42d005ec1064017b0439005ec111c017b02db005ec0ed4017b059b005ec0b7c017b02d7005ec0aa4017b0363005ec0fcc017b03f5005ec1d74017b014702d04023e0826008f83e68023e0006008f83b78023e0f06008f81338023e0686008f81968023e06c2008f82a18023e002e008f83bb8023e07ba008f83568023e0482008f834a8023e04ca008f817d8023e0b2a008f81b58023e0f42008f81218023e06c6008f83868023e07e6008f81fa8023e011e00bd80bb802f6072e00bd81bf802f607ae00bd8312802f607b200bd80ef802f6017a00cf80598033e084600cf83b18033e055600cf81568033e085a00cf831d8033e087200cf80a58033e05b600cf82cd8156a017b008f005ec05dc017b0003005ec1e0c017b0397005ec104c017b03dd005ec1dbc017b0267005ec0d0c017b032d005ec0d84017b0543005ec005c017b07a1005ec0d8c017b03f3005ec0dfc017b03d7005ec0f64017b01df005ec0914017b03cf005ec1894017b07c1005ec0994017b03f5005ec0c5c017b0241005ec090c017b070d005ec1f34017b0777005ec1ab4017b0695005ec0dac017b0425005ec1074017b0595005ec115c017b02fb005ec1134017b044b005ec0a04017b028b005ec0a34017b0419005ec18ec017b0421005ec0524017b0165005ec052c017b042d005ec0354017b055b005ec10e4017b0261005ec0494017b02db005ec0e34017b03b5005ec07ec017b02df005ec1254017b035b005ec084c017b036d005ec1154017b039b005ec1104017b0357005ec034c017b01e3005ec18b4017b030f005ec19a4017b050d005ec1424017b04e3005ec02f4019f04430067c0344019f00cf00e5c08bc08b901778209805de07ba017783c1805de00060177800b805de0ede01778133805de068601778196805de06c2017782a1805de0f82017783d0805de06c6017781fa805de07e601778120805de048601778386805de0f9a017783bb805de0d5a0177834a805de06d60177807f805de016601778211805de0566017783b1805de085a0177821c805de05b601778306805de076a017782ec80b7a01ff0695007fc104c01ff0267007fc0d0c01ff0265007fc0bec01ff036b007fc0d8401ff044b007fc0a4c01ff0281007fc106401ff0421007fc10b401ff0439007fc0b6c01ff060d007fc0ed401ff05d9016f4023e0826008f81b08023e06d6008f82018023e0852008f821a8023e0482008f81ee8023e0006008f83b78023e0f06008f81338023e0686008f81968023e0a86008f800b8023e0f42008f81218023e0e1a008f81fe8023e087a008f81328023e06c6008f81fa8023e062e008f82278023e07e6008f81228023e0f9a008f83bb8023e0d5a008f817d8023e0b2a008f811d8023e0962008f8047803fe04a200ff81cb803fe06fe00ff81eb803fe0c4a00ff81e7803fe07b200ff82d8803fe03be00ff83b5803fe029600ff806a803fe016600ff8211803fe055600ff8156803fe085a00ff82ad803fe087200ff82cd80b6a01ab0397006ac099c01ab0343006ac0d8401ab0363006ac0fcc01ab03d7006ac0f3c01ab0241006ac090c01ab070d006ac0dac01ab0425006ac107401ab032d006ac099401ab02fb006ac165401ab044d006ac112c01ab028b006ac0a5401ab028d006ac105401ab0419006ac083401ab055b006ac0fec01ab0421006ac125401ab042d006ac0d5401ab01fd006ac10e401ab036d006ac0e6c01ab02db006ac0d7401ab01ed006ac103401ab04cd006ac0c2401ab0177006ac143401ab00d501fb4023e0826008f81338023e04ca008f801a8023e07ba008f83d08023e0486008f83868023e0eee008f83568023e06d6008f81b08023e011e00ff8059803fe084600ff8159803fe085a00ff8083803fe0e2e00ff8306810e2011f04130047c099c011f02650047c00d4011f023b0047c1ddc011f03dd0047c1ab4011f06950047c0d0c011f02fb0047c0dac011f03610047c0a14011f044b0047c0a4c011f05c70047c1064011f05db0047c1084011f02db0047c10e40859001780e5819ca000707cd0001c0f74000707830001c1a54000704130001c099c000703430001c0cb4000702650001c0bec0007036b0001c0d84000707b70001c03fc000700170001c1c44000706f10001c0ed40007040f0001c000c011f05ff0047c1514011f07e30047c1ddc011f008f00e6c1024039b02af00e6c10e4039b063900e6c10b4039b042100e6c1db4039b041900e6c187c039b044702f44023e0f9a008f83788023e076a008f816f8023e0d2a008f834f8023e07ba008f83db8023e0826008f81338023e0686008f81328023e05f6008f81b08023e06d6008f82128023e083a008f82248023e082e008f82ca8023e08ae008f80768023e01ba008f82cd8023e07fe008f82008023e04e2008f8047807360c3a01cd801b807360b9a01cd80638175a011f03dd0047c1edc011f06950047c104c011f02670047c0d0c011f02650047c0bec011f03610047c0dac011f04250047c1074011f04490047c0cb4011f023b0047c1aa4011f059d0047c148c011f05270047c01d4011f03e10047c0bcc09f1000383c18000e0d2a000383e68000e002e000383888000e0de2000381da8000e081e000381cb8000e05be000381d38000e0d3e0003807f8000e07ba000383db8000e0826000381338000e0686000381328000e05f6000381b08000e06d6000382128000e083a000382248000e082e000381be8000e03960003832e8000e079e000383f18000e043a000381108000e07ae000383508000e0afe000382be8000e07e6000381b18000e0006008f806e8023e0266008f80978023e07da008f82048023e057a008f81fd8023e0872008f804e8023e085a008f82918023e0842008f80ab8023e0182008f80b08023e0832008f82238023e004a008f83168023e0e4a008f81868023e060e008f81858023e09fe008f82958023e0056008f804980ee2004b04f90012c1404004b00310012c00b4004b07250012c00940705) (ReplayFast.packedGroup 3 0x14980728052602720149802a8149a01a303dd0068c1ab401a304130068c099c01a303430068c099401a302fb0068c1d8c01a306330068c187c01a304470068c10b401a304390068c0b6c01a303b50068c166c01a3040f0068c167c01a3060d0068c144c01a30765028d4033e0eee00cf81b08033e06d600cf82128033e083a00cf82ca8033e08ae00cf81338033e068600cf81328033e05f600cf81428033e089a00cf82258033e082a00cf83198033e07f600cf801b8033e0baa00cf816f8033e074e00cf82e68033e018e074a805ec0f74017b06ad005ec1a54017b0413005ec099c017b0343005ec0994017b02fb005ec0dac017b0361005ec161c017b0423005ec109c017b02b1005ec0a14017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd0068c033c01a305950068c115c01a302650068c0bec01a3036b0068c034402cb003700b2c052402cb02db00b2c10e402cb042d00b2c108402cb042300b2c106402cb044700b2c105402cb03fb00b2c175402cb02df00b2c103c02cb05cd00b2c041c0b3d0149839c805260d2a014982098052604ca014981da80526081e014982ee805260bea) (ReplayFast.packedGroup 1 0x68c104c01a307cd0068c000c01a3076f0068c1e0c01a302670068c0d0c01a3032d0068c0d8401a305430068c005c01a303dd0068c1ab401a3008f0068c1ddc01a3))))
def a3 : List (Nat × Nat) := [(1,0x3c01c80c005b8240100020), (11,0x34a0ff07202dc15e091), (18,0xd6255408f01780a803e01d808003e00e), (71,0x1e00e406002dc10006e028013c07e020), (94,0xf006002dc15c09e04001b80a004f01f00b404000e), (103,0x1a507203381800ae04f02000dc03e01800b004001e), (104,0x3c01c80e006002dc10006e02a014009e020), (106,0x34a14e07f83901c20ce066032017c0bb05b82780f806e028013c03c00e), (127,0x7a83c01c80e006702a013c08003a81b80a8050018008003c00e), (164,0xd620f0070030010006e02a014009e03e01800a404000e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42b00e6c0b34039b036302dd4023e0826008f81b08023e06d6008f82018023e0852008f821a8023e0816008f81da8023e05be008f81d38023e07ba008f834a8023e04ce008f81968023e0b12008f82bb8023e0b4a008f81b18023e0b8a008f82918023e07e6008f81fa8023e014605a28031c023c00c704130031c1f3400c700030031c1dbc00c707830031c099c00c703430031c0cb400c703610031c150c00c700170031c1ddc00c703dd0031c1ab400c702410031c1a5400c700eb0031c03a400c700dd0031c034400c7006300e6c033c039b01cd00e9c074c03af02fd00ebc0bfc03af02a100ebc18c403af070d00ebc0b4403af02c500ebc1ac403af037700ebc0e5c03af037f00ebc189403af00c702ac4074e082601d383c18074e000601d381ee8074e002e01d383568074e0f9a01d383b78074e04ce01d381a18074e065a01d381b08074e0a8601d383bb8074e011e01d3834a8074e01d601d380748074e01a201d380318074e01ba01d380678074e039a01d380e98075e046e01d780eb8078e072e01e382e18078e044201e381eb8078e07e601e381b18078e0c8e01e380638078e0a4e01e382ac8078e012202c080ebc104c03af026700ebc099403af01d300ebc00dc03af036100ebc0dac03af040300ebc10a403af043500ebc0ff403af043d00ebc1e0c03af000300ebc0f7403af001700ebc1ab403af07cd00ebc1dbc03af034300ebc0cb403af054300ebc1ddc03af008f00ebc1a5403af00eb00ebc03a403af00d100ebc018c03af00dd00ebc033c03af01cd00ebc165403af045700ebc0bec03af060700ebc103c03af041100ebc10e403af059900ebc05dc03af042d00ebc111c03af0421020c4074e082601d383e68074e000601d383b78074e0f0601d381338074e068601d381968074e06c201d382a18074e002e01d381ee8074e0d5a01d380478074e0d2a01d3806e8074e01d601d380748074e01a201d380318074e019e01d383bb8074e04ca01d3817d8074e0c6601d3830f8074e0ee201d382238074e085a01d381cb8074e082a01d3821c8074e0b8601d381fd8074e05b601d381108074e07ae01d381da8074e0b3601d381f98074e05be01d381b18074e074e01d382178074e0afa01d380128074e0182058a80e6c005c039b036b00e6c0d84039b042300e6c0ac4039b03af00e6c02f4039b076300e6c10b4039b03fb00e6c0fcc039b05fd00e6c10e4039b036300e6c0304039b02db00e6c0aa4039b059b00124018e0826006383c18018e07ba006380018018e0ede006381338018e0686006381968018e06c2006382a18018e011e0063834a8018e01d6006380748018e01a20063806e8018e01ce006381258018e0f9a0063800b8018e0eee006383568018e0482006381328018e05f6006382ca8018e06d60063801a8018e0072006383b88018e072e006382e18018e043a006381108018e07ae006381f98018e04d2006381b18018e0f5a006382918018e018e006380e58018e00c601cd82bb807360a2601cd828d80736063601cd802f8073600b601cd82358130200c700c10031c104c00c703610031c0dac00c704030031c10a400c704350031c099c00c703430031c099400c702fb0031c109c00c702b10031c0ab400c702b50031c0aa400c704190031c0ff400c7006300e6c111c039b02df03304072e07ba01cb83568072e0dda02848068c005c01a302670068c0cb401a303610068c1e8401a303630068c0fcc01a300bd0068c02cc01a302930068c0a2c01a303970068c0dfc01a303d70312402f604ce00bd8196802f606c200bd8159802f6055600bd81cb802f606fe00bd81eb81892011f04130047c1f34011f00030047c1dbc011f07830047c099c011f03430047c0cb4011f03610047c150c011f00170047c1ddc011f03dd0047c1ab4011f06950047c0994011f008f005ec0fb4017b0409005ec0abc017b028f005ec0fec017b0439005ec18e4017b00b3005ec1f2c017b042d005ec187c017b05ef005ec031c017b0145005ec149c017b0055009c4023e0826008f83c18023e0006008f800b8023e0f9a008f834a8023e0b2a008f822b8023e06d6008f81b08023e04ce008f81328023e011e00bd831c802f60fd200bd8211802f6084e00bd811d802f6085a00bd83d4802f6087200bd801b802f605b600bd82fd802f605be03b48047c104c011f07cd0047c000c011f076f0047c1e0c011f02670047c0d0c011f032d0047c0d84011f05430047c005c011f07770047c0f74011f06ad0047c1a54011f02650047c023c017b00bd0068c0344039702fd00e5c0bfc0397063100e5c0ac4039706b100e5c031c0397014500e5c149c03970055009c40346082600d183e680346000600d183b7803460f0600d1813380346068600d181968034606c200d182a180346002e00d181ee803460d5a00d18047803460eee00d1805e80346019e00d1834a803460b2a00d1822b8034604ca00d1817d8034606d600d180b280346006e00d180688072e05b601cb821c8072e085a01cb82108072e084601cb820c8072e088e01cb820a8072e07f601cb82ea8072e05be01cb82e68072e018e01cb80a28072e0a4e01cb802a804e201a306950068c023c01a303dd0068c104c01a307830068c000c01a300170068c1ab401a307cd0068c1dbc01a302670068c0d0c01a3032d0068c0d8401a305430068c1ddc01a300bd0068c033c01a301650068c0f9c01a302650068c00dc01a300d100e5c0dfc0397039700e5c16540397045700e5c0bec0397036b00e5c0ed40397059b00e5c0b7c039703a700e5c15f40397022100e5c18940397059700e5c1f0c039701df00e5c05dc0397044700e5c10640397042100e5c10b40397040700e5c10ec0397011d00e5c156c0397014b009c405de082a017782cf805de07f605cc80b2c099c02cb034300b2c099402cb02fb00b2c1d8c02cb063300b2c187c02cb044700b2c10b402cb041500b2c10e402cb03fb00b2c0b6c02cb059b00b2c167c02cb051300b2c174c0a35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41d0047c1124011f05950047c115c011f023b0047c00e4011f04b10047c060c011f04bb0047c08e4011f01930047c1b84011f04550047c04ec011f014d0047c051c011f04f30047c13d4011f05210047c1c64011f03e10047c03cc0e49006381fd8018e078e03fe8001c1f34000703dd0001c1e0c000706950001c104c000703610001c0dac000704030001c099c000703430001c0cb4000702650001c0bec000700030031c1dbc00c705430031c005c00c706ad0031c1ddc00c700630047c1024011f02af0047c0a3c011f04390047c18e4011f00b30047c10b4011f04210047c1064011f04470047c023c0123061f0048c17bc012300c70048c149c012305f70048c0fa40123009100e6c0b3c039b) (ReplayFast.packedGroup 2 0x47c104c011f03610047c0dac011f02670047c0d0c011f02650047c0bec011f04150047c111c011f04190047c1084011f042d0047c10e4011f02db0047c0ed4011f02df0047c0dc4011f07830047c0df4011f06e70047c0f74011f06730047c1edc011f06950047c1094011f))))
def a4 : List (Nat × Nat) := [(1,0x1e00e406002dc100020), (49,0x2bf024009e00f), (71,0x2bf83c01c80c005f02ec15e08e04001b80c205e02800e005a020), (94,0x1a507f83d41c80ae048818009002e), (104,0x34a0ff07202dc13c091030012008203f), (178,0x6941800ae04001b80a805002780f806002c014008003e00e), (187,0x3a11c0cb4c0e406002000dc06402f00f806002f014808003e00e), (229,0x3c01800ae04f02000dc03e016808003c00e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad8201802b6050e00ad8202802b6015a01fd830f807f6086601fd82e7807f609ce057e80fdc0d8403f7036b00fdc109403f7041d00fdc099c03f7034300fdc099403f702fb00fdc078c03f700b100fdc09b403f7044d00fdc112c03f7066703194078e070e02728053c0f74014f04130053c0944014f01e30053c090c014f00a700fdc0a4403f700b103864029e04a200a780f18029e048600a782098029e07ba00a780018029e03da00a7821c8029e05b600a783db8029e0f9a00a783898029e0bb600a783988029e0d9a00a78053807ee016201fb8139807ee0e7a01fb808580e1a0327041300c9c0f740327000300c9c023c032701ed00c9c10e4032702db00c9c0ed4032702df00c9c0b740327043d00c9c02440327078300c9c09140327067300c9c1edc0327026700c9c0d0c0327037d00c9c09940327003900c9c113c032701fb00c9c075c0327024f00c9c0e5c032701930369407ee07ba01fb83db807ee0d2a01fb8209807ee06d601fb81b0807ee028201fb80a3807ee0ece01fb820c807ee084201fb8202807ee010e01fb8058807ee0a4201fb82db809b203db036100f6c0dac03db040300f6c099c03db034300f6c099403db02fb00f6c10b403db043100f6c108403db00b100f6c1064089501d7834a8075e027601d780938075e082601d781d38075e0b8201d782bf8075e0b96057c80c9c0f74032707cd00c9c000c0327025100c9c075c0327024300c9c104c0327026700c9c09940327003500c9c1edc0327024f00c9c1f7c032700b1038b4023e0122008f81ee8023e0826008f83c18023e048a008f83398023e0f6e008f834a8023e04ca008f832e8023e0326008f8047807b6060201ed8181807b60c6201ed813c807b605a201ed8276807b6021601ed80a6807b609fa01ed802b804e2011f04130047c099c011f03430047c1e0c011f037d0047c0914011f06730047c0244011f065d0047c064c011f01e30047c14e4011f03dd0047c1edc011f03610047c0dac011f04030047c10a4011f04350047c0ff4011f043d0047c023c03db027b00f6c103c03db041100f6c0a8c03db03b500f6c0ddc03db02db00f6c0a7403db043900f6c02cc03db042d00f6c05040cf5008f82098023e06c2008f81b58023e0806008f82148023e086a008f81fe8023e04ce008f81a18023e0f06008f81be8023e048a008f83398023e0122008f832e8023e0326008f80f18023e0a72008f81218023e065a008f81cf8023e07ba008f83db8023e0006008f83e68023e0d2a008f81328023e0e26008f83988023e0272008f80538023e0166008f802a8023e00ae008f816f8023e011e01ed83a8807b607fe01ed8085813f2014f03dd0053c099c014f03430053c0994014f02fb0053c0dac014f061d0053c18cc014f061f0053c1324014f04470053c10b4014f04050053c029c03db041500f6c10e403db008700f6c0fec03db02db00f6c176c03db062900f6c044c03db00df00f6c039403db04f300f6c13d403db04f100f6c148403db073300f6c0be40a0501e381ee8078e0f6e01e380018078e0f9a01e3834a8078e082601e381b08078e06d601e382018078e07e201e380e98078e04d601e3821c8078e07e601e381fa8078e05b601e381828078e076a01e3816f8078e081e01e383898078e0bb201e3830f8078e080a01e38054810ba0327041300c9c1e0c0327065d00c9c0244032703dd00c9c09140327067300c9c1edc0327000300c9c1f340327069500c9c075c0327024300c9c064c03c7030100f1c0c0c03c7027900f1c1c3403c702d100f1c13b403c705b700f1c021c03c7011102904064e0826019381338064e0686019383c18064e06fa019381968064e073e019381228064e0dce019381b08064e0476019382588064e03060193825d8064e07ba019383e68064e0006019383398064e01220193832e8064e03ae019380c98078e0f6e01e3834a8078e06d601e382018078e085201e3821a8078e07fa01e3821e8078e03c601ed815d807b604f601ed8208807b6010e01ed82db807b60dc201ed8290807b6028e013a80f1c104c03c7026700f1c099403c7003900f1c0d8403c7036b00f1c100c03c7042900f1c10d403c703fd00f1c10f403c7044f00f1c0d0c03c7078300f1c0df403c7032d00f1c0e7c03c7024500f1c1b9c03c7023b00f1c12c403c7018300f1c12ec03c703dd00f1c1f3403c7000300f1c19cc03c7009100f1c197403c701d700f1c064c03c7036d00f1c094c03c7053900f1c1edc03c7069500f1c1c4c03c7013b00f1c048c03c7012700f1c1b8403c7045300f1c0e1403c702df00f1c15fc03c7008700f1c086c03c7008f00f1c15f403c7067d01ff4075e0f6e01d782098075e06c201d781b58075e080601d781f88075e04d601d781fa8075e060a01d780e98075e087201d7816d8075e076a01d7816f8075e081e01d7838981d7203a7043100e9c02a4085500918209802460f0600918122802460ce600918001802460f9a009181ee8024604ce009181a18024604ca0091817d8024606c2009181b580246084a0091820e8024608920091820b802460456009183508024600c60091820a80246088e0091820c8024608420091820280246015200918043802460782009182268023e0826008f81b08023e06d6008f81338023e0686008f81328023e05f6008f820a8023e088e008f820c8023e0842008f82168023e0872008f816d8023e076a008f816f8023e074e008f81b88023e0f06008f81be8023e0dce008f81ee8023e0ce6008f83db8023e0006008f82128023e083a008f82248023e0cba008f829c8023e081e008f82ed8023e011e00918319802460836009180ca80246033a009180cc802460166009180a6802460e52009180488074e0afe01d382d48074e041a01d3829b8123a039b0175029a402ce074e00b3834a802ce027200b382e7802ce023600b382bf802ce0436057c8048c0ed4012302df0048c0e9c012303710048c13d4012307290048c09340123057f0048c08340785) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f80018023e0f9a008f81ee8023e0f06008f834a8023e0826008f83398023e011e0091807680246077e00918139802460cba0091805881f8a011f03dd0047c104c011f07830047c0914011f06730047c1edc011f02670047c0d0c011f037d0047c000c011f06950047c0994011f02fb0047c0244011f008f0053c07b4014f04390053c0b6c014f03b50053c0b7c014f03a70053c064c014f00a70054c103c015301fb0054c0504015300ad0054c02a403fb00b100fec0a2403fb044b00fec139c03fb063300fec173c0afd00ad8209802b603da00ad821c802b605b600ad81da802b605be00ad81d3802b6048a00ad8339802b60f6e00ad8133802b6068600ad81be802b60d2a00ad81b0802b606d6) (ReplayFast.packedGroup 2 0x29e082600a781228029e0f0600a781ee8029e0f7200a781d08029e0cee00a7834a8029e0bfe00a783758029e0d5a00a781328029e014e00a98057802a6010e00a98158802a604e200a98054802b6056600ad8389804ea0153006f0054c01c4015305210054c02fc09e100a7834a8029e04e600a782d980a9a0123001b00814023e048a))))
def a5 : List (Nat × Nat) := [(71,0xf0072030015e080037013c07e020), (72,0x56a057024009e00f), (83,0x7803381800b605702000dc05001f80b404000e), (89,0x1c0c2e010107f83c01c80800370140060029), (230,0x3fc1fa0be05d82a813e09d), (233,0xcbc62105d02d808203f), (235,0x7030b803fc1e00ee072037817c080037014006002d), (241,0x1a508802d812005001b00c004000e), (246,0xcbc1a505b027808203f), (253,0xd2844016c09e048014008203f01800b004000e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1983c1800660d2a001982098006606c2001981b58006608060019821480066086a00198133800660686001981968006604ca0019817d8006606fa0019800c8024e0daa009380e78024e08fe009380e38024e04d6009381fa8024e060a009381fe8024e012600a781258029e01d600a783b98029e06fe00a783038029e081e00a781498029e087200a783608029e085a00a782108029e083200a782238029e0cc200a780608029e0f4e00a7803d8029e00fe061e8049c104c012702650049c1e0c012703610049c099c012703430049c0df4012700190049c1b540127047f0049c09ac012703f50049c0c5c012703050049c073c0127008f0049c000c012703dd0049c1a54012702fb0049c024c014f007b0053c01fc014f06cf0053c187c014f04470053c112c014f042d0053c1014014f04150053c10e4014f03fb0053c0b6c014f03ab0053c166c014f002f0053c03840c51009382098024e04ca009383c18024e06c2009381338024e0686009381be8024e00320093836a8024e08fe009381358024e07ea0093818b8024e07e6009380e38024e039e009380478024e0006009383e68024e0d2a009381968024e012600a78053802ae0f6a00ab8088802ae018200ab8072802ae028e00ab809d802ae027200ab80558064e072e019381bf8064e07ae019383b98064e0c4a019380ef8064e0c7607c48055c104c015703610055c0dac015704030055c10a4015704350055c0c14015703fd0055c1a54015702670055c0d0c015702650055c0bec015700ab00c9c03fc032702db00c9c10e40327042d00c9c10840327061f00c9c1064032705d900c9c111c032702df0330403fe076a00ff82ee8103a015703050055c104c015702830055c0ddc01fd00a782098029e06c200a781b58029e080600a782148029e086a00a781fa8029e060a00a781fe8029e04ce00a781a18029e04ca00a7817d8029e0f6600a780458029e018200a7816f8029e076a00a7816d8029e087200a782168029e084200a7820c8029e088e00a783308112a012704130049c1e0c012703610049c099c012703430049c0df4012700190049c1b540127047f0049c09ac012703f50049c0fcc012701c70049c073c0127008f0049c000c012707cd0049c1a54012702650049c0bec0127006f0049c0ed4012702df0049c022c012707b50049c051c012705d90049c18cc012704470049c112c012704150049c0fec0755008b82098022e0f66008b80a381d7200df02670037c0d0c00df02650037c0bec00df036b0037c0d8400df02db0037c1c3c00df04390037c112c00df042d0037c1084083100198047800660006001983e68006607ba001983c1800660d2a001982098006604ce001981a18006604ca0019817d8006606c2001981b580066084a0019820e8006608920019820b800660f6e0019800c801be0d3e006f8378801be01da006f81df801be07fe006f8200801be04e6006f832e801be0fc6006f8350801be0b36006f8017801be0182006f81ef801be02f200528017c13e4005f05010017c008c005f00270017c0e0c005f002f03924014e07ba005382918014e0a4e0053804580f82003303dd000cc1edc00330413000cc099c00330343000cc1e0c0033037d000cc023c00330003000cc1f3400330695000cc029c00330093000cc01bc003300190029c0e5c00a700ab0029c014c032703e700c9c0ffc0327027900c9c09b40327027d00c9c0dbc0327022100c9c09d4032701c70056c135c015b04a90056c0844015b01f701b6402ae0c6600ab83d181ec2015303dd0054c1edc015304130054c09cc015304050054c014c0c3d001981ee800660f6e0019800c802a600a600a9813c802a604da00a9813d802a6029200a9808381cea00df03dd0037c1edc00df07830037c1a5400df04130037c099c00df03430037c099400df02fb0037c0dac00df03610037c1d6c00df05930037c0afc00df027f0037c0ffc00df02790037c09b400df04150037c111c00df04190037c108400df042d0037c10e400df02db0037c166c00df02d70037c09d400df01c70037c139c00df027b0037c1c4c00df05dd0037c04ec00df00e50037c01bc0a45009380538024e07ba009383db8024e0826009381338024e0686009383c18024e06fa009380478024e0f9a0093834a8024e06c2009381b58024e0806009382148024e086a009381d08024e0cba009380e78024e012600a9800c802a600a600a9839c802a607ce00a9813c802a604f600a9813e802a607fa00a98389802a60ea200a982e5802a605be00a982e7809fa003303dd000cc1edc00330413000cc00640c39009381ee8024e0f6e0093815f8024e012603fe8053c0f74014f07b70053c104c014f02670053c0d0c014f07830053c0df4014f008f0053c1f34014f06950053c0994014f02fb0053c0d84014f036b0053c1094014f041d0053c1124014f04170053c1a84014f00630053c1f7c014f03710053c1054014f04470053c1134014f04190053c1974014f01cf0053c1084014f042d0053c10e4014f02db0053c0ed4014f02df0053c103c014f03a70053c176c014f00930053c18cc014f07430053c0f9c014f07470053c15f4014f05cb02bf4024e0826009381b08024e06d6009381338024e0686009381328024e05f60093820a8024e088e0093820c8024e0842009382168024e08720093816d8024e076a0093816f8024e074e009381ee8024e0f060093834a8024e084a0093820e8024e08920093811d8024e0b26009380eb8024e0afe009380a38024e0b96009382918024e0a4e009382be8024e012603e08047c000c011f07cd0047c0f74011f07830047c1a54011f04130047c099c011f03430047c0994011f02fb0047c0d84011f036b0047c1094011f041d0047c1124011f04170047c0914011f008f0053c17fc014f06ad0053c1ee4014f03a10053c1bac014f06770053c0efc014f00910053c029c015304630054c02bc015300ab0054c09cc015302b90054c1014015303b30054c178c0c3d) (ReplayFast.packedGroup 3 0x2db0049c10e40127042d0049c1084012704230049c187c012704190049c111c0ef9001f834a8007e0272001f809d8007e0826001f81328007e062e001f81828007e0b2a001f81b58007e076a001f816f8007e081e001f82ec8007e0bb6001f82798007e09ea001f82648007e02a6001f80af8007e029e0524800ec104c003b0265000ec0d84003b03f1000ec09ac003b03f5000ec0c5c003b03dd000ec1ab4003b0695000ec0dac003b0403000ec0bec003b0595000ec1ecc003b008b000ec031c003b0147000ec0b7c003b013b000ec0ed4003b0123000ec01ac003b02db000ec10e4003b042d000ec10c4003b0423000ec0074003f001f0049c14fc06e500198047800660006001983e68006607ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d8048800760742001d81ed800760cee001d80e48007607e2001d81358007607e6001d81fa80076062e001d800e8007e0f6a001f80888007e028e001f809d8007e0272001f80498007e076a001f800f8029e05be00a781eb8029e0bb200a783128029e07b200a780ef81f12012702670049c0d0c012702650049c0bec0127036b0049c0d840127) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d83e6800760f06001d834a800760826001d8133800760686001d81328007605f6001d81b08007606d6001d821280076083a001d822480076082e001d8196800760eee) (ReplayFast.packedGroup 0 0x7607ba001d800c800760d5a001d8047800760006))))))
def a6 : List (Nat × Nat) := [(12,0x7803901800af04001b809e020), (14,0xf0072030010006e028013c04000f), (23,0xd6255408f01780a803e01b808003e00e), (41,0xb5057f0a0030015808001f00dc060020), (55,0x6b00d2833813c00f), (69,0x7030d903c01800ba05b02000dc05001f00c005a020), (71,0x780390180080037013c07e020), (73,0x6b00d2839019c0c005f82b813e08003700c0058020), (84,0x78030016c09004001b80a003e01b00b004000e), (86,0x10007f83e41dc0e406f02f81760a2), (127,0x1ac42c014e07002000dc054028013c04000e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc10046c0c5c011b06610046c17ec05bd0053820a8014e07f6005381ee8014e0d2a005381ff8014e00c6005381898014e0112005381db8014e017e05268026c0074009b04130026c000c009b06950026c0064009b012b0026c04b4009b03850026c096c009b07cd0026c0f74009b07830026c0d84009b036b0026c100c009b04290026c10d4009b05950026c115c009b02670026c0d0c009b032d0026c0994009b02fb0026c01ec009b05910026c0b7c009b03b50026c0b6c009b04390026c10b4009b04210026c1064009b04470026c1614009b03e30026c0ff4009b00c10026c013400a706d50029c073c00a707cf0029c01bc0cc1004d81ee801360d2a004d803d801360826004d81338013604ca004d801a801360032004d806e801360f9a004d83cb80b9a003b0413000ec000c003b0695000ec0064003b012b000ec04b4003b0385000ec0374003b025b000ec1f34003b03dd000ec1e0c003b0361000ec0dac003b0403000ec10a4003b0435000ec1654003b0457000ec099c003b0343000ec0994003b02fb000ec0914003b00b1000ec19cc003b07b7000ec0074009b001f0026c111c009b044b0026c1054009b05850026c0e84009b065d0026c1e5c009b03ff0026c0ff4009b00370026c10f4009b05fb0026c113c009b02df0026c1044009b074f0026c0ed4009b067f0026c1e14009b05cb02bf4007e0d2a001f82098007e0b2a001f822b8007e06d6001f81b08007e04ce001f81328007e0832001f83198007e0842001f801b8007e085a001f82fd8007e0872001f816f8007e076a02da800ec1a54003b0019000ec0374003b07cd000ec104c003b0267000ec0994003b0035000ec1e5c0f9d00198001800660f9a001981ee800660f060019834a800660826001981b080066011e0019800c800760d5a001d800e8007e01da001f800f80136009a00538029802360126008d806780236011a00a98060802a6018e00a9804d802a6014e00a98323802a60bce00a981f9802a60b7a00a981eb802a6072e05c28053c0dac014f03610053c108c014f02b10053c0ebc014f02a70053c10b4014f03fb0053c10e4014f02db0053c166c005d009b81338026e0686009b81328026e05f6009b83198026e0c62009b830f8026e088e009b82168026e080a009b820a8026e0872009b81fd8026e05b6009b82cd800ba011b04130046c0f74011b06ad0046c1a54011b00ed0046c014c011b00eb0046c1e0c011b05270046c023401370237004dc17f4013705e7004dc15ec013705bd004dc0f940bd9008d81ee802360d5a008d8293802360826008d834a8023601da008d80298023601d6008d83c18023604ce008d81a18023604ca008d817d802360c66008d830f802360ee2008d822380236080a008d81cb802360b86008d82b780236011a009b810e8026e044202d8804cc0d84013303f1004cc1ed40133026b01fa4024e0826009380018024e011e0093800c8024e07ba009383568024e0d2a0093800e8024e01da0093800f8024e009a009380298024e0f9a009383c18024e06c2009381d08024e0cee0093802a8024e0126009981f880266076a00998135802660b7e03f28029c187400a702730029c179c04e1004d800f801360d2a004d800e8013601da004d80748013601d6004d81258013607ba004d800c801360d5a004d82ff80136011e004d8001801360f9a004d83c1801360826004d8133801360686004d81968013606d6004d81b08013604ca004d811d80136006a004d825880136009a005380298026600aa009980e5802660ee2009981cb8026606fe009982e1802660aa20099810e80266030a009982b680266018e0099804c8026e05b6009b821c8026e085a009b82118026e0b4e0576804cc051c013300c7004cc030401330695004cc0ed4013302df004cc0e9c013305a5004cc15fc013302b1004cc1b0c0133059b027c401560742005580e4819da00a703dd0029c1ab400a700030029c1e0c00a706950029c104c00a703610029c0fc400a707b30029c09ac00a700c70029c0fcc00a700bd0029c169c0aed004d811d8013607ba004d8356801360826004d8133801360686004d81328013605f6004d81b08013606d6004d821280136083a004d82248013607fe004d81398013604e2004d83548014a003f0695000fc0074003f00e9000fc03ac003f03dd000fc0064003f06ad000fc17fc003f008f000fc000c003f07cd000fc1e0c003f0413000fc099c003f0343000fc0994003f02fb000fc0d84003f036b000fc1094003f041d000fc1124003f0417000fc0cb4003f0777000fc0244003f03a1000fc0f6c003f0677000fc0724003f03f1000fc09ac003f03f3000fc02f4003f06ff000fc0f5c0b85001d81ee800760032001d835680076011e001d8001800760f9a001d834a800760826001d81b58007606c2001d813280076003a001f800f801360132004d804d80136019e004d805380136009a0055806080156018e005580a380156027200558027801560a2600558211801560562005581d780156054e005582168015607f60055821c8015605b6005582cd800ba009b03dd0026c1ab4009b06950026c104c009b02650026c149c009b05fd0026c0154009b004d0054c04e40153014502894029e0c620164804dc0f74013706ad004dc000c013707cd004dc1e0c01370695004dc104c01370595004dc0d84013703a1004dc19dc013701c9004dc024c013703f1004dc0ed40137026b004dc0b7c013703f3004dc0fd4013707b5004dc051c013705d9004dc163c0ec50099800f8026607ba009983568026608260099804d8026601520099830e802660bce0270800fc0f74003f06ad000fc1e0c003f0695000fc104c003f0267000fc0d0c003f032d000fc0994003f02fb000fc0dac003f0361000fc1d6c003f0593000fc161c003f0099000fc108c003f0427000fc0ac4003f02a7000fc10b4003f0419000fc10e4003f0447000fc0b6c003f07af000fc0394003f0147000fc03fc003f0397000fc0dfc0ec1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7815b8001e07da000781968001e048a000780438001e0162000780e98001e03da000783398001e0fbe0007829c8001e0cba000781cf8001e0a9a000781ff8001e0dce000782dc8001e0312000780c38001e0306000780eb8001e0976000780a08001e028e000782908001e0142000780368001e0146000781dc8001e088a000782778001e059e000781188001e02ea0007800380076041a001d810d800760f22001d8253800760586001d826c800760aca001d826f8007606960478800cc1f3400330695000cc104c00330595000cc115c0033036b000cc0d8400330267000cc099400330019000ec18e4003b001d0026c1fa4009b04230026c109c009b023b0026c10b4009b07a90026c10e4009b00370026c0b6c009b05fb0026c0b7c0769001d834a800760032001d8096800760256001d812d8007607ba001d83c1800760826001d82ca8007606c2001d813280076009a001d800e8014e00fe005383db8014e0aea0053836a8014e062e0053823f8014e04d603f4800ec104c003b0361000ec0dac003b0403000ec10a4003b0435000ec099c003b0343000ec0994003b02fb000ec0064003b004d000ec007c003b0447000ec1614003b03fd000ec1054003b03fb000ec007400a700030029c1a5400a7012b0029c04b400a703850029c037400a7025b0029c1e0c00a705950029c115c00a700530046c1b54011b01cf0046c11fc011b01c70046c112c011b026b0046c0264011b03ab0046c0fd4011b) (ReplayFast.packedGroup 2 0x1e0826000781b08001e04ce000781a18001e0476000782588001e07ba0007834a8001e00f6000783c18001e06fa000781328001e05f6000781b58001e0f9a0007800c8001e08120007821c8001e085a000782108001e0832000782238001e0806000782148001e086a000782058001e076a0007816f8001e0006))))
def a7 : List (Nat × Nat) := [(3,0xf0072030015e08003700fc05a020), (12,0x1e00e4060020009e020), (15,0xba20f007201bc09e02c), (42,0x1a507f82ec13e091), (77,0x34a11e05b013c07c02c014008003e00e), (83,0x34a11e05b02b809e03e017008003e00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15835180056002a005381258014e025e005383b98014e06fe005381658014e0702005380788014e0586005380b48014e0966005381148014e02d60053828a8014e00c203f6800ac104c002b0783000ac0d84002b0267000ac0d0c002b037d000ac0034002b06d5000ac11fc002b026b000ac0fd4002b03f3000ac0994002b0035000ac1f34002b0019000ac1024002b0439000ac0f74002b01c7000ac1a8c002b0007000ac1f44002b01cf000ac1f3c002b0695000ac01ec002b0003000ac0adc002b036b000ac10b4002b0421000ac0bec002b0419000ac111c002b001d000ac1ebc002b0161000ac051c002b00c9000ac0314002b0111000ac08ec002b0403000ac10a4002b0435000ac102c002b03b5000ac0b7c002b03a7000ac0b84002b02c9000ac1654002b0457000ac0cb4002b004d000ac0b2c002b0397000ac0dfc002b03d7000ac1dcc002b0625000ac077c002b07d3000ac0b1c002b0129000ac04dc002b0319000ac0464002b0541000ac1f54002b05a3000ac0ca4002b0327000ac134c002b0515000ac147c002b0507000ac08a4002b00150029c093400a702330029c125c0889004d81da8013605be004d81d380136004e004d82d180136005a004d808280136020207248016c13d4005b073502794009e0bf2002783928009e020a0027827a8009e09e60027807d8009e01e603b88006c104c001b03dd0006c1a54001b007b0006c000c001b07cd0006c0064001b02b70006c0d84001b036b0006c1024001b04390006c10b4001b04210006c099c001b03430006c0994001b02fb0006c1064001b04470006c0074001b07af0006c0584001b00c50006c0304001b01570006c001c001b00350006c1e0c001b037d0006c1654001b04030006c10a4001b04350006c102c001b03b50006c0b7c001b03a70006c1164001b06e30006c0fb4001b03fb0006c0b24001b04570006c0cb4001b03ff0006c009c001b024b0006c1a64001b06d90006c16e4001b01330006c04bc001b03970006c1974001b07e30006c1fc4001b002f0006c0034005b047f0016c071c005b026b0016c1a8c005b03f30016c0f5c005b05790016c0134005b05150016c07bc005b03290016c1264005b05410016c0c740ae1002782098009e0006002783e68009e00320027815b8009e06c2002781b58009e08120027821c8009e085a002782108009e04ce002781a18009e04ca0027817d8009e0832002782238009e0f5e002783cb81e8a003b0007000ec104c003b0267000ec0994003b0035000ec1f34003b0019000ec1024003b0439000ec0fb4003b0003000ec0f74003b0783000ec1a54003b0245000ec07b4003b0673000ec1974003b03ff000ec16e40f2d000782098001e06c2000781338001e06860007811d8001e0962000781ee8001e0d2a0007803d8001e04ca0007801a8001e0f06000781be8001e05f6000781b58001e0f9a0007800c8001e08120007821c8001e085a000782108001e0832000782238001e0806000782148001e086a000782058001e076a0007816f8001e07da000781fd8001e00060007815b8001e065a00078003800760f5e001d806280076003a002783b78009e0daa002782998009e039e0027823f8009e038e002782258009e04d60027815e8009e0d46002780458009e0496002783b98009e06fe002781658009e0702002780788009e0586002780b48009e0966002781148009e067e002780b58009e0792002782228009e06ce002781fb8009e06760027819b8009e0056002780bd8009e00c20027825f8009e08be002782518009e09720027828a8009e049a002780ea8009e08e60027812c8132a003b0413000ec0f74003b0695000ec01ec003b0003000ec1f34003b0019000ec0adc003b0361000ec0dac003b0409000ec10e4003b042d000ec1084003b0267000ec0d0c003b0265000ec0bec003b0419000ec111c003b0007000ec1ebc003b0161000ec051c003b00bf000ec0304003b0035000ec1e0c003b037d000ec0fb4003b03fb000ec100c003b0429000ec10d4003b040b000ec0b24003b0425000ec1074003b0449000ec105c003b03ff000ec14f4003b02c7000ec0074004f024b0013c1b64004f05b90013c0e5c004f065d0013c1f8c004f06a10013c00bc004f000d0013c11fc004f01c70013c09ac004f02bd0013c1a8c004f03f30013c0f5c004f05790013c13ec004f004d0013c07bc004f04990013c0784004f01e90013c1034004f04430013c009c005b00010016c13fc005b002d01c1401360826004d81b08013606d6004d8201801360852004d821a801360816004d8164801360d2a004d816780136071a004d8093801360c5a004d80f3801360882004d80f581262001b07cd0006c104c001b03610006c0dac001b04030006c10a4001b04350006c0064001b040b0006c0b24001b03ed0006c0fec001b00030006c0adc001b03dd0006c1a54001b007b0006c1024001b04390006c10b4001b04210006c099c001b03430006c0994001b02fb0006c1064001b04470006c1ebc001b00c10006c00bc001b07830006c16e4001b03970006c0584001b00c50006c02fc001b032d0006c0134001b03f30006c09ac001b03f10006c139c001b02cf0006c028c001b01270006c18b4001b07250006c1104001b00270006c084c001b04ff0006c08cc001b06bd0006c0764001b03f70006c003400a702f1028a40136072e004d8133801360686004d81b08013604ca004d81eb801360af2004d833c8013609ae004d82548013609f6004d81c6801360b5a004d81008013603fe004d811381952003b07cd000ec0064003b03ed000ec0ffc003b0413000ec0f74003b0695000ec01ec003b0003000ec0adc003b0361000ec0dac003b0409000ec10e4003b042d000ec1084003b0267000ec0d0c003b0265000ec0bec003b0419000ec111c003b0007000ec1ebc003b0147000ec1e0c003b037d000ec100c003b0429000ec10d4003b040b000ec0ed4003b02df000ec1e8c003b075f000ec0e8403ad) (ReplayFast.packedGroup 3 0x15810980056035e001581188005606da001581cd80056094e001582428005606a6001581a4800560f32049c8006c0e84001b06950006c104c001b020d0006c172c001b01cd0006c1364001b02cd0006c0f24001b03590006c046c001b03790006c0cf4001b04890006c19540585000782098001e04ce000781a18001e0f06000781be8001e04ca0007817d8001e06c2000781b58001e0f9a0007800c8001e08120007821c8001e085a000782108001e0832000782238001e07da000781fd8001e00060007815b8001e07ba0007834a8001e065a0007811d8001e006a0007803d8001e09620007800380036003a000d83d780036018a000d8006800560ede0015836a800560a66001580e3800560fa2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd81a180036065a000d81ee800360812000d821c8003603da000d81d0800360a9a000d81b08003606d6000d82018003603a6000d829c80036056e000d80448003604ca000d817d80036085a000d8210800360832000d82238003604d2000d813580036010a000d800680056059e00158243800560f36001580528005609b2001581dc800560422) (ReplayFast.packedGroup 0 0x360f3a000d816580036048a000d82098003604ce))))
def a8 : List (Nat × Nat) := [(3,0x3c01c80c0057820005a020), (6,0xd985e01fe0f007703901c00ce06002d81540a8053823811008002700fc07a029), (19,0xd625a60b002000fa06102a014004001f), (22,0xd625a60b002000f206102f01500a0020), (38,0x1ac4b4c16007a82000ea06102a014004001f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76f000ec1b54003b0533000ec073c003b047f000ec112c003b026b000ec0fcc003b03f5000ec0134003b02cb000ec0e5c003b037f000ec0f5c003b0773000ec1894003b01df000ec0b0c003b011d000ec04dc003b0259000ec0c84003b07ef000ec1154003b05bb000ec0d3c003b0191000ec0824003b0451000ec12e4003b04db000ec1374003b031f000ec1244003b047d000ec0cac003b0345023a40016001a00058209800160d2a000581ee800160f9a0005800c8001608120005821c80016085a00058003800160c3e0005803f8001600060005815b8001606c2000581b580016084200058133800160686000581328001605f60005820c80016088e00058004800160f5e000580a38001601860005805f8001601120005814f8001606ee000583c18001606fa000581f680016065a000581ff800160f46000583338001607420005832e80016039e000581cf800160a9a000583cf800160dce0005816180016032a0005825d80016046a000583ce800160e6e0005800e8001607e2000581358001607e60005801180016071a00058166800160cf20005808d80016042a000582968001609b200058002800ae06b2002b8221800ae0912002b819e81952004700210011c12a4004702010011c07fc0ca90021810280086040e06548006c104c001b06950006c0f74001b07cd0006c0064001b04090006c10e4001b042d0006c001c001b061f0006c01fc001b00030006c0adc001b03610006c0dac001b04210006c099c001b03430006c0994001b02fb0006c1064001b04470006c0024001b07af0006c0304001b00890006c0a7c001b07830006c0df4001b04030006c10a4001b04350006c102c001b02c90006c0cb4001b000d0010c092c004300230010c1dbc004306d50010c14cc004305470010c073c004301c70010c0dfc0043044b0010c0af4004302cb0010c0e040043016d0010c12cc004302270010c0ce4004304430010c00840057045b0015c0424005700f30015c13dc0057003103924008e001a002381258008e08260023834a8008e07ba002383e68008e0032002382048008e0872002382168008e000e0023830f8008e00fe002380018008e056e002381b08008e06d6002382108008e04ce002381a18008e04ca0023817d8008e0832002382238008e0012002383d78008e028e002380618008e02ae002380448008e053e002381bb8008e0f06002381be8008e0b2a002382018008e08520023821a8008e0816002381da8008e05be002381d38008e08b2002381648008e07da002382128008e083a002382248008e082e002381ff8008e0d320023836c8008e0b72002381cb8008e0cba002383f18008e0d42002380208008e08fe002380e38008e04d60023815e8008e07e6002381fa8008e07ae002380058008e04c2002380f78008e0b460023824c8008e0236002380f08008e0ae2002380a881032001700c10005c0fb4001703fb0005c0b3c0017038d0005c0274001701e70005c0f2c001704990005c11140017024d0005c00ac0017045f0005c13fc0017000b0011c008c0705004181cb80106082600418133801060686004181b080106002a004181f98010604d6004181f88010609ce0041816780106008200538110802b2008304130020c0d840083026b0020c0fc4008304090020c10e40083042d0020c1b8c0083036b0020c100c008304290020c10d40083040b0020c0ed4008302df0020c0adc008306950020c1654008304570020c0b340083011b0020c04f40083011f0020c11540083034f0020c0844008303a30020c1224008304510020c13640083039b0020c010400a7078f0029c0d1c00a7052d0029c089c0ca9001581cb8005604ce001581a18005606c2001581eb800560cf20015825480056071a001580fc800560402001581cd8005603d604988006c104c001b06950006c0f74001b07cd0006c0064001b04090006c10e4001b042d0006c001c001b061f0006c01fc001b00030006c0adc001b03610006c0dac001b04210006c099c001b03430006c0994001b02fb0006c1064001b04470006c0024001b07af0006c051c001b07830006c0df4001b04030006c10a4001b04350006c102c001b03b50006c0b7c001b00b30006c0f9c001b05cf0006c0b34001b02cf0006c16ec001b026b0006c11fc001b07870006c19cc0f4500098001800260f9a0009800c80026056e000981ee800260826000982048002608720009821680026000e0009830f8002601120009834a8002600fe0009814f8002606ee00098133800260686000983c18002606fa000981b08002606d6000982018002608520009821a800260816000981da8002605be000981f680026065a000981228002603a6000980f6800260ce60009829c80026031e000981d0800260cba000981cf800260a9a000981ff800260976000982dc80026046a0009839b80026002a0009805980026003a0009816180026023a0009800480036026e000d829680036036e000d80aa80036001a0053806181482003b079d000ec104c003b0267000ec0d0c003b032d000ec0e84003b054d000ec14e4003b001d0029c121c00a7079b0029c136400a702110029c084c00a7036d0029c0e6c00a703530029c07940f15001d81d0800760826001d8106800760b96001d80e68007609b2001d81e48007606b2001d819e8007609120654800ac1f34002b0019000ac001c002b029f000ac104c002b0267000ac0914002b0343000ac1e0c002b037d000ac0cb4002b03dd000ac000c002b0409000ac10e4002b01ed000ac0e7c002b0361000ac0dac002b0403000ac074c002b018f000ac12f4002b0199000ac0ddc002b0673000ac0e84002b054d000ac12ec002b0737000ac1974002b02b7000ac10b4002b061f000ac0224002b0695000ac01fc002b0265000ac0bec002b0421000ac1064002b0447000ac056c002b0147000ac1484002b000d000ac0fcc002b03f5000ac14dc002b048f000ac0f14002b020d000ac05d4002b02cf000ac02940889) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b80cd800ae096a002b819a800ae06ce002b8197800ae0666002b832a800ae0912002b81a7800ae06a2002b823b800ae042604d88011c1e74004707370011c19540047035302444007603c2001d82b88007602a2040c8002c0034000b04130002c1a54000b03dd0002c1f34000b00190002c1024000b04390002c10b4000b00070002c187c000b007f0002c000c000b02b70002c0d84000b036b0002c1084000b02670002c0d0c000b02650002c0bec000b04190002c111c000b00090002c1ebc000b01470002c0444000b029f0002c0ddc000b07830002c0df4000b06e30002c100c000b04290002c10d4000b040b0002c0ed4000b02df0002c0b24000b05950002c115c000b032d0002c0014003b) (ReplayFast.packedGroup 2 0x5701eb0015c07c4005704410015c1114005700a503164008e0442002382098008e06c2002381338008e0686002381be8008e002a002381f98008e04d6002381f88008e031e002381cb8008e06ee002381968008e03ea00238011800ae0976002b8256800ae033a))))
def a9 : List (Nat × Nat) := [(2,0x3c01c80c005782000a0020), (4,0x3c01c80c0057820007e020), (5,0x5a60a084001f80f507203841bc0d0067032416804e02080f8076037010007c02200e), (6,0x3c01c80c005782000dc020), (10,0x1a507f83d41dc0e4070834019a0be), (14,0x3b59ac42f00e106c83241000790340150082037), (16,0x4041f20f5072032418c088), (17,0x8083fc1e00e407083601a00ce066832417c0b605782b4142090), (21,0x35896982f80e106e833410007d036017c0a8041)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32d0018c0d0c0063037d0018c070c006303bd0018c1b9c0063039f0018c08ac006303750018c0994006302fb0018c1054006305850018c0fec006303ff0018c02040063007d0018c1b440063061f0018c112c0063042d0018c10e4006302db0018c0ed40063059b0018c0b7c0063040f0018c0e9c006305f50018c1cc4006306290018c044c0063062b0018c009c0063002d0018c15fc0063068502be4006604ce001981968006606c2001981cb80066044a001981c881a02000b04130002c099c000b032d0002c0d0c000b07830002c0df4000b00030002c070c000b03bd0002c1b9c000b039f0002c08ac000b07050002c19ac000b06950002c0d84000b036b0002c1094000b041d0002c0994000b02fb0002c0034000b0005000cc111c0033044d000cc106400330421000cc10b400330439000cc0b6c003303b5000cc0b7c0033040f000cc041c0033000b000cc1d0400330139000cc107c0033025502ab4002e029a000b83898002e060604f48002c104c000b02670002c0d0c000b07830002c000c000b000d0002c0cb4000b037d0002c070c000b03bd0002c1b9c000b039f0002c08ac000b07050002c19ac000b03610002c0dac000b04030002c10a4000b04350002c0994000b04150002c1614000b03ff0002c0ff4000b043d0002c0014001700350005c199c001706110005c042c001707410005c0b7c00170751020840016082600058133800160686000583c1800160006000580068001606fa000580e180016077a00058373800160e0a0005833580016000a000a8006c070c001b037d0006c0e5c001b022501e74002e0826000b81338002e0686000b81968002e073e000b81328002e05f6000b83198002e0896000b820a8002e07fe000b82c28002e0456000b834a8002e0c22000b83988002e0272000b801d8002e04aa05568002c104c000b07830002c000c000b066b0002c1054000b03ff0002c0fec000b02670002c0d0c000b037d0002c070c000b03bd0002c1b9c000b022b0002c1a54000b032d0002c0d84000b023b0002c15ac000b04b10002c0504000b05570002c09540271000383c18000e0d2a000382098000e06c2000381b58000e0806000382148000e086a000382ca8000e08ae000381338000e0686000381968000e04ca0003817d8000e07ba000383e68000e00060005800c8001607da000582058001608120005815b8001607f6000581da8001608720005816f80016085a00058210800160dc60005820c80016088e000580028002e0bfe000b83568002e0846000b831c8002e015e000b83d78002e018e000b80618002e018a000b80a38002e0016000d812580036001a00318018800f60eee003d81ed800f600aa003d815e800f6007e003d8044800f6007a0041828c8010605de004180328010607060041822a80106069e0041822880106022e00418172814b2007f02bd001fc02bc007f0413001fc0d84007f036b001fc1024007f0439001fc10b4007f0421001fc100c007f0429001fc10d4007f040b001fc0ed4007f02df001fc099c007f029b001fc1ea4007f06a3001fc0f54007f0009001fc016c007f0229028a400c60826003181ee800c60d5a003181b0800c606d600318210800c604ce003181a1800c604ca0031817d800c6083200318223800c6084600318057800c60f5e00318063800c60bce06a48011c099c004703430011c0cb4004703610011c0e84004703db02a6400360826000d81b08003606d6000d82118003607ba000d83568003607f6000d81328003607fe000d83b6800360712000d82e88187a001704130005c1b8c001706950005c1654001704570005c04ec001701390005c00240017061f0005c00f4001701170005c1464001704510005c0c940017034f022a400260d2a00098209800260b2a0009822b8002604ce000981968002606c20009813280026024600098035800260a7e05408003c0e240cf5000582098001604ce000581a18001604ca0005817d8001606c2000581b5800160f9a0005800c8001608120005821c80016085a00058210800160832000582238001607da000581fd8001600060005815b8001607ba000583c1800160d2a000581968001606fa0005800380016053e0005830f8001600fe00058044800160012000583d78001601860005800680016000a000b81258002e0266000b80058008e0ede002382998008e0a8e002381bf8008e0596002381c08008e01de002380788008e02da002383bd8008e0966002381138008e02ce002382968008e007e03f88005c1a540017000d0005c00140017012f0005c04cc0017024b0005c104c001703dd0005c1f34001700190005c1024001704390005c10b4001700070005c187c0017007f0005c000c001702b70005c0d840017036b0005c1084001702670005c0d0c001702650005c0bec001704190005c111c001700090005c1ebc001701610005c0304001701570005c0a7c001705950005c100c001704290005c10d40017040b0005c0ed4001702df0005c0e9c001704590005c1b8c001702e10005c0fb4001703fb0005c0b24001707830005c0ffc001706990005c1b64001705b90005c0e5c0017065d0005c1f8c001707f10005c00bc001700230005c11fc001701c70005c09ac001702bd0005c0fcc001703d70005c002c006307d50018c07bc0063001d024c4008e072e002382098008e04ce002381a18008e06fa002381328008e05f6002381b08008e06d6002382048008e0872002382168008e08420023820c8008e088e002382ca8008e0806002382148008e086a002382058008e076a0023816f8008e074e0023822c8008e056e002381648008e002a002381f98008e04d6002381f88008e09ce002381678008e005600238011800c609520031824c800c604ba05708011c0e5c004704130011c1654004703610011c0dac004704030011c10a4004704350011c102c004703b50011c0b7c004703a70011c1164004702b70011c0b24004702210011c0b340047001d0011c008c0941) (ReplayFast.packedGroup 3 0x53806c80e0a008303a70020c104c008300190020c19ac0083027b0020c099c008303430020c0994008302fb0020c0d840083036b0020c10940083041d0020c1124008304170020c1004008306950020c0efc0083032d0020c0df4008301c30020c0ef4008306e70020c0e7c0083022b0020c1654008304570020c087c008302230020c15fc0083063f0020c047c008301130020c11540083050f0020c0d3c008301910020c1144008304ad0020c03340083033101fc400f60d2a003d8209800f606c2003d81b5800f6084a003d8133800f6065a003d8319800f6083e003d81e9800f604aa05568018c1a54006304130018c1e0c006300030018c19ac006300190018c0efc006300050018c099c0063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53816f8014e074e0053800c8014e0cd60053813d8014e020e0053813c8014e04ca0053817d8014e06c2005381b58014e084a0053820e8014e08920053820b8014e0802005381ff8014e077a005383738014e0456005382bf8014e0d12005383948014e04fa005380868014e0226005383468014e06d2005382878014e0a16005383928014e05d6) (ReplayFast.packedGroup 0 0x14e04ce005381a18014e06fa005380e18014e079e0053833a8014e076a))))
def a10 : List (Nat × Nat) := [(1,0xf00720300100020), (2,0x1e00e405b82bc10006e028013c060020), (3,0x6222aa069422005001800bc040011), (4,0x70309703c00da03e01b80c005e02d), (5,0xd285c419c09004001b80c205e02800c004000e), (6,0x3fc1c80e106082dc15e0a2), (12,0x34a0ff07203841820af), (17,0x34a0ff05f027c12208e), (24,0x5a6078039016e0af04001b809e020), (30,0x5d10b803c01dc0c105b82c015e08f04001b80a0028), (31,0x4b82580f006803381740a0048823809c04101b80c005e028), (32,0x1c0c2020ff07803901820af05682000dc06d032017809e010), (41,0x1ac434a10007f83f01c80c105b82bc10006e034014009e038010007c034010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42d001dc10e40077060d001dc1cc4007702db001dc10940077041d001dc113400770107001dc09cc00770449001dc105c00770401001dc18cc0077041f001dc0f4c0077003b0029c00f400a701130029c186400a7050f0029c142c00a700db0029c035c00a703830029c032c0e49003d81da800f605be003d81d3800f60032003d8335800f604f6003d8083800f604f2003d8133800f60686003d8132800f605f6003d81b0800f606d6003d8212800f6083a003d8224800f6082e003d8200800f607fe003d81be800f60386003d81de800f60dce003d8115800f60e0a003d81ba800f601fe003d827a800f609e6003d8394800f601c2003d8126800f60afe003d8017800f6016e003d8014800f604ea003d81b4800f6041a003d80da800f60aba003d817b800f60956003d8249800f6091a003d838d800f60406038a801dc0b6c007703b5001dc0b7c00770413001dc00640077066b001dc09ec00770107001dc09e400770267001dc0d0c00770265001dc0bec00770361001dc0dac00770425001dc107400770449001dc105c00770401001dc1a54007703bf001dc0cb40077037d001dc070c007703bd001dc1b9c0077039f001dc08ac00770705001dc165400770457001dc087c00770223001dc18fc0077027d001dc044c00770115001dc18640077050b001dc1144007700db001dc05f4007703f7001dc0cac09d50033834a800ce077e00338209800ce04ce003381a1800ce04ca0033817d800ce06d60033820a800ce0b0a003381fd800ce07fe00338040800ce00fa00338368800ce0c3e00338225800ce085a00338202800ce08720033816d800ce076a003382cd800ce081e0033831a800ce0e6200338264800ce0c520033807e800ce022600338070800ce004e0033827a800ce09e60033804d800ce049a00338397800ce0052003381b4800ce0aba0033817b813a2006306950018c104c006307830018c000c0063066b0018c0064006303bf0018c099c0063032d0018c0d0c0063037d0018c070c006303bd0018c1b9c0063039f0018c08ac006307050018c0d840063036b0018c10940063041d0018c0994006302fb0018c00cc00630031001dc111c0077044d001dc106400770421001dc10b400770439001dc0b6c007703b5001dc0b7c0077040f001dc1d04007701070005400c600660031834a800c60826003183c1800c6000600318335800c60032003181df800c604ce00318196800c60686003181be800c60386003181de800c60dce003181cf800c6045600318382800c606c2003181b5800c6080600318214800c6086a0031820a800c60b0a00318018800ee07fe003b81fe800ee0e82003b8333800ee087a003b816f800ee0822003b808581d42006700050019c1a54006704130019c1e0c006700030019c19ac006700190019c0efc006702670019c0cb4006703430019c0df4006701c30019c0ef4006706e70019c0e7c0067022b0019c1c14006703750019c0d840067036b0019c10940067041d0019c0994006702fb0019c00cc00770447001dc113400770419001dc18cc0077041f001dc10840077042d001dc10e4007702db001dc0ed4007702df001dc103c007703a7001dc041c0077000b001dc04ec0077075d001dc170400770127001dc09ac0077057d001dc1c7c0077057f001dc0fc4007701a9001dc06d4091900338002800ce0d2a00338209800ce0f0600338001800ce0cd60033800c800ce077e00338133800ce065a003381a1800ce06fa003380e1800ce077a00338373800ce073e00338115800ce0e0a003381ba800ce04ca0033817d800ce06c20033820a800ce0b0a003381ff800ce006200338398800ce02760033809c800ce0066003b830f800ee0c66003b8216800ee0896003b821c800ee0076003d816d800f602f2003d81da800f60b36003d8151800f6087e003d8396800f605be003d8016800f607ea003d8315800f6004e003d81d3800f60afa003d8135800f6054a003d80d4800f607e2003d80da81232006704130019c1e0c006700030019c19ac006701c30019c1c14006702670019c0d0c0067037d0019c0ef4006706e70019c08ac0067032d0019c0e7c006700190019c1a54006703bf0019c00c4006703610019c0dac006704030019c10a4006704350019c1614006703fd0019c10f4006704150019c0ffc006703fb0019c0994006702fb0019c15ac0067010b0019c037c006700ff0019c0b6c006704390019c10b4006704210019c10640067044b0019c00cc007b024f001ec041c007b01d70208400ce082600338133800ce0686003383c1800ce06fa00338001800ce0386003381de800ce0dce00338115800ce0cd60033820a800ce07fe003381fd800ce0d2a0033800c800ce077e003382b5800ce01be00338085800ce0e0a00338196800ce073e00338018800ce027600338091800ce027200338398800ce0b0a0033838a81b4a006304150018c0ffc006303fb0018c1614006301410018c15ac0c210005834a800160826000583c180016000600058335800160032000581df8001604ce00058196800160686000581be800160386000581de800160dce000581cf800160456000583828001604ca0005817d8001606c2000581b580016084a0005820e8001608920005820b80016000a00318018800ce088e00338226800ce083200338368800ce0842003381ff800ce08020033813c800ce04f600338216800ce020e0033821c800ce05b600338306800ce076a00338398800ce05be003381d3800ce007a0033811b800ce00b200338028800ce079a00338258800ce04b200338020800ce0cea0033813a800ce00c2003382bf800ce00a600338394800ce0066006d80868009200c302670030c0d0c00c3037d0030c070c00c303cf0030c19d400c303bd0030c1b9c00c303750030c0cb400c303610030c099400c301bb0030c1a1400c3048b0030c123400c301a30030c0e5400c303410030c0cfc00c3049b0030c130c00c302190030c0d3400c3019f0030c15a40735) (ReplayFast.packedGroup 3 0x3b8210800ee0802003b813c800ee04e6003b813d800ee085a003b8083800ee0872003b816d800ee0c1a003b81da800ee0e62003b816f800ee0076003d811b800f6079a003d8258800f60082003d801e8014e021a005380898014e005e005382858014e016e005380148014e06460053813a8014e06d20053822a8014e0362005380c78014e0466005381088135200770695001dc104c00770783001dc000c0077066b001dc0064007703bf001dc070c00770705001dc099c00770343001dc0df4007703bd001dc1b9c0077022b001dc00c400770265001dc0bec0077032d001dc0e7c00770005001dc00cc00770447001dc1b4400770279001dc09ec00770361001dc0dac00770419001dc10840077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x583c180016000600058335800160032000581df8001604ce00058196800160686000581be800160386000581de800160dce000581cf800160456000583828001604ca0005817d8001606c2000581b580016084a0005820e8001608920005820b800160b2a0005822b80016000a00318018800ce0066003b8223800ee089a003b820c800ee0da2) (ReplayFast.packedGroup 0 0x5834a800160826))))
def a11 : List (Nat × Nat) := [(2,0x3c01c80af04001b809e020), (48,0x34a10007f83f41d80e406082dc15e0ad)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11809d800460272001180918004600d60011828d800460a2e00118023800460636001182328004608d2001182888004605c600118176800460a1a0011828780046062204c48007c1054001f03ff0007c104c001f02670007c0d0c001f02650007c0bec001f03610007c0dac001f04250007c1074001f04490007c105c001f00050007c0244001f03fb0007c1614001f00030007c1e0c001f06950007c1654001f04570007c0cb4001f03b50007c0b7c001f03a70007c00a4001f040f0007c0e5c001f02250007c0e44001f00330007c1d8c001f061f0007c18cc001f042d0007c0004001f00730007c037c001f01410007c17ac001f07310007c04ec001f01390007c18a4001f04c90007c1bd4001f059b0007c0124001f057f0007c112c001f05f10007c0454001f04670007c1144001f06370007c0c940a2d0001820a8000607f60001827e800060b020001827880006080e000181ce8000608760001800880006001e000181dc80006000203828019c104c006703610019c099c0067032d0019c000c006703910019c1e0c006702250019c0e9c006704150019c0fec006703750019c1a54006703430019c08ec0067056b0019c12c4006701410019c14c40067013b0019c1704006701270377400a6082a002981fd800a60b0a00298209800a60bb6002982fa800a60ea600298398800a60c5200298089800a601be0029827a800a609e60029827e800a609e20029817a800a605f203b88002c104c000b00030002c0dd4000b07830002c1a54000b03610002c0dac000b04030002c10a4000b04350002c099c000b03430002c0cb4000b02650002c0bec000b037d0002c070c000b066b0002c1c14000b03bd0002c1b9c000b022b0002c0e7c000b00190002c0014005302cb0014c0b240053040b0014c1024005302770014c0a3c005307110014c0ed4005304390014c0b7c0053042d0014c0b84005304210014c1064005304470014c00c40053067b0014c00a40067010b0019c009c006702cf0019c087c006706790019c093c006704f50019c00b40067024d0019c0b34006707d50019c1a140067026b0019c0fc40067020d0019c06d4006704ab0019c124c006702030246400c60d2a00318209800c601020031803e8187a005304130014c099c005303430014c0994005302fb0014c0d840053036b0014c1e0c005300030014c070c005307050014c0014005304090014c10e40053042d0014c1084005304190014c111c005304030014c10a4005304350014c102c005303b50014c0b7c005306950014c19ac005300190014c0b2c005307110014c0cb40053037d0014c0ef4005306e70014c0e7c0053028f0014c09dc005302c90014c08ac0053067b0014c1c4c0053010b0014c04ec005301390014c1d04005300270014c0964005302550014c0a6c0053061f0014c0b3c005305570014c075c0053075d0014c1b840053024f0014c09ac005302090014c13d4005303f10014c09340e3900058209800160f06000580018001600320005813380016065a000581a18001606fa000580e180016077a0005837380016073e00058115800160cd6000581ba800160d2a000581328001605f6000582ca8001606c2000581df80016000a00298095800a6025a0029800f800a6088e00298225800a6082a002982c2800a60062002981fd800a607fe0029809a800a6026200298040800a600fa0029830f800a60aea00298216800a6062e0029821c800a607ea0029816d800a604d200298135800a6076a002982cd800a605be002981d3800a60066002980ac800a6021a002980b1800a60076002981c2800a607e20029804d800a60052003d8042800f60106003d81b4800f60a52003d8119800f60afa003d8111800f6015a003d8345800f6036a003d8338800f6091a003d80d4812c20077042d001dc10e4007702db001dc0ed4007702df001dc0e9c007703f5001dc09ac00770269001dc099c00770343001dc0df4007701c3001dc0ef4007706e7001dc08ac00770375001dc0d8c0077042f001dc009400770097001dc02540077051d001dc15fc0077021f001dc19e40077066f001dc0184007701bb001dc065c0077048d001dc068409590033830f800ce085a0033821c800ce05b6003381da800ce05be003381d3800ce003200338207800ce0cd60033820a800ce07fe003382c2800ce04ce003381a1800ce077a003380e1800ce06fa003381ba800ce06c20033827a800ce0c5600338016800ce004e00338126800ce0afa003382bf800ce0d0a003381f8800ce041a003380da800ce095600338249800ce0406048c800fc1a54003f0413000fc1654003f0457000fc099c003f032d000fc0dac003f0361000fc1064003f001f0019c1084006705910019c10b4006702df0019c10e4006703b5016d400c6000a0031834a800c60826003183c1800c6000600318335800c60032003181df800c604ce003181a1800c606fa003180e1800c6077a00318373800c6045600318382800c606ea003181b0800c606d600318201800c608520031821a800c60b2a0031822b800c6082a003182c2800c607fe003181fe800c6087a0031812f800c607ea00318135800c6006200338395800ce0bf600338227800ce05be00338208800ce0e9e003381da800ce0cfe0033833e800ce05b6003383c2800ce0afe0033838f800ce0872003382e5800ce0d0a00338216800ce049e003381f8800ce0cf600338106800ce036a00338085800ce095600338246800ce09ea00338101800ce049a04928018c104c006307830018c000c0063066b0018c1054006303ff0018c0fec006305850018c0014006306950018c0064006303bf0018c099c0063032d0018c0d0c0063037d0018c070c006303bd0018c1b9c0063039f0018c08ac006302650018c0bec0063014d0018c05040063056b0018c13f40063067b0018c13c40063001f0018c10b40063044b0018c10e4006302db0018c0ed40063059b0018c103c006304f50018c13cc006302f90018c0bd40771) (ReplayFast.packedGroup 3 0x1390008c04740023011b0008c045c0023013b0008c0964002300df0008c042c002302370008c12c4002300370008c0fec002305850008c000c002303750008c1e0c002304030008c10a4002304350008c0cb4002303b50008c03fc002302df0008c0e5c002302250008c0e44002303a70008c17cc002306510008c193c0023057f0008c06ac002301bb0008c1b140729000f820a8003e07fe000f82098003e04ce000f81a18003e04ca000f817d8003e06c2000f81b58003e084a000f820e8003e0892000f820b8003e000a000f80488003e07f6000f834a8003e0b2a000f80078004605b60011821c80046085a001183718004608460011833d800460c3e001182da800460dfa001180398004601be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11809c80046022e0011808e80046009e00118008800ce05b60033821c800ce085a00338211800ce0dee0033828b800ce00ce05e08008c003c002306950008c1054002303ff0008c104c002302670008c0d0c002302650008c0bec002303610008c0dac002304250008c1074002304490008c105c002300050008c0244002306670008c05040023) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf817d8003e06c2000f81b58003e084a000f820e8003e0892000f820b8003e0122000f81ff8003e001e0011801a80046006e001183338004600e6001180a0800460276) (ReplayFast.packedGroup 0 0x3e082a000f80028003e0d2a000f82098003e04ce000f81a18003e04ca))))))
def a12 : List (Nat × Nat) := [(0,0x65f2d304402000e106f02800e2050018008002200e), (2,0xf007202bc100020), (7,0x16981e00e405f024010006e028013c060020), (15,0x5d107803900de04f), (20,0x6b12d303c010006e030814009e030014008002200e), (24,0x31103c0062011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33817d800ce06c2003381b5800ce084a0033820e800ce08920033820b800ce0eee0033833680242001f02490007c0014001f00030007c1e0c001f04130007c0d84001f036b0007c100c001f04290007c10d4001f02670007c0d0c001f02650007c0bec001f04150007c1614001f03fb0007c0ff4001f000f0019c0914006701c50019c06fc006707770019c00cc008300410036c01b400f702df003dc0ed400f702db003dc10e400f7042d003dc10ac00f70421003dc108c00f70555003dc106400f70075003dc19840895006d8001801b6000a006d8007801b60066006d8020801b60826006d8132801b60f06006d81b0801b60902006d8135801b607ea006d818b801b607e6006d8124801b6038a006d83bb801b60382006d8122801b6082a006d81fd801b60d2a006d82ca801b608ae006d82ec801b60286006d80a2801b60b9a006d805380a12008307830020c104c008303610020c12040083026b0020c0924008301c50020c1ddc008301bf0020c09140083036b0020c100c008304290020c10d4008305850020c0ff4008304150020c0fec008302670020c0d0c008302650020c0bec008300410036c0b6c00db04390036c10b400db042b0036c108400db04230036c187c00db04190036c016c00db044b0036c146c00db00750036c051400db06610036c1d7405bd004182098010604ca004183c18010606c2004182408010604d6004181fa80106062e0041812480106038a004183bb801060382004181228010604ce004181a18010605f6004181da8010605be00418020801b60eba006d8319801b60896006d82cd801b60136006d8070818a2008303b50020c0b7c008304130020c099c0083032d0020c0d840083038f0020c0994008307830020c12040083026b0020c0fd4008303170020c0924008301c50020c1ddc008301d10020c0914008303430020c0bec008305950020c0534008301450020c052c008306a50020c03fc0083042d0020c0e5c008306230020c18940083043b0020c101c0083055b0020c166c008302850020c112c0083058d0319400ce082600338001800ce0f06003381b0800ce001e00338240800ce04d6003381fa800ce07e600338124800ce000a003380e2800ce0eee003380e8800ce038200338122800ce082a003381ff800ce00660041811b801060dee046e8019c104c0067036b0019c0d84006700330020c0b6c008304390020c10b4008304230020c1d5c0c3d0033820a800ce07f6003383c1800ce0d2a00338209800ce04ce00338196800ce06c2003381da800ce00520033816f800ce081e00338379800ce072e003381c8800ce085a00338000800ce00e60033806f800ce0282003383ae800ce0bd607628007c104c001f03610007c0dac001f04030007c10a4001f04350007c1614001f03fd0007c10f4001f02490007c0014001f00030007c1e0c001f06950007c099c001f03430007c0cb4001f02650007c0bec001f000f0019c19b40067065b0019c0e3c006707770019c00cc008302370020c00dc008304b10020c00f4008300410036c0b6c00db04390036c10b400db04210036c108c00db04190036c112c00db00670036c043c00db00e30036c051400db07490036c04ec00db01390036c0b7c00db04110036c045c00db05990036c18bc00db032302854019e06c2006781338019e06860067811b8019e0962006781ba8019e06d6006782018019e0092006781f98019e00a6006783138019e08560067805c8190a00a7021f0029c088c0719004981b08012606d600498201801260c8e0049805d801260172004982188012606c6042a8020c104c008307830020c000c0083065b0020c099c0083032d0020c0d840083038f0020c0d0c008302370020c12c40083003d0020c0924008300050020c19b4008307770020c0ed4008302df0020c103c008305f503a4400f606c2003d8112800f60dae003d835c800f60d76003d81c6800f604d603f28019c104c006702490019c0014006707830019c000c0067000f0019c19b4006707770019c099c0067032d0019c0d840067038f0019c196c006704150019c0fec006706950019c0d0c006702650019c0bec0067036b0019c00cc007b02db001ec10e4007b042d001ec1084007b0423001ec187c007b03bb001ec1064007b044b001ec00ec007b0145001ec1c8c007b013b001ec04e4007b0119001ec04a4007b02550309400ee06ea003b81b0800ee06d6003b8201800ee0c1e003b8218800ee0a5e003b810f800ee0446003b81c6800ee07e6003b81b1800ee0856003b805c800ee00b6051a8019c104c006702490019c0014006707830019c000c0067000f0019c19b4006707770019c099c0067032d0019c0d840067038f0019c196c006704150019c0fec006705850019c1a54006703430019c0994006702fb0019c0ed400670033001dc1d8c00770633001dc112c0077059b001dc00ec007b0731001ec04ec007b0139001ec18a4007b0113001ec00f40083040f0020c0e5c008302250020c1b5c008300110020c1894008307bd014c400f60b0a003d82cd800f6076a003d816f800f605c2003d8209800f604ce003d8196800f606c2003d8001800f6071e003d832d800f60f06003d834a800f60686003d8013800f609ea003d8279800f6005a003d830d800f60e8a003d8359812c200770585001dc099c00770343001dc19b400770265001dc0bec00770633001dc112c0077059b001dc0cb400770361001dc0e3c0077065b001dc1054007703fb001dc053400770145001dc052c00770629001dc03fc0077050b001dc0c5c00770225001dc1854007703f5001dc185c007706bb0135400ce076a0033816f800ce082600338124800ce000a003383c1800ce000600338336800ce0eee00338133800ce065a003381b0800ce071e0033832d800ce0d2a003381a1800ce047600338258800ce002200338207800ce0bea003382e081c8a002303750008c0d84002302250008c1b5c002306b50008c1adc0023038d0008c09ac07e5) (ReplayFast.packedGroup 3 0x6908020c0894008303a10020c104c008302670020c0d0c0083004101e7401b60826006d81b0801b604ce006d8196801b60726006d8008801b6031a006d80c4801b606ea006d8112801b60a62006d8131801b60686006d8135801b60f0e006d8020801b60c12006d81f8801b604fe006d83cc801b6035a006d8349801b60ace04ae8020c104c008302670020c0d840083032d0020c0e4c008300110020c060c0083018d0020c0624008303750020c0894008305310020c0eb4008303430020c0e840083054d0020c198c008304d10020c076c0083049f0020c1a3c008302170020c1294008301710020c05bc0083039b0020c11ec0083020b0020c1a0c04fd00338124800ce04ce003381a1800ce04ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4782a68011e04ca0047801c8011e0476004782168011e08720047816d8011e076a0047816f8011e04920047834a8011e0b2a0047822b8011e0b6a004782ce8011e00da004781f98011e0082004782028011e016a00478023801ee04ea007b81d2801ee0a2e007b829c801ee036a007b80d9801ee08aa007b811c801ee071a007b81e4801ee06b6) (ReplayFast.packedGroup 1 0x4782098011e04ce004783c18011e06c2004781968011e0726004780088011e030e004780c68011e0312004781ba8011e044a004782988011e028a004781a18011e0742))))
def a13 : List (Nat × Nat) := [(7,0x5a6078039010006e028013c060020), (8,0x1a507f83901c20c105f02c01520a0), (25,0x34a0ff06082b809e00f), (29,0x32f155034a12e07f83901820b005482800dc03001780b403e00e), (30,0x1a507f83901c20c105f02c015a0a0), (32,0xff07803901c20ce06082f816e0ac054827c120010), (35,0x188caa817107803901c20c105f02a413e090037014009e03001780b404000e), (36,0x19783661a509703900dc03001780a403e00e), (41,0x2020ff07a83901820b4), (51,0xcbc1a509703fc1c80c105802800dc03001780a403e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b8223801ee0832007b8210801ee085a007b821c801ee05b6007b8002801ee084e007b83c1801ee0066007b80a2801ee008e007b83bf800f200730413001cc099c0073032d001cc0d8400730003001cc002c0073038f001cc196c0073036b001cc0d0c00730265001cc0bec0073000f001cc111c00730419001cc10840073042d001cc10e4007302db001cc0ed4007302df001cc0e9c007302e1001cc001400730427001cc1e0c00730033001cc0dd400730695001cc109400730633001cc107c00730039003dc1c0c00f7013b003dc1d7400f7052f003dc049c00f7026b003dc18240afd00398133800e604ca0039801c801ee085a007b821c801ee05b6007b817d801ee028a007b8023801ee0b1a00108005c104c001703610005c00140017036b0005c099c001703430005c0994001702fb0005c003c001704470005c1064001704270005c1e0c001700030005c00cc0017000b003dc01f400f70145003dc1dfc00f5007d8209801f604ce007d8132801f60016007d801b801f606c2007d81b5801f60686007d817d801f6001e007d8223801f60832007d8210801f6085a007d821c801f605b6007d81da801f605be007d8002801f6084e007d83c1801f60006007d8019801f60d2a007d82ca801f608ae007d8196801f60276007d809c801f60166007d802b801f6022e007d808e801f6009e007d8228801f6080e007d81a7801f608aa007d8192801f60242007d8191801f60a2e007d821d801f6021e007d8039801f601c6007d827e801f60a16007d813c801f6049e007d807f801f60722039c803dc104c00f70361003dc099c00f70343003dc002c00f70237003dc12c400f7036b003dc099400f702fb003dc003c00f70447003dc106400f70421003dc10b400f70439003dc0b6c00f70005003dc109c00f70783003dc000c00f70033003dc0dd400f70425003dc107400f70449003dc105c00f7032d003dc051400f7014b003dc011c00f70225003dc0e4400f7003d003dc194400f70199003dc067400f7006d003dc113400f7007d003dc100400f70279003dc01ec00ff059b0285401f60f06007d81cb801f60826007d8133801f604ca007d8005801f6006a007d81b0801f6000a007d81b5801f60686007d817d801f6001e007d8223801f60832007d8213801f60006007d8019801f60dee007d805d801f6017206f8803dc099c00f70343003dc0d8400f7036b003dc109400f7041d003dc099400f702fb003dc113400f70225003dc00dc00f70447003dc106400f70421003dc10b400f70439003dc0b6c00f703b5003dc0b7c00f70595003dc115c00f7032d003dc185400f705cd003dc101400f7064d003dc069400f701a3003dc0d8c00f70395003dc0fcc00f7038d003dc083400f701f3024d401b60826006d832981baa008f014b0023c0534008f03b50023c103c008f00ff0023c0c04008f030302764002e0826000b81b08002e06d6000b81338002e0686000b81328002e05f6000b80078002e088e000b820c8002e0842000b82168002e0872000b816d8002e076a000b816f8002e000a000b82138002e0f06000b80018002e0066000b83198002e0072000b80058011e0902004782c68011e04d6004780a281d72001704130005c099c001703430005c0994001702fb0005c003c001704470005c18cc001703610005c0dac001704190005c10840017042d0005c10e4001702db0005c0ed4001702df0005c0014001704270005c1e0c001700030005c00cc001702490005c1a54001704250005c1074001705950005c115c0017032d0005c011c0017044d0005c002c00db013b0036c04e400db01230036c01c400db006b0036c150400db031b0036c145c00db00730036c038c00db04f10036c09e40c31000b82098002e04ce000b81a18002e001e000b81b08002e06d6000b82128002e083a000b81328002e05f6000b80238002e089a000b82238002e0832000b82108002e085a000b821c8002e05b6000b81da8002e000a000b82138002e0f06000b80018002e0066000b81248002e0026000b82078002e020e000a8009c0504002704130009c099c002703430009c0994002702fb0009c111c002706330009c08ec002703610009c0dac002704190009c10840027042d0009c1e0c002706950009c10940027041d0009c1124002704170009c0cb4002703970009c0894002703910009c01b4002703fb0009c1004002704f10009c160c00270013003dc0fbc00f7039d021d401b60826006d81ba801b606c2006d8133801b6065a006d81c8801b60686006d8132801b605f6006d8223801b606d6006d8212801b6083e006d83c1801b6044a006d8298801b6072e006d80a2801b60c66006d820c801b60842006d8216801b60872006d816d801b6076a006d816f801b60d2a006d82da801b60b3a006d8325801b60c9a006d81e7801b6036a006d82d8809fa008f04130023c099c008f03430023c0994008f02fb0023c003c008f04470023c0d84008f036b0023c1094008f041f0023c18cc008f04190023c1084008f042d0023c10e4008f02db0023c0ed4008f02df0023c0e9c008f00030023c1e0c008f06950023c0cb4008f03a10023c0e4c008f00470036c04ec00db075d0036c170400db01270036c1b8400db026b0036c15f400db057f0036c082400db04e503044011e0826004781338011e0686004781328011e05f6004780078011e088e004781b08011e06d6004782128011e083e004783198011e0832004782108011e085a0047821c8011e05b6004781da8011e000a004782138011e0f06004780018011e0066004780a68011e029600478023801b6081e006d807f801b60602006d8181813b2008f01410023c104c008f03610023c099c008f032d0023c0e4c008f07830023c0e84008f023b0023c10b4008f06950023c0d0c008f02650023c0bec008f036b0023c1094008f041d0023c1124008f04170023c0894008f00470036c0fec00db04010036c13c400db05830036c004c00db03ef0036c0e740875) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x649001cc062c007303f3001cc014c099d000f81248003e0d2a000f82098003e04ce000f81968003e06c2000f81df8003e0d32000f836c8003e072e000f81128003e0722039c8005c000c001707830005c1a54001704130005c099c001703430005c0994001702fb0005c0dac001703610005c003c001704470005c1064001704210005c10b4001704390005c0b6c001703b50005c0b7c001703a70005c002c00730039003dc01ec00fb0749003ec04e400fb05cf003ec120400fb011b003ec15fc00fb026b003ec16ec0af9007b8209801ee06c2007b8133801ee0686007b801c801ee046e007b8258801ee065a007b8001801ee0016007b81c7801ee0cb6007b81b5801ee04ca007b817d801ee001e) (ReplayFast.packedGroup 2 0x730005001cc1a540073000b001cc03ac00730413001cc000c00730783001cc09240073000f001cc1814007302b3001cc188400730267001cc0cb400730361001cc0e3c0073065b001cc19b4007300e9001cc039c00730033001cc0dd400730771001cc0a7400730613001cc09140073))))
def a14 : List (Nat × Nat) := [(5,0x78039010006e028013c060020), (7,0x1fe0f006082400a204f), (9,0x2d385c41e00e4070830417c09e04801b80a003001780a004000e), (28,0x78039010006e02780c0050020), (35,0x6b10b8838010006e028013c04000e), (54,0x7f83c01c80e106082f815009f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758213801d6075e00758138801d60732007581bd801d60cb200758216801d60832007581fd801d6087200758223801d605b6007581da801d605be007581d3801d600ea007b83b1801ee0eea007b82f9801ee0282007b82bf801ee01660678803ac104c00eb0361003ac001400eb036b003ac108c00eb042d003ac10e400eb02db003ac0ed400eb02df003ac109c00eb0419003ac000c00eb000b003ac0abc00eb0659003ac1e0c00eb0267003ac0d0c00eb037b003ac0e6400eb06fb003ac1d9c00eb014100eb4016604ce005981a18016604ca0059817d8016606c2005981b580166084a0059820e8016608920059820b801660d4e0059802c801d6038a00758136801d6050a00758226801d607120075820a80fea00b30267002cc0d0c00b30265002cc0bec00b30361002cc0dac00b30425002cc107400b30449002cc105c00b306a7002cc08ac00b30035002cc014400b3026d002cc113400b30389002cc105407f500518133801460686005181968014606c2005181d0801460726054c8025c0d840097036b0025c10940097041d0025c099c009703430025c0994009702fb0025c112c0097044d0025c1da40c650035839380aba001700050005c000c001707830005c1a54001704130005c09240017000b001ac1bec006b00350025c03ac009706050025c1884009702b30025c10e40097042d0372400d60826003583c1800d6000600358002800d600160035837d800d60cda00358019800d604920035834a800d604ca0035817d800d60b2a003581b0800d604ce0035803a800d6006a004b803c8012e0dbe004b81588012e050a004b82168012e0872004b816d8012e0b36004b802580146048a005180e0801460902005180e880146014e0051813580146021a005180708014607e60051807f801460bba0051831180146017a005182ad810ea009704130025c0d84009702670025c0d0c009700750025c08dc009704b10025c0cb4009700030025c00140097000b0025c1bec0097038f0025c08fc009703750025c1e0c009700110025c012c00a306870028c133c00a306bb0028c06ec00a301b90028c09ac00a303c90028c0fcc00a301ab01c64012e0d2a004b803a8012e0826004b83c18012e0006004b80028012e0066004b80058012e04ce004b81328012e006a004b836f8012e085a004b821c8012e05b6004b80238012e079a004b81da8012e081e004b816f8012e0df6004b83368012e00f2004b81428012e0562004b82cd8012e0686004b817d8012e06c2004b81b58012e084e004b820c8012e088e004b81d78012e07f6004b80258014600a20059802c801ee006e007b811b801ee0b2a007b822b801ee043e007b8111801ee0d96007b815a801ee004e007b808f801ee0226007b822a801ee0a1e007b8285801ee069e007b8228801ee0abe007b8066801ee0d5e007b806c80e0a00eb0413003ac1e0c00eb0003003ac001400eb000b003ac1bec00eb066d003ac00cc00eb0695003ac099c00eb0343003ac099400eb02fb003ac0d8400eb06db003ac10b400eb0439003ac0b6c00eb0039003ac01d400f70731003dc01ec00fb0245003ec070400fb0481003ec074400fb026b003ec0fd400fb0305003ec166c00fb007d003fc01dc00ff0633003fc026c00ff0447003fc038400ff0415003fc0fec0c51007d821c801f605b6007d82cd801f60826007d83c1801f60066007d8124801f60d2a007d83b1801f6014e007d81e9801f6021a007d8070801f601fe007d8285801f60c32007d8311801f601a6043a803dc01d400f70731003dc001400f7000b003dc104c00f70783003dc000c00f706fb003dc19b400f70039003dc1b6c00f7042d003dc10e400f702db003dc0ed400f702df003dc0e9c00f70267003dc0cb400f70361003dc0e3c00f7023f003dc00cc00f70695003dc0d0c00f70265003dc0bec00f70011003dc103c00f70107003dc01ec00fb0077003ec18cc00fb0631003ec111c00fb0415003ec0fec00fb0629003ec044c00fb04f5003ec13cc00fb0027003ec00b400fb0745003ec1c840961007b8002801ee0016007b836d801ee085a007b821c801ee05b6007b81da801ee0826007b83c1801ee0006007b811f801ee04ce007b8196801ee06c2007b837d801ee071e007b8008801ee081e007b803a801ee0cda007b801c801ee06ea007b834a801ee0ec6007b814b801ee07a6007b803d801f60d0e007d8267801f60d6e007d80d4801f6034e007d8135801f6072a007d81f9801f6037a038c803dc095400f70413003dc099c00f70343003dc099400f702fb003dc0d8400f7036b003dc109c00f70419003dc111c00f702b1003dc041c00f70439003dc0b6c00f703b5003dc0b7c00f703a7003dc08b400f70783003dc00cc00f70695003dc165400f70457003dc0cb400f7021f003dc088c00f7057f003dc0ad400f70027003dc046400f70115003dc044c00f70407003dc150400f7050b003dc158400f700d3021d401d6000a00758005801d60826007583c1801d600060075837d801d60cda0075801c801d60db600758216801d608720075816d801d604ce00758196801d606c2007581c7801d6047e00758019801d60d2a007580a1801d6008e00758008801d6048a007580e0801d6014e0075803b8026a00730695001cc104c00730267001cc0d0c00730265001cc0bec00730285001cc112c0073007703194004604ce001181a18004606c200118008800e6007a04b08005c104c001707830005c000c001700050005c00cc001702490005c0dd4001706950005c0d840017036b0005c100c001704290005c10d4001702670005c0d0c0017032d0005c0994001702fb0005c002c007300eb001cc003c00730605001cc19b40073065b001cc0e3c00730621001cc103c00730293001cc0b44007302b3001cc10e4007303fd001cc10b400730421001cc00e400eb0067003ac106400eb0237003ac01d400f70447003dc12c400f70661003dc192400f700b9003dc0fcc00f7042b003dc014c0c4d) (ReplayFast.packedGroup 3 0x698029801a60c7e006981f9801a609e200698320801a600d2051a803dc01d400f70413003dc1e0c00f70003003dc001400f7000b003dc016400f706fb003dc1a5400f70361003dc0dac00f70403003dc10a400f70435003dc099c00f7032d003dc099400f703a1003dc0e4c00f70659003dc0fb400f7040b003dc09dc00f7029b003dc0fec00f703b5003dc05e400f702df003dc0a7c00f705b5003dc04ec00f701d7003dc1d7400f705c1003dc049c00f706e1003dc0d6c00f7026b003dc0b3400f702cf003dc13940c1100758209801d60f0600758001801d6000a00758005801d600b20075837d801d60d2a00758133801d6068600758132801d605f6007581b5801d606c200758157801d60846))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb0009c0164002706fb0009c099c002703430009c0dac002703610009c1da4002707670009c004c00d304190034c103c00d304210034c10b400d304390034c102400d303990034c0dec00d30069003ec180400fb0603003ec19e400fb026b003ec0e3407e5006980a0801a60ed2006980a2801a6029a006981b0801a604ca0069810f801a60446) (ReplayFast.packedGroup 0 0x9c05040027007b0009c01d4002704130009c1e0c002700030009c00140027))))
def a15 : List (Nat × Nat) := [(5,0x1e00e404001b809e020), (8,0xd283fc1c80e106082f81600a0), (9,0x37785c41e00e405f024010006e02800b4050020), (26,0xd283901820be057013805c01e), (28,0x1e00ae04f00c405001e), (37,0x34a11004f02400a003001780a004001e), (40,0x34a0ff06082f813e08e), (44,0xd283fc1c80c1057024009c00f), (58,0xf007202f8120080037014005c020), (61,0x1e00e405f027c1200800370140050020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6982a4801a603ba00698332801a6043e00698111801a600ca0069816d801a6087200698216801a608420069820c801a6088e00698225801a6082a006981fd80f4200cb036b0032c0d8400cb03b50032c0b7c00cb040f0032c0e9c00cb057f0032c15f400cb005f0032c106400cb04210032c10b400cb04070032c10ec00cb00f50032c03dc09d9005f81338017e0686005f81328017e05f6005f82238017e0896005f82c28009a00af0267002bc0cb400af0361002bc0e3c00af065b002bc004400af0343002bc099400af02fb002bc0dac00af02af002bc108c00af0427002bc0ac400af0035002bc0acc00af0399002bc0dec00af0781002bc0ec400af0549002bc10b400af0419002bc077400af0407002bc10e400af0447002bc10ec00af07c7016d4004e0016001380028004e0006001383c18004e0d2a001382098004e06d6001381b08004e0df60013802c8004e0026005781228015e038a005782408015e037e005781358015e07e6005781fa8015e00ae005f802e8017e0bb2005f816f8017e076a005f816d8017e0872005f82168017e0842005f82118017e0832005f83218017e00e60774802ec1bec00bb0413002ec0dac00bb0361002ec050400bb0145002ec1dd400bb0643002ec109c0831005782098015e04ca005780018015e0f06005781b08015e0026005782408015e04d6005781fa8015e062e005780df8015e0382005780e28015e048a005780028015e00160057802c8015e0df60057834a8015e00860057809d8015e008a0057802b8017600d2005d80358017600e2005d816d801760e0e005d821c810b200af0413002bc099c00af0343002bc099400af02fb002bc187c00af0633002bc187400af0405002bc111c00af044b002bc105400af03fb002bc158c00af0573002bc01cc00af0513002bc1d940a35004582098011606d6004581b0801160846004583b180116085a004583ae8011608720045816f80116076a02da8021c0994008702fb0021c1654008701410021c0514008701e30021c00dc008705130021c146c008700450021c010c00af004f002bc15d400af005d01b94013e00be004f80328013e085e061e801bc0dac006f0361001bc109c006f0763001bc10640ecd001382098004e0f06001380018004e000a001380058004e00b20013837d8004e0d2a001381b08004e06d6001382018004e08520013821a8004e04ce001381a18004e04ca0013817d8004e00ea00138009800de00f60037809c800de009e0037801b8015e05be005781da8015e05b6005782058015e0872005781cc8015e06f60057832c8015e085a005782108015e0832005782258015e0eea005780398015e0a26005780248015e0176005781f98015e08620057802980f3a006f0413001bc0994006f0013001bc1a54006f0005001bc1bec006f007b001bc04e4006f004f001bc046c006f0117001bc015c006f013b001bc099c006f0037003fc01d400ff0783003fc000c00ff000b003fc016400ff0595003fc115c00ff0343003fc0e9c00ff00b3003fc114400ff057d003fc0d3c00ff0603003fc115400ff0277003fc0c9400ff04fd003fc01cc0a2d007b8009801ee0016007b8001801ee0826007b81b0801ee06d6007b8201801ee0852007b821a801ee0282007b803d801fe076a007f816d801fe0816007f821c801fe0cb2007f8216801fe0eea007f82108106200f70141003dc004c00f7000b003dc000c00f70783003dc104c00f70267003dc0d0c00f7036b003dc0d8400f7007b003fc1dd400ff0419003fc108400ff042d003fc10e400ff0409003fc0e6400ff037b003fc01fc010306010040c180c010306790040c09ac0103038d01f9401fe00f6007f80a0801fe029a007f8009801fe00ea007f8209801fe0f06007f8001801fe000a007f8005801fe00b2007f837d801fe06c2007f810f801fe044a007f8111801fe00a6007f8207801fe0c7e007f81f9801fe0dee007f83208199a00f70013003dc08dc00f70413003dc1e0c00f70003003dc001400f7000b003dc016400f706fb003dc196400f7006d003dc0b2400f7071302074004e00ea001382098004e0f06001380018004e000a001380058004e00b20013837d8004e0d2a001381b08004e06d6001382018004e08520013821a8004e04ce001381a18004e04ca0013817d8004e00f600138009801fe0e62007f809d801fe0272007f803f8020605b600818205802060872008181cc8020606f6008182168020608420081830f802060832008180938020600e20081803580206088e00818225802060e0e008182c2802060176008181fe8020608620081821e80206079e0081830d8113a00ff0013003fc1cc400ff0075003fc001400ff06fb003fc002c00ff0003003fc1e0c00ff0695003fc104c00ff0267003fc0d0c00ff02dd003fc0ed400ff043d003fc0b7c00ff044f003fc0e9c00ff0069003fc187c00ff042d003fc10e400ff0409003fc0e6400ff037b003fc01f400ff0603003fc19e400ff060b02bf401f60d2a007d809c801f60276007d8209801f60446007d83058186a00d307310034c0b7400d3043d0034c113c00d303b50034c0b7c00d306950034c001400d306fb0034c04e400d3013b0034c104c00d307830034c000c00d3000b0034c016400d305950034c115c00d302670034c0cb400d303610034c099400d3075d0034c049c00d301230034c01c400d3006b0034c09ac00d3061b0034c150400d306010034c0c6c00d302770034c145c00d3007302784004e00f60013803a8004e0826001383c18004e0006001380028004e00160013802c8004e0df6001381b58004e06c2001380a08004e0096001380348004e0ece00138009801f60832007d81da801f60842007d816d801f60872042c8034c050400d3014d0034c099c00d303430034c099400d302fb0034c187c00d306330034c187400d3042d0034c111c00d3062b0034c10e400d304150034c102400d303fb0034c0e6400d3037b0034c16ac00d303cf0034c02ec03c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b832d801ae0022006b8336801ae0686006b81da801ae081e006b8035801c6085a0071821c801c60812007181cc801c606f6007183c0801c60762007182a4801c603ba00718332801c6043e007181118019200d703b50035c0b7c00d703a70035c0dd400d702670035c0d0c00d702650035c0bec00d7036b0035c0d8400d704210035c187c00d703bb0035c106400d704470035c112c00d7005f0035c105400d705850035c1c8400d7057f0035c0fec00d7002d0035c087c00d7060f0035c041400d701010035c14bc075100698133801a6065a006981b0801a6071e0069832d801a6002200698336801a6068600698132801a605f6006981b5801a60456006983bb801a60e12006981cc801a606f6) (ReplayFast.packedGroup 2 0xd702670035c0cb400d703610035c0e3c00d7065b0035c19b400d703430035c099400d702fb0035c0dac00d7006b0038c0b6c00e304390038c10b400e304210038c187c00e303bb0038c106400e304470038c112c00e304150038c0fec0075006b8133801ae065a006b81b0801ae071e))))
def a16 : List (Nat × Nat) := [(9,0x3c01c809004001b80a0020), (27,0x34a110057027812005001800b8050020), (33,0x6942e20ba05b02b813c09003701900a003e01800a004000e), (34,0x36417007802b810006e02800c005c028), (39,0x34a0ba03580bc056028), (43,0x1a50b003fc1c80c105f02b8122080028013805c020), (46,0x17107803901740ae04f02400dc05001f00a404000e), (47,0xd625d00d2858013c08003e81840a0020), (50,0x35886942c00fc07c03801980c804f02000a0020), (52,0x1a50b003fc1c80c105f02b812208002800bc04000f), (53,0x1a50b004b81fe0e406082f8122080037014009c03001780a004000e), (62,0x1c5c2e010107f83c01820800370140060028)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3b8803dc027c00f700f7003dc05740a3d00798182801e604ce007981a1801e604ca0079817d801e6088e007980268112a00ef0413003bc0fb400ef0409003bc1ddc00ef03fb003bc10e400ef042d0352401ae076a006b8182801ae04ce006b81a1801ae04ca006b817d801ae06d6006b81b0801ae055e006b8213801ae050a006b8363801ae0832006b8207801ae088e004c802bc004c00af000b002bc001400af0003002bc1e0c00af0695002bc104c00af0361002bc0dac00af0403002bc10a400af0435002bc099c00af0343002bc01ac00af0237002bc12c400af0075002bc015c00ef03cd003bc01a400ef0079003bc191400ef0749003bc088c00ef02df003bc180c00ef03b50205401a60d2a00698209801a6055e006983d2801a603ba0780802bc104c00af0783002bc000c00af0013002bc0d8400af0267002bc0d0c00af006b002bc08dc00af04b1002bc01d400af032d002bc0e3c00af065b002bc19b400af000b002bc001400af0695002bc099400af02fb002bc0dac00af014d002bc051400af00570034c01a400ef0079003bc01dc00f702db003dc10e400f7042d003dc019c00f70421003dc1064089500778133801de065a007781b0801de071e0077832d801de002200778336801de0686007781b5801de076a0077816f801de081e007781d3801de0afe0077802f801de083200778210801de085a0077821c801de0812007781cc801de06f6007783c0801de0762007782a4801de03ba00778038801de04460064803ac087c00eb01bb0343401ae0026006b8005801ae000a006b8001801ae0f06006b834a801ae0826006b81b0801ae06d6006b8201801ae0852006b821a801ae00d60075803a801de05b600778205801de0872007783c0801de085a007780ee801de0db60077830f801de086e00778094804ea00eb0695003ac104c00eb0267003ac0d0c00eb032d003ac0ed400eb02df003ac0e9c00eb0075003bc1b6c00ef042d003bc10e400ef0409003bc0e6400ef037b003bc1e0400ef03b1003bc152400ef01dd003bc01c400ef0407003bc10ec00ef021f003bc088c00ef057f003bc15f400ef0125003bc0464027d00758398801d605ba0075821e801d6089e007581da801d605be00758209801d604ce007581a1801d6065a0075803e801d600ea00778216801de087200778204801de07620070803ac1a5400eb0413003ac187c00eb03bb003ac17040e4500738133801ce068600738115801ce0eee007181cc8199200d704130035c1e0c00d700030035c099c00d7032d0035c0d8400d700130035c0e3c00d7065b0035c004400d7066d0035c002c00d700050035c1a5400d703430035c099400d702fb0035c053400d701450035c015c00d700690035c01ac00e300770038c1b9400e300390038c18cc00e306310038c10b400e304470038c10e400e302db0038c102400e303b50038c0e6400e3037b0038c1e0400e303b10038c152400e3040f0038c077400e304070038c1f1c0875) (ReplayFast.packedGroup 3 0x5b81b08016e00ae005b82408016e04d6005b81fa8016e060a005b81f98016e037e005b80e08016e048a005b80098016e0cda005b80058016e000a005b834a8016e06d6005b82128016e083a005b82ca8016e08ae005b81338016e0686005b81968016e04ca005b817d8016e076a005b816f8016e074e005b80358016e00ee005b81cc8016e06f6005b83c08016e0d8e005b81d88016e0a92005b80ee8016e081e005b803c8016e0832005b83198016e0842005b82168016e080a005b82178016e080e005b821d8016e0012005b802d801fe0a7e007f82a0801fe00f6007f82d1801fe0232007f807a801fe09e6007f8276801fe06ca007f807c801fe0e4a007f8082801fe02a2007f8226801fe0a96))
def a17 : List (Nat × Nat) := [(43,0x3c01c80be04001b80a0020), (45,0x35886942f81780b004b81fe0f0072030410006e02800c0050020), (52,0xfc07803901820ae04881b409c02e), (53,0x1ac434a16007a83901820ae04f0244100075028013805c020), (56,0x4001fe0e406782f814408e), (57,0xd284001fe0e405f02b813c00f), (58,0xd283fc1fa0e406082f815a091), (59,0x1c0c25c0f006702b813c06e02700f8060028), (60,0x1ac4ba01a50b003d413c08003a81840a0020), (61,0x17c04001f40d806b030813407602d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s18 := by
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
  exact h18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1020 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1020 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1020 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1020 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1020 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1020 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1020 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1020 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1020 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1020 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1020 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1020 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1020 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1020 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1020 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1020 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1020 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1020 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1020 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1020 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1020 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1020 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1020 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1020 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1020 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1020 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1020 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1020 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1020 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1020 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1020 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1020 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1020 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1020 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1020 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1020 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1020 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1020 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1020 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1020 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1020 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1020 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1020 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1020 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1020 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1020 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1020 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1020 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1020 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1020 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1020 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1020 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1020 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1020 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1020 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1020 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1020 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1020 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1020 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1020 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1020 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1020 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1020 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 6, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1020 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4038) : outRef i%2≠0 → outRef i/2<1020 ∧ newAt (outRef i/2)=i := by
  by_cases he0_32 : i<2048
  · by_cases he0_16 : i<1024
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
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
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
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := routePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
          · by_cases he22_23 : i<1472
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases he24_28 : i<1792
        · by_cases he24_26 : i<1664
          · by_cases he24_25 : i<1600
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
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
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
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
      · by_cases he40_44 : i<2816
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
            · have h := routePg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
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
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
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
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
      · by_cases he56_60 : i<3840
        · by_cases he56_58 : i<3712
          · by_cases he56_57 : i<3648
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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
        · by_cases he60_62 : i<3968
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
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4038 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4038 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4038 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4038 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4038 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4038 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4038 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4038 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4038 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4038 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4038 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4038 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4038 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4038 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4038 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 60, newAt (960+i.val)<4038 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1020) : newAt i<4038 → wantedMask (newAt i)=get4 s18 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
