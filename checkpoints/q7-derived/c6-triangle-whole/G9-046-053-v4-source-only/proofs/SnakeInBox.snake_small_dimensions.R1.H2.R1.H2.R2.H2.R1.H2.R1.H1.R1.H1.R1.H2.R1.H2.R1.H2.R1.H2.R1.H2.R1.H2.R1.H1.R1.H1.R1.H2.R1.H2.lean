import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x188c6bc17a03af179870016b85b016103620d905821b0432b14ccec43ba82f60b9857f0bb45e115cc5db3b24ec8178814713f84fb13e85ab16000ba13d80b902e04f313b04eb13a8ec113fc4f713c8ec60e343840c90325018c06201540f3095805201440f003bc13c04dc13602c00a9 else 0x3ca8f163c2cee33b4088910dc87e205889620603b90ed07ef0edc8941fb43710db07c20dc036f21ec7c00c107be1fac80a3ce8f153b88ecf09f8f39044010f1f2c7ca01d87981e487913bb4f2e3c48f073b7cecc193c41b1084622106042318906bd109862610686c010806211bfc422) else (if page < 3 then 0x3b9ced43d6cf3e1c588a122888a32408ef11c107062264707226c8fb3d78f5a3cf488b2234f451b246cb22046cc220c8e43bc0f593d4cf4e3d20f3c3c5cee43b44825193864b1928649196c8e718e081d238481f23e05eb17cc7f317c87f1161858d1f1858b1f108de3d48f4d3d1cf3b else 0x33d0bc62f2ccd52e54d1d2beccb72be8cb532d0cb332c8d082b14d092b10d063410ac1340ccaf2a28cad32a8a8932a0cd2334ca413328a3e33245101438abe2aecaba301cab928d8bba2bc4aef2bb0aac2a9caa62a94a8129fca7c29eca18285ca161d688be22fc8c03d80f5c3cfcf1a)) else (if page < 6 then (if page < 5 then 0x30807837c4e843a0ceaf3ac4dbc36f8e7b39d0ea63650d963ae8d2933e8cf830e4c372fd8e262e84ba22e94e1c38b4ace38d0acc2b28e2f38b8e092924a483844dfb313cc50315cd3d3148c5834f8d403728c353494c2f348cdb33488c173048c16342cda22fc0cf72fb8cf5362cbed else 0x151453c0fb43ec0f943e20f703db0f4c3cc0f242a90a9c2a20a8029f0a7829a0a642960a502930a28d5c19a8ca7000099725f0961244090423c88e523108ac229489c224088421208231fd47d61f207a01cc871c1c206e71b3466618fc5f716d459014e043e0ee839b0c202830540112) else (if page < 7 then 0x21f479a21e886d1e24869219c4c50ec814305083890e2036a02d831e0c740b203d00f103a40e0016005301140413df8f7d3de097d25b48701ff87f61f787af1e986f51ad06a61a9060f181c60317f45fc17305cb17245c5170c5c217005bd16ec5b61594564158c558155c555153854d else 0x32f8cc23304cc03a7ce983a54c1e38dcc1d38d8c1c38d4e772f48e663850e623994c9b30d8af730b4c2b2bd4be52f8ca852ee4abf2af4aab2910a3828709f628807d516cc8f916c87d323dc8f51e7c8e214d479d237c8dd142050c142c50a238039a0e5c7d222547d00ccc79c21fc331))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3de827d0fd09bb26fc616283cad626e426f3dfc9bc317ce6027509d62730d73095c17f094c0272114b3b1914c8833a8d0f34ac77a00bc069002434b21d46be326069901dc6d00634b102660a9b2cb0477363cd7f0bc090a26e8d1138e8d1338e4eac3448ea8336ce183374e173a84cdc else 0x1a185fa1a14f711748f703db0f6d3ad09772180806201c7b61ae068717502b90ae88653da8031034c9573ae0ce03574dfa380013e2dc444517a4448114475727149c32cc89b417b8ae509b05881cc4bd500388a80968dc3338461421d06f81070c86312c9311f9056d0d300591b08170) else (if page < 11 then 0x3a30de33470c561e1c7833618bdf2840c272a88c2434e4d013440af312ac4b512cc85a216c8520028024007451c146c38004680860228947251894823188f423148dc25f899123203c40f184c313083a50d64f8021e48622248f7b1edc7e63dd87e73ddc69f1adc6fa3dd46f93dd05f9 else 0x11f047d11ec12a049c11501f047904a430c1aa45222c50b3c2a8cd002ff4e4a3084bb3294cc451d387500314c042b904ed0010a692b7c12f19aca4c284cb332cb8b2d026cb743864b752ba0a4d2938c832dd8d9b2cc0b122984bb13668d9e3714ad739f874339ac5211d4c7551d44ce7)) else (if page < 14 then (if page < 13 then 0xb5c7ff0fbc1f907e03e1268015811bc9a30adc9a926902b40d58d6e26705f01d006c40bbc0f7042c9cf2b60cae25c478d1d18a231ec82900d3c6d311946811bb046a118c70d229822b144c208049020c092078e092877c0ddc39c06680801dec094025c095026018e06443091c88725 else 0x14e884208405400a44552080084605c893406ac8c7111044a07f816d086c15107681e106908d507f457815e422117d863a06008d907386271774ebf05cc18125641cc18dc1991c7823706f8951115420f11a41e9195498221d818326149760da46df14ec1771ce473826bc17d01f4068) else (if page < 15 then 0xa605b92e1017c06d026d31949630880608195826110101bd06c8274070855006b826706c02752e0c268073c1623314db01520467193042c24a0b9e0b6c4730b684740618b7f05d82cd2ca04380b281c80740b9b3170b29067c15a2b8028f29bcb1c2c2c8a91018a5429b4747088c53f else (if page < 16 then 0x17d069b0d4096425a024e11086a00f903a1076c1fb114c1f620bc471071427707fc69a0728a7707dc8771810b0e2e5c1b735081cd150c605064847f109442a1d0823835a074119941690f043c02cd461f234c4292400b2b33204490fd49b60fd8d0216e0276243cb982dec3c309b854c else 0x3e0c64611004761c2c3d42190b7e218c4521104b622178a6e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xa18fd60ba8b7c10385ba10c4b392dbc5b011c41e712744b522b0478188854e20242531170fd60ba02e612905840b9449c3f5847a3f5822811ac43511bc4a1080c86c0a506000fcc2d83290d0c3f584993f5823d16e4001182045d11d04792cf446a0ac045e11804b40ba44610bec4b8 else 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f589163f58fd63f5846e3f587643f58fd63f58fd63f58fd63f58fd63f58fd611ccfd63f58fd611a0fd63f58fd63f58fd63f58fd611d40963f58fd63f58fd63f58fd611d847022bcfd63f58fd63f584643f5876e3f58fd63f58fd63f582e4) else (if page < 3 then 0xa64fd63f58fd6107cfd616ec3d83f588353f58fd63f58fd60ff0fd60a9cfd63f58fd62f08fd63f58fd63f58fd63f584401280fd63f58fd63f58fd60f40fd63f581d01dd8fd63f58fd62b20fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6 else 0x21c4fd63f58fd63f58fd63f58fd63f58fd63f587753f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6128cfd63f58fd63f58fd63f58fd63f58fd63f58fd60944fd63f58fd616f029a3f58fd63f580833f5840f3f58fd63f58fd63f58fd616d0fd63f58fd63f58fd63f58fd63f58fd6)) else (if page < 6 then (if page < 5 then 0x3f588513f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f584721740fd63f58fd63f58fd63f58fd63f58fd63f58d013f58fd63f58fd63f58fd63f58b233f58fd63f58fd63f58fd63f58fd63f58fd63f582473f58fd63f5886f3f58fd63f58fd63f58fd63f58fd63f58806 else 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd611dcfd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f5809e3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd612a0fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6) else (if page < 7 then 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd622b8fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f584ab3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f584a20254fd63f58fd63f58fd63f58fd63f58285 else 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd606acfd63f58fd63f58fd63f58fd63f58fd6))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6 else 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6) else (if page < 11 then 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6 else 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6)) else (if page < 14 then (if page < 13 then 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6 else 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6) else (if page < 15 then 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd615ccfd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6 else (if page < 16 then 0x3f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6 else 0xfd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd63f58fd6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4101f80ec05f0407e03b01bfd02080f405b0407a03b00ec101e80ec05bfc0f603f01dfe03b01980afd80f407602bf204101c80a6080e40520198203901b8066080e406e029fe07701f80dff01b80cc02fdc072037013ccc21b31092f102080c4023c4062029008f102080c4053c406202d008f102080c405bc406202f014f101880bc05b2f088cb4223c40da031016ed016809401bb407a02d012fa0310168097680b4056025fc07602f015f103480c4053a4052025004e901c80a404bc80a404a009c4052025004f20310148097480a404e025e4052027012e202901380964a109a503280b404b4a06501480969405a029012c7c2236c07601f00df601f00e806ff01b807c02f5c06e01f00bd700f805c00fb807c02e0079e01f007801e7807c01e00b9e02f008803e7804401e007bc02200f003cf008803c0177804401e00b9a02d00880366807402200db403a011006c9014804401348064022009,0xae30ab50a870a590a2b09fd09cf09a209740946091808ea08bc088e08610833081d080707d907ab077d074f072106f306c506af0699066b063d060f05e205b405870559052b04fd04d004a304760448041b03ee03d803a9037a034b0335030702da02ad027f0251022401f601c8019a016c013f011100e400b60088005b002d0000) else (0xb084dec212fb084b6c211fb08446040c205f02cff030817c03ffc0c205f02be102f815c09ffc0c205f02de102f816c09ff40c205d00ee102e813403bf40c205d026e102e816c03bf40c205d02de102e816c09be40c205900ce102c8124033e40c2059024f902c815c033840b205700cf903081640af840b2057024f10308144023c40c2051024f1030814409bc40c2051027d3c2834f097d3c23f4f088cf025811c01f4d0a0eb027812c0176c09e04b005eb02781340976c09e04d025e7027811c00f9c0ae04f023e7027812408f5c09e049023d1424b4109dd0425f41096d0423f41088c101f80e4063fc07e02f00fff01f80dc03ffc07e037017fe037017807ff80fc07601ffe03f01d80bff80fc076037fe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f,0xa0009ea09d409be09a8099209630935090708d908ab087d084f082107f307c507970769073b070d06df06b106830655062705f905cb059d056f05590543052d051704e904d304a504770449041b03ed03bf03910363034d03370321030b02f502df02b102830255022701fa01cc019e01700142011400e600b8008a005c002e0000)) else (if page < 3 then (0x2fe11fbf8446fa161be8507e81d40ba03dfa0750368177e81ec0da05dfa07b03a8177e81ec0ea06dbd8497f81ec0b603bfe07b03580eff81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171bc8586f2141f20750348167c81dc0ea059bb851ff81dc0ae037fe07703380dff81dc0ce057fe07903b80dff81e40ee057fe07903b819eea125b88586e214fb88536e2149b88506e212fb8847ee2111b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030e206d03480c7881bc0da069fe07103780bf881bc0ce04ffe071037819f881bc0d604ffe07103781af881b409a02dfa07103680b7e81c40da04de206d03580b7881b40d604de206902480a7c81c40d2029f20710348127881a40ce029e20690338127c81c40d2067b0853ec214db08526c2141,0xa7e0a680a520a3c0a2609f809ca099c096e0940092a08fc08ce08a0087208440816080007ea07d407a6077807620734070606d806aa067c064e06380622060c05f605e005ca05b4059e0588052404c0045c03f8039403660338030a02dc02ae02800252022401f601c8019a016c013e011000e200b4008600580042002c00160000) else (0xc105c82dc1536e0b3053825efc16e0b304bdc82dc1660a7c105882bc123820b105782b6f415a0a5046f682c415a0a5b1056829411b7a0b10568297b415a0ab052de82b41560a5b105682ac14b7e0bb05782afac15e0ab045f582ec15e0abbb05782ac117d60bb05682afac15e0ad055d782b415608bbb05782b4157d20b10548296c41520a5044dc82c41520a5e9054829c14b520a70528226c41520a7052df82dc15e0a7e705b82bc14f6e0af053821f9c15e0a9053d782a414e087b705782a414fca0a90528096b41520a5012ed82ec13608bbb04f826c1177609d04d822eec13e09d04dcf827413608bb704f825c10fae0b704c825f4419a091046e682b412208dad04e824411b9a0ad046822f3412208d045d6824411a08b9d0488234117a20c9048822724152091044e48264122089a904c824411392091044821ea4122089043cc8244112087810388184083020790388186040fa071030c081fc0e2061bf85c6fe161bf8506fe12f,0xb5c0b2d0afe0acf0aa00a710a420a1309e409b509860957092808f908ca089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c054d051e04ef04c0049104620433040403d503a603770348031902ea02bb028c025d022e01ff01d001a101720143011400e500b6008700580042002c00160000))) else (if page < 6 then (if page < 5 then (0x4480261c00f0107e83e41830107e83d41bbfa0fb07a8377f41f60f5076c041fa0fb076fe83ec1b60bbfd07d83ac177fa0fb075836e020f907b8367e41ee0f5074fc83dc1ae0b7f907b839c16f0107e83e41ebfa0ed06682b7e41d20c9054f4839c1920a9fd06e833413bba0db0668277e41b20d704cfc83641ae0c9d10668324123a20cf06482474419e0cd048e8833c19a0c9d10678334197d60cf065822fac1b60cf065f5833419608bcf066832c117d60cf066832f6c19e0cd065e8833c1920c7e7067831c10fae0cf063821f9c1ae0cf063e883341920c5bf05b82bc13f7e0bb057827efc1760b704fdf82ec16e0afc105f82bc13f820bf05b827f0417e0b7057e082fc1760af8083f41820bdfd06082f413bfa0c105e82b70417a0ad04efe82f41760adfd06082f4177820bd05d82b7ec1760b304ddd82cc15609bbf05d82cc1377a0bb05982ae020f906082e7e41820b904cfc83041720a9f905c82dc133f20b905b82a7e41820b905be082e416e099,0xb930b7e0b690b390b090ada0aab0a7b0a4c0a1d09ee09be098f09600931090108d208a308740845081607e707b80789075a072b06fc06cd069e066f0640061105e205b305840555052604f704c80499046a043b040c03dd03ae037f0350032002f102c2029302640235020601d701a80179014a011a00eb00bc008d005e002f0000) else (0x15c0a801700a2b015002c0147f02780fc01efc04f01f003d3c05500f67027809c01eba04f00e803d6c09e01b007ab813c02e00f56027805801ea804f00a003dfc09003f0043e01200780084801540219c09002700433012004c008640240090010ba04800e80216c09001b0042b812002e008560240058010a804800a00213c09000f0043660b2d980cb4a0a4d2809202081fb03dfb81dfbc0dfda06de9034f3819f840c3be05fdd02eed816f640b3ae057d1028e7813f3409b9604bc9024e3811efc07f7a03dbb01ddc80e6dc06f62031af017d680b6ac05752029a7013cf807e7403b3601b91008c7803e3401b1600b,0x7810752072306f406c506a306740645061605e705b80589055a052b050904da04ab047c044d041e03ef03c003910362034c03360320030a02f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0x3b81640af640ae047be05902bf502ad5022dd02ad902aca023ba03d00edd00e8037d00e8036e8074037e807403764072019b2019004d900c805f900c805f2017004d600f005ec01e00b9600d005f80340171c01e007b803c00f7004801fc012007e2c703e046efd6069dfe07e01f80f9fc0f803f01e3f80fc055fe06701f809d9c0550277f03300fc04cfe06401f80919c0c80270123f817407e01d7f02d80fc036b602a80db3816c04e01b7f02b80fc02eae02a80bb3815c04e0175d02b807402eb605700d805dfc0ac03f00b3f015807c0167c02b00f002cac02a80b33815804e0166602b009802cc80560120059740ac01d00b2d81580360165702b005c02cfe05401f8051f80a803e00a3e01500780146702a009c028cc0540130051900a802400a2e815003a0145b02a006c028,0x97a095909380917090308ef08db08c708b40893087208520831081107f007cf07ae078e076f074f0730070f06f106d006b106920674065c0644062c05fd05ce05ac057d055b052c04fd04ce049f0470044e041f03f003ce039f03700341031202e302b4029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1ca0c5052fa839414bda0e5052f4839414bd60e7eb072f38397ec1b609bfb06d832f7c1b609bdf06d832f741b609bdd06d832f7c1ba0dbdf06b825fdc1be0d7df06b831f7c1b20d7db06bd2828f7417a09dbd04e82377414209dbd05082768413a08dd90508266e4142099a104c822684132097cb04d822eac13608bab046822f1c14e087a704b821e9c112087a5042c5821fd81ac097bc0d602bf606f035ed03580af681ac097ec0da06bde06d035f7033811fb81bc0cfa40ce027d2067023f7034819f781a40cf9408a025ea065012ed03280974819404bac0cfec0b601bb604b00dfb02d812fd81740b7740b604bee05700bf702b811fb817c0af640ae017,0x7fd07db07b9079707750760074b0736071406f206d006ae068c066a06480626060405e205c005ab0596057405520530050e04ec04ca04a8048604640442042003fe03dc03ba03980383036e034d032c030b02ea02c902a80287026602450224020301e201c101a0017f015e013d0129010800e700c600a500840063004200210000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xddc6b1aa804f017803f4a0e504f007b3c14409104782133c15e0a20478212bf82b805dee0c8063821b401820af051028012208ca204f824411e084aa804f00f803fa01c0ebc14409f04782137c19e09fda06b5a0270130084c105a028413e084c105a0284122084fc07c03d41c80b4aa802f008803f4a11005b014006c030010004401d55003e011007d54005001b8019c0cc0388147b81a00cf065031811d7007802000fe071035814009a030ef072033c15e0a2d282b4153b40cc06582af4a0e5056e94182041a301dc0900470035380dc05e028013c09201f003ff03b81a80c805b011006002e00a0035a82bf80700315fc0abb301d80dfa81cc0e405169406b4e03701780a004f025001ef008003c81a00aa0388f017804001f00d005801d7c0a004f826812c08ea20450218109b409e04e026c1157c0b005782a814c08eb002000c205b02c0140041b305d82df4a0b5b803c010007103701b00c202d008f4238b83a81cc07f03881bebc1440910478213ac1960abfb075832fbc1d60abef075832fec1de0ebed07582afbc1da0ebe7063829fdc1ce0c7ef073829fbc1ce0c7f7077839fa41ce0a7,0xd500d380d060cd60c9a0c5e0c390c0a0bb40b780b460b2e0af20ad00abb0a8c0a500a1409d809a60935090308de08a2085907e807ac0789075a0737071406d7067305f705c505ad058a055b054504ee04a4044d040403d50399035002f902d602c0024f01f601ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x5fb05a00d31102d015c0340176222fc82d00697e8ba77e8ba20ac0165f82e8da82b5da62bfe901e1dac1f0078d620d602b0153581a6c19c04ed3a0ce02765f06401231182d806d880168034bf00ac01656a2aa82400215f8120010d8869b02a57e2aad54043021000d5501140840056c834a074d906941e95fc34a0ac0545d02d81680b3e40640317901980c5fe06602b00fc011006f803001620ae0485a60a0030010003e01d80c0052020d283401940a8051023010804c016f8030010007903881b80a003e01800a40416982800c004000f806e030016808300081a00b405802a414409f0488212d014209f0488213b816e0b005782a811ddc0de06783341960a20470212e00f004001c40dc06802800b7b01b80cd065031011955005e01f007dc01e008003881b80d8050014e002d815c07f01fe94138098b4056011002800d9c07f030817eaa013c02200ffd07d03d01d80dc05e5d10d282b0151a505702b015002ed282b0150055afe0ba01d7f02e807e02f00fe941c80c105882bc145a5067830415e0a204fff0380180081038e941ca0cc02662205400a2d300700314803401600a0049007801efc07f038815c09e04101bda62aa04400e2050014808002200e,0xe1b0df60db70d850d6d0d3b0d230d0b0cf30cdd0cb80c860c540c2f0c0a0be50bc00b9b0b690b440b1f0b070ad50aa30a800a5d0a2b09fc09da09b8096f093308c0084f07c50752073d06da069e065505f2058e0545051304af04730450041503e603b4036b033902fc02cc02a7026b022101d7019b016b0146012100ca00730000)) else (if page < 11 then (0x10107f03f01f00f00704041fc0f80780380181f80f007683a81c80acc105f82d016609fa203100c804c022d101880640240117f81ee0e606b02dbe01c00d906b0263981ac0ce063821bf01c00dd06d0273a81b40ce065822b801ba0da06602730417e0b405982bf2c1740ac055ed03381960abda04f026c11bc80d406603201680ac0540115140e406a03301900453d03901a80cc0640115d40e405a02b0152ee07202d01580a93d03901680ac054a8034011007003000a0035d404400a00351404400a0035c41cc07603701a00ce0460135841cc07603701a00ce0460135841b407a02f01700b604a00d44413805c01e008003a01a00644413005801c008003201600458413005801c008003201600476a3a081cbb41cfc0e5d0c0e5d08e060ea07201a80c9d00e2e0ea03574238183981c806603274038b83980cdda41fc0fc03f01f3b583f80fdc58dda0e40325d22d3828813c02200f5d0051027804401eba45a9051008ae8169c144022b4c09c00e5a604c00639f1c5f771b141ac056d620da02d0153771b141b405add86c5d3867306401232f8330099a70cbfa70ce60cc02669a339e2105d02d8074036cbc62105b00db1182e8075978c47978c420ba01d672310df905a02b806802e,0xe610e170dcd0d840d480d0b0cce0c920c560c1a0bde0ba20b660b2a0afb0acc0a9d0a3b09f109a7096a092d08f0089b086b083b07d70773070f06ab064705e305be059905810535050304b704850446042103ef03a303640332030002db02b6029e026c023a020801f001be01990181014f013700f800c600a100890057003f0000) else (0xb002000c205e02e01400416004001840bc05c02c0082c008003081780b00500105300d805c028013409400ca601b00a004d02501100191002800c0040011007003220050018008002200c00458010006102e01600a0020a601b00b805002681100193603b00f8070037013005aec0f603c01dc0cc05601b7782d81500a7044809b6417c0a004f825811ddc0de067832818c08eca055026811c08c045fd03b81d80eb06502abe817c0bc05d82a8135fc0f007783a81cc0cefc05e82e81680ac04e7b02f81700b7059025b401600a00488238111fc0c005f82e816c09ebe05e02e01600a002040017c0b805802800810c02600b003800d0057d03781b80db065026bb01a00cd06503101192403200d0058028012c2009002800c002400dd00d80648318188088ec05e02c015a0aa04656027012008d04500326407201d00d8068033b0050024411c08c04463029812c08e044021fb817c0b005782a811ddc0be05782a814c08eee05802bc1540a60475402601200890430023c01c00d10660320121e00e006883381980c8f0070034419c0c80487603701a00cd0650233401400910470230111a00b00488238118088e405a02b01500a50517803801a20ce0660242000f907a03a01b00b8ee05f02c015e0a60476f02f813e09a04b023ba01700b00548298111ec0be05b82c814c096f907b03d01d00d805c4001f20f607a03a01710007e83e81d80dc05e6e02f014009d04d0232000fd07d03d01d80dc8002f81700b004e8102000f907b03d01d00d8e605b02a014e08601340017c0bc05c02800810005f02f01700b002040017c0bc0580280081f00f007483981c80a8,0x12e81291123a11e3118c113510de108710300fd90f820f2b0ee20e990e500e070dbe0d750d2c0ce30c9a0c510c080bbf0b750b2b0ae20a990a4f0a0509bc0973092a08e00897084e080507bc0773072a06e10698064f060605bd0574052b04e20498044f040603bd0374032b02e10297024e020401ba0170012700dd009300490000))) else (if page < 14 then (if page < 13 then (0x5540b082b80dc05001f00c005e020008e941dc0cf05f02d01440a004f821009d7c0b9055829c14009f047021810801e8003f81b80c205b028013c07c0200074001fc0dc06102b814009e03e010003bb81a00cf05f028813e08e042013803d7c0b705782b414a0910470234109698aa811002800c004001b008803a000fe06e030816c0a004b01f0083901a00b405802941400910470213401920b4058028814009104700434a0de05f028814009f0470213b81bc0cf064828812208e0426802c01440a004f8244118010f906b8304140099048821c031b30d283f41f40ec06e02f01699a0b4051028012208d0448213a11c0c1680a504201a80cc02d80036417c0b805a02c0108040bc02000f20760340160082037b803c0100071037013405a011a601b00b8050026803c0174e03701780a004f023002f901680b10578294122084fd066830414009d04d0233d81dc0e706302c41520a58003e41ce0d805b82a40f14803881940b004d024811a000be05e02a414a0a002067832414c096048823810fd00cf06483101220870244c008003101700b00500109c01e007203601a00a00317804001e40ec06802c00e2800c004000f80700300105d00f807803a81c80c8034bd03e80f807b035016807540060020007c03c0180082800c004000f00700300105f010007d03d01b00b803cbf02000fe07a03b01b80bd2e03700f806002f015003a5c06e01f00c005e02a0134b80dc03001780a804c00e9601b007803001680a80192e03700f806002f013003a9c06e02f014009e0460075380dc05e028013c094046a701b80bc050027812801d4c03601700a004d02501127407a01f00f007602a00d4f00f803d01d00d005801c8f017807c02000f806801d1002800c004001100700229006802c01400920460225200b00500248118088008a401a00b0050024811001148034014009204602200229006802c01400920460044780bc02000f806802c00e8f017807c02000f805801d1e02f00f804001f00d005afc08003f81d80dc05e01f5f810007f03d01b80bc03e,0x17a3172316a5162815ab152e14b1144113ce135e12ee127e121a11b7115410f1108d102a0fc40f600efc0e980e410dea0d940d3e0ce80c910c3a0be30b8d0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x34a05501600a38106941c00900388146aa069429c06e03201780a805002780b005000ec441a501600a34a09001600a0021a7034a0e8060824409804801469d0b8833810006e03081500a002000769d07003380e2051b4c1a505b01b80d205001f00c005e02d010004401de00c0057023c0e3a506002b810007f03700c005c029010007c01dd08e060e403f81c40de064d285001800ae04000f806002e0148082d3050018008003e80f80600290106b10b882000dc06102a014009e0200077032d315501e00e404001f40e206e02800c0052020008803b4a12e07203380dc04e01f00c005e0290076b10d2839012008003f81b807c03001780a404001f008003ad3030012008003700f806002f014809404000ec004001b807c03701800bc0520200076941800a804001fc0dc03e01d00d806002c014008003e00ed2839415006a0336b10b0053810006e03081500a004f010003b8185c01ea0f007202000ea0710370140060029e06170078039010007d03881b80a0030014f42381955025c0e4037019007c03001780a401dc0c34a07f03881bc05ba507f039015807103780bed303c018008003881b00d005001f00c004001100774038b81a80cdac428208003f81b80a803e010007c01dfc09e02080fc05fc0c2e00f004001e40e206e02800c005bb20d283f41f3e00c004001c40dc05001800bc05a020008803ad305002200c0040014007c030010004401dd041ea07c03c01d75885f823c08003f81b80a803e010007c01dc5c1fc07203881bc05f0007f03b01b80bc03e010007c03400ed6217e04001fc0ec06e02a013c07dd00e2e55409701b807c03001780b401d69825e0c0040017807c030010007c01da5039f8030010007d03881b80a003e01800b40414107802000e4071037014007c03001780b005000eb4c14006002000f203e01d80c0041e00c004001c40dc05001f00c005e02d010003ab815807102080c74a0fc05602a00f96980aba508802b00e2049018008002200ee820fc03e74107c01e2d815004101c8066e8869416c0a802080e74a07203501980c802c0145a62aa04400a0030016808002200e8003f41f20f607202f816e0b4058029414408403c0102000fd07c836017a0b405602a41440a004201f00f0040e4068033c1920ba05782b01560a20470212aa047c12006e02800f806002f010004401d2005802800e006e03000f806402200e00452023c06802f01600a004901f008003e007,0x1bee1bbe1b721ad81aa61a691a0319831944189d186117c9177016f2167f15ff153e14b313f2135812db121c11df115210b8102b0f910f450eee0e470e150d950d590cd90ca90c120b850b460ab90a6d09f0097d08fd087d086707dd073806c5062e05f205b5059d052c050704e204a6045a0403039002de022c01a20115008b0000)) else (if page < 15 then (0x36609001d00d8021b305600e806c02cd283901a00b005782801235501e008003701a00a003e01800bc04001100774036286941c806e02f00f806002f016808003e00ece05d00e803e00fd284001820be05982c015a0a0d284001820be05802a414007c03c69425c0e403701680ac03e01800bc05200ed282b80b40560177802b8082031d285001800ae054020007c030010007c01fe00e4067830015c09003f81b80bc030010007f4a14105702000fe06e02f00f806002000f803b4a14006002b815208003f81b80bc03a01800b004001f00756a057024003e00ff006002e815c0a903f81b80bc030010007c01d97834a0ba02080f40514007d03c01800be05d82a810006e02f014007c030014808003e00ed2833815002800f803e800fe078030017407f03701780a0030014808003e00ead40ce048007c01fa507783901be0be05e82ec15e0a805002474a0ce05600b003e00fd6217104001fc0dc05401f008003e00e8f830010005001f00c0052025010004401dde0df067032c17c0b0057829bf81f60ef06f82eb8185c01e008003d81dc0dc05001800a30010007f03e81b80bc03e01d80c0041c0c2e00f006402b01000790370140061fc0c005d00fc03fe0070d284001c80c105f02f0123bb8d8a1a504001f40c205002780c0040011b4c16004001f40c205902b814009e020ddc6c50d282000f2061028013c060020008eee362858010006102c014009e020c441a50880140060020008803b4a0de05f027c12369818008003c81d40c205e02800c005a020008803b771b1434a06102780f806002000f8047b81c80be05802bc1520a50476ee36281840be01fddc6c52d3018409e03e01800b404001f008eee362969823c04f01f008003e00eddc6c52d304780bc03e010007c01da50720304162091d2833c1820be04ff7039017c0b005782b414a08eddc6c508882000dc06102f014009e02000e803a000c205e02800f406002000e804401dfa0eb05d82c015a08cd283b81c80d006782c015e0a804c024411c02e0130043901be0dc068033c15e0ad055829412208c044ff03b81800b605802bc14c09e0477f03c01c80c105782a413e0910476ee36281fc0c205fddc6c52aa02000fe06e030814009e03e010007ff81e00e405f02e016e0b005782a411c088e807203601920c604440017c0b80568294140040d9869425c0e403700f806002f014803ae88694058028,0x1b721b351af81aa11a071960192418c0184f17c41787175816cd1636159e14df14a0140913bd12e4129a11e811a9111e10d410540fc90f660f2a0eaa0e2d0dad0d710d5c0d050c780bf80b6b0af80a920a5509ae092e08cb088c07ff078c071906dc069f063c05a2052504dc042a0393032302b3027401da0150010700b000320000) else (if page < 16 then (0x34e03c01c80dc068833c1580ab05082400da02dd284e40f807803200e806d7104001fc0dc06102f01740b60500278120068018e821a506082f81600a905001f00f1d042020c103e01e34a06102d01640a804f00e004401f600a703c01c80ce054824010007c03701a80d206403081780a004f02600a00417e04001fc0f007203701a40bc05d02c80f806de00ce05f02a40c205100f6940f807503201840b405902a00738b85c01e00c004001b80c205e028013c07403601800b40500200076942c014e04001b80d406903201840bc054028013c04000ef006001fc0dc06102f014007c03001680834a171067024010006e03081500a0030010003b381200710308146d3058010006102f014009a0490106b10d282000fe06e03081500a004d01f008003e00ed601a5067007c01fac42fe08003701840a8050027808001da502a80e806da50bf82000c205e02800f804001f0076941c80be05d82e016e0b0057829811c089d6208003f81b80c2054028013c07c0200076ee36281680ade00e406702f815e0a904882380c20510176941c80d0060824411da5072033c17c0af048f802b812007f03701840a803e01800b404001f0076941c80cf06082f815fac425e08003f81b80a803e010007c01dc5c2e01010780304122080037014006002d01478039019c0b005002440c20510175380e406e02f01680a805002780880360170077f03c017c0600105f810007f03e81b80b603e00fe941ca07f01f807e000ee05f02cc15e0a50500244081d00e2e12e07801b80da06901800bc05a00ed906941740b3d282f81760b705802a413e0910207802b8120031f004001b80a003e01800bc052020008803bc01c80ce057027812008003f80c004001ef006002b813c09004001b807c030010007b4a0ee07202f81600af04762207802b806202fc441a5032ecc15c07f01f807f3015807d03881b7b81c80de068033c14a08ef007483901900a8053dfc1e00c004001b80a003e01800a4041e00cf06002a012007f03700c0058028010007fb81c80de068033c14e08e0427803901800ac04801fc0de05001800a004001ff007683901980ac055e2207802b806202cce057007c01fe00e406701fc0dfa5077039017c0af048ff03c01c80e006082f81600af050027c1234007e83c01de0e406002f815e0a804f024411c07f028008003d9c0cc026007c01fb305400e806c028,0x1b461aac1a5519b0193d18fe188d178d16f5169f162e15531494140a1372133612c3121c11dd115d112d10af10240f970f650edb0e910e470da30d590cd90c3f0bcf0b370afb0a970a5a09e9095c092c08bb088c0802077806ee06970658063305f605ba0564051b049d040603a3030c02c302840255021901cf01450079003d0000) else (0x6b10d283c01c80de06782f815e0ac052828812008e03f81e00e206102f01500a003001600a00417007802000ca0500187f03c01c80be05601fc05a0280106b12d415fc2c008003e81840bc0540280082f808003f81f40d806102d80f34a0e4067830417c02e00f74235883bc1c80de068033c19a0c904701fc0f607703201534a0cf05f027c123ac40fe06102f8152d3050018008003f80dc06002d01065e0d285001800ba04001fc06002801078033c18008fd6205a02b0153a01c80d8068833c192088,0x61f04e9049f042f03a2033e02e7022601e901aa013700b7008800560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1038 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3971 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000001001040008000400090240001400081020002401100000001110100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3972 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3972 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3972 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3972 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3972 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3972 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3972 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3972 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3972 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3972 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3972 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3972 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3972 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3972 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3972 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3972 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 14, refAt (1024+i.val)<3972 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1038) : refAt i<3972 ∧ rawSeed i=rootMask (refAt i) := by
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
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3972, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1038) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3972, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1038
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ff014fc13dc053f02cb014fc0dc4053f0075014fc14ac053f034f014fc1be4053f0507014fc144c053f0347014fc11fc053f0349014fc0c74053f080b014fc149c053f04f1014fc135c053f05a5014fc1cfc053f0189014fc0ee4053f0479014fc1f2c053f0311014fc049c053f009d014fc12ac053f06c3014fc1d3c053f0393014fc0abc053f07cd014fc1d7c053f029f03b140e4e0e7e039380c480e4e09de039383eb80e4e0c02039383a38180a00eb034f003ac0c7400eb04ef003ac1be400eb0507003ac144c00eb0347003ac202c00eb02cd003ac0f6400eb02cb003ac0dc400eb0421003ac10d400eb04ff003ac13dc00eb0527003ac13c400eb04d7003ac169400eb073f003ac062400eb02bb003ac0ee400eb028d003ac11bc00eb04b5003ac203400eb078b003ac1fbc00eb031b003ac01d4072705ff01c9c17ec0727016d01c9c0c64072702bd01c9c0c440727047d01c9c1f4c0727009301c9c02640727008d01c9c0c540727031301c9c12e40727072103d840af609de02bd821080af6059a02bd81ec80af60b4a02bd81dc80af60ca202bd83bd80af604a6035c80b6c037c02db00e700b6c200c02db00d50243401d60636007583c5801d609de00758166801d607b200758165801d606e200758210801d6086a0075827f801d609ee00758293801d609e20075826b801d6063a007582d2801d60e7e007581dc801d60d5200758083801d6028a007580c2801d6103200758098801d6025e007582e4801d60df6007580b6801d608fa00758188801d60f1200758328801d60ef6007582e3801d604a60075818c801d60f3e0075803a80af6089e068e803ac0af400eb0393003ac0e7c00eb03a1003ac10dc00eb062f003ac180c00eb0621003ac104400eb00750304c0e340c6d05c7818d8171e09de05c781668171e07b205c781658171e06e205c782108171e086a05c7827f8171e09ee05c782938171e09e205c7826b8171e0e7e05c781dc8171e0d5205c782d78171e062e05c780d58171e021605c782de8171e0d1e05c780c98171e075a05c78219813520adf04ef02b7c10840adf02cd02b7c0f640adf05a502b7c0acc0adf035d02b7c066c0e0d027d8152809f6080a027d81ef809f60ca6027d82b7809f604fa045481aec13bc06bb02cd01aec0f6406bb02cb01aec0dc406bb042101aec10d406bb04ff01aec13dc06bb052701aec0aec06bb05af01aec0c5c06bb01ab01aec036c06bb05bd01aec065c0a45034f818e80d3e09de034f837c80d3e0a0e034f828980d3e068e034f840580d3e059a034f81ec80d3e0596034f81b880d3e0842034f821a80d3e09fe034f827b80d3e0a4e034f827880d3e09ae034f839f80d3e0312034f816b80d3e019e034f840f80d3e1036034f829580d3e08ae034f81a780d760f8e035d818880d76024e035d804e80d760fae035d834281ad2069f04f101a7c135c069f045701a7c1cfc069f00cf01a7c202c069f018901a7c13bc069f04b901a7c1e4c069f008f01a7c1b0c069f07d701a7c1ad4069f0025035c400b609de002d8166800b607b2002d8165800b606e2002d8210800b6086a002d827f800b609ee002d8293800b609e2002d826b800b608ae002d839f800b601ee002d807c800b6028a002d834c800b60ce2002d830a800b61032002d8304800b60b92002d81ae800b6069e002d80168171a1037081f040dc13bc1037071f040d4207e0e7e081f816b8207e019e081f818e8207e09de081f837c8207e0a0e081f82898207e068e081f84058207e059a081f81ec8207e0596081f81b88207e0842081f821a8207e09fe081f827b8207e0a4e081f82788207e09ae081f80c48207e0f16081f818d8207e093e081f83f28207e1032081f837d8207e020e081f80608207e0bfe081f82fd8207e0bea081f830a8207e06da081f81b18121a1037073f040dc0b5c103700cf040dc0c74103704ef040dc1be410370507040dc144c10370347040dc202c103702cd040dc0f64103702cb040dc0dc410370421040dc10d4103704ff040dc13dc10370527040dc13c4103704d7040dc0624103704b9040dc20741037081b040fc207c1043078b0410c0c6c1043049f0410c1f94104307d30410c20641043012f0410c020c104300890410c1bec1043077d0410c041c104304d10410c05640bf5081f82778207e059a081f81dc8207e07b2081f82348207e063a081f837c8207e0a0e081f82898207e068e081f84058207e0842081f82d28207e0e7e081f80c48207e08ce081f82268207e0f3a081f83958207e03a6081f80ea8207e0e86081f80a28207e0bf6081f81598207e01b2081f840080c5a0e8704ef03a1c1be40e87050703a1c144c0e87034703a1c11fc0e87034903a1c1cfc0e8706a903a1c14f40e87081903a1c1ba40e870743040fc04bc103f024d040fc0424103f0319040fc113c0d1d081b816b8206e103a081b825c8206e0e7e081b80678206e063a081b82778206e0df2081b82838206e0a26081b81a38206e1016081b81668206e07b2081b81658206e06e2081b82108206e086a081b827f8206e09ee081b82938206e09e2081b826b8206e0312081b83548206e1036081f83c58207e0636081f824f8207e0fca081f83e98207e1032081f80988207e0106081f80448207e0b92081f837d8207e0efa081f80a38207e020e081f82688207e0bfe081f80ba818e2103704ef040dc0b34103703b9040dc0f6410370469040dc119c1035081d825c820760e7e081d806782076063a081d8277820760df2081d8283820760a26081d81a3820761016081d81668207607b2081d81658207606e2081d821082076086a081d827f8207609ee081d82938207609e2081d826b820760312081d8354820760622081d80938207608b6081d8046820760d4a081d833f820760c6a081d831d820760bfe081d82fd8207606de081d81b28121a1037073f040dc0b5c103700cf040dc0c74103704ef040dc1be410370507040dc144c10370347040dc202c103702cd040dc0f641035) (ReplayFast.packedGroup 3 0x5c7804a80c52069f00dd01a7c034c069f048701a7c038c1005029f839c80a7e01c2080280ffc1cfc03ff04ef00ffc0b2c03ff039500ffc0e5c026900758277801d60df200758283801d60a26007581a3801d608420075821a801d609fe0075827b801d6063a00758166801d607b2007582d2801d60e7e007580c4801d60576007581dc801d60596007581b8801d6069e0075803a807fe0a5601ff814f807fe0f1601ff83a8807fe063601ff8378807fe0dc601ff83e9807fe025e01ff8047807fe012a01ff804d807fe013a01ff815f807fe097201ff818a807fe062601ff8188807fe0e4201ff80ff8171e037e05c7820d8171e0faa059a814fc13bc053f02cd014fc0f64053f0421014fc10d4053f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5c7826b8171e0b4a05c7839f8171e031205c781dc8171e05ae05c783d78171e019e05c7802e8171e097205c783e38171e0f1605c7818d8171e093e05c783718171e0fa605c780ff8171e0df605c780838171e0bfe05c782fd8171e053e05c781908171e069e05c783fb8171e063e05c783fc8171e041205c782308171e0b0a05c782958171e0432) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5c781a38171e08fe05c781a48171e08d605c7818e8171e101605c781668171e07b205c781658171e06e205c782108171e086a05c7827f8171e09ee05c782938171e09e2) (ReplayFast.packedGroup 0 0x5c7803a8171e053205c782778171e0df205c782838171e0a26))))))
def a0 : List (Nat × Nat) := [(22,0xb083c015808002f014006002c014008003e011), (58,0x1e00e405f02b00fe06101800b0050020), (182,0x1ac4b4c06102e81640a804d), (255,0x2e00f004001b80ca050), (318,0xaa814e077837c19c0c703701780a004f), (335,0x35896982c008003e81840ba05902a014009e020), (350,0x78039019c0cd05782b014009104701840b202c), (423,0x1ac4b4c07903081740b2054), (430,0xf006883381900b005602a414009104701840b202c), (457,0xe0617007801fc0dc06102f014007c030014008003e00e), (695,0x1e00e8072034419c0c605802b014009104701840b202c), (739,0x1e00e405f02b012007f03080b0050020), (929,0x17007803901a20cf05602000fe07902800c0058028), (1038,0x3c01800ae05601fc0c203001600a0040011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cd009ac0f64026b02cb009ac0dc4026b0527009ac13c4026b04d7009ac1cfc026b0189009ac1f2c026b080d009ac0bfc026b052b009ac049c026b009d009ac12ac026b074f01c94027e09de009f814a8027e0dfe009f837c8027e0a0e009f82898027e068e009f84058027e059a009f81ec8027e0596009f81b88027e0e02009f82938027e09e2009f826b8027e0896009f839f8027e0312009f816a8027e013e013583c5804d606120135824f804d60fca0135840c804d60df601358083804d60182013582ff804d60bf6013582fa804d60c2a013581b6804d606c60486804fc13bc013f044b004fc0b54013f0295004fc1be4013f0507004fc144c013f0347004fc11fc013f0349004fc1bfc013f080b004fc0b34013f03d9004fc0b2c013f0371004fc1c04013f0527004fc13c4013f04d7004fc1cfc013f0189004fc027c026b02ff009ac049c026b045b009ac02ac026b071f009ac14ac026b009d009ac1d3c072500ab8277802ae059a00ab81ec802ae059600ab81b8802ae0e0200ab8293802ae09e200ab826b802ae08b600ab839f802ae024e00ab837f802ae0df200ab8283802ae0a2600ab81a3802ae101600ab80c4802ae0d5200ab825c802ae011a00ab833f802ae0d4a00ab82fd802ae0c6a00ab831d802ae0e3200ab81b28121a013f04ef004fc112c013f02d5004fc0a54013f06f9004fc141c013f0513004fc0d1c013f047f004fc0d24013f02cd004fc0f64013f02cb004fc0dc4013f0701004fc149c013f04f1004fc135c013f073f004fc0624013f06a9004fc14f4013f03b9004fc1f1c013f044d004fc11dc013f04b9004fc1e9c013f01f1004fc079c013f01ef004fc16dc013f009f0055c14ac015704570055c1e5c0157008f0055c1ba4015703950055c0e5c0d8d009f81568027e09de009f837c8027e0a0e009f82898027e068e009f823f8027e0692009f837f8027e1016009f81668027e07b2009f81658027e06e2009f83808027e0a4e009f839f8027e0312009f815d8027e0d52009f829e8027e0772009f82108027e051a009f82338027e0cfa009f833a8027e013e00ab80a2802ae103200ab8374802ae025e00ab815f802ae015601358126804d6047a01358263804d6060e013582f2804d6089e01358095804d60b8a01358347804d60a7601358084804d6048e01358185804d604aa04648095c09fc025703c90095c0eec0b6500ab839f802ae09de00ab8354802ae0a7a00ab8166802ae07b200ab81dc802ae0b6200ab8182802ae096200ab8085802ae0bca00ab8205814da013f03d9004fc0ee4013f05ff004fc17ec013f02b7004fc05b4013f0307004fc12c4013f024d004fc13240959007583de801d605760075839f801d609de00758166801d607b2007581dc801d6102e0075837c801d60a0e00758289801d600ea009f82e38027e013e00ab8157802ae0de200ab823c802ae0f9600ab83e6802ae0d3e04b8804fc1ef4013f0817004fc171c013f0287004fc01d4013f04ef004fc1be4013f0507004fc144c013f0347004fc1084013f0435004fc13fc013f04f7004fc0c74013f073f004fc0624013f02cd004fc0f64013f02cb004fc0dc4013f009f0055c14ac015700ab0095c1e2c0257031b0095c1d44025706e30095c1f4c025701ff0095c023c0257009d0095c17240257005f0320402ae09de00ab8166802ae07b200ab8165802ae06e200ab8210802ae086a00ab827f802ae09ee00ab8293802ae09e200ab826b802ae063a00ab839f802ae031200ab81dc802ae08f200ab83e5802ae0d3e00ab8188802ae097200ab8093802ae013a00ab8255802ae0f9a00ab83ef802ae049e0318804fc1ef4013f0817004fc171c013f0075004fc0a64013f04ef004fc1be4013f0507004fc144c013f0347004fc0b34013f03d9004fc0b2c013f0371004fc1084013f0435004fc13fc013f04f7004fc149c013f04f1004fc135c013f031d004fc1694013f073f004fc0624013f080d004fc1e2c013f031b004fc027c0157069f0055c0c440157047d0055c1f4c015700930055c0264015703150055c1ec40625009f82778027e0f7a009f840b8027e0b8e009f84068027e0842009f81668027e0772009f825a8027e07b2009f82378027e00ea009f818e8027e0df2009f82838027e0a26009f81a38027e1016009f81658027e06e2009f821a8027e09fe009f827b8027e0a4e009f839f8027e0312009f804f802ae0bfe00ab82fd802ae02da00ab815e80c62013f04ef004fc1084013f02cd004fc0ee4013f04b5004fc0a64013f02bb004fc1e1c013f04b9004fc1e24013f080d004fc0c6c013f078b004fc0f64013f05a5004fc12dc013f0731004fc11bc013f031d004fc1be4013f0507004fc144c013f0347004fc202c013f02cb004fc0dc4013f0435004fc13fc013f04f7004fc149c013f04f1004fc135c013f073f004fc0624013f06a9004fc0574013f0103004fc0414013f0107004fc0514013f0185004fc09f4013f01ff004fc1724013f06fb004fc02ac013f01cf004fc064c013f02a7004fc066c013f0253004fc16f4013f04c7004fc0c64013f0283004fc15d4013f0205004fc0c7c013f012b004fc04d4013f0115004fc1a3c013f0149004fc18f4013f009f0301404ae0e7e012b8277804ae0d52012b8095809760212025d82fb80976016e068e8102c0c74040b04ef0102c1084040b02cd0102c0f64040b05a50102c1cfc040b025f0102c1c1c040b03dd0102c13ac040b04830102c0c4c040b020503844064e09de019381668064e07b2019381658064e06e2019382108064e086a0193827f8064e09ee019382938064e09e20193826b8064e0b4a019381dc8064e0992019382d78064e062e019381558064e0356019382bb8064e0b7a0193813f8064e0326025d83088097606a604d480e7c13bc039f078900e7c1084039f02cd00e7c0f64039f05a500e7c0ee4039f04b700e7c2034039f04b500e7c11bc039f035d00e7c15bc039f01cf012ec0974082b0427020ac1054086d) (ReplayFast.packedGroup 3 0x1cf81b88073e0a4e01cf839f8073e031201cf815d8073e096a01cf83988073e0cda01cf83c38073e097201cf80e7808160bfe020582fd80816056e0205814f8081602da0205818680816060e020581308081603520205812980816099202058256808160826020583a580816080e043680e7c13bc039f029500e7c1be4039f050700e7c144c039f034700e7c11fc039f034900e7c1bfc039f073f00e7c0514039f018500e7c04c4039f02c100e7c064c039f06af00e7c1d1c0c01019381668064e07b2019381dc8064e0836019382108064e0ca2019383c48064e0896019380418064e0112019381818064e0602019380eb8064e0ea6019383398170a026b047f009ac0d24026b080b009ac13bc026b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1cf82108073e0ca201cf83c48073e089601cf814a8073e0e0201cf837f8073e0df201cf82838073e0a2601cf81a38073e026a01cf81848073e0f1601cf84058073e0596) (ReplayFast.packedGroup 0 0x1cf82778073e059a01cf81ec8073e077201cf83de8073e00ea01cf804f8073e0836))))
def a1 : List (Nat × Nat) := [(58,0x7f03c01c80be05601fc050020), (79,0x3c01c80be05682400fe06102800c0050020), (85,0x78030015c07f030814006002f01600a0040011), (149,0xa80538284120089), (154,0x1ac4ba00f0072033c17c0a804881fc0c205402800c0050020), (201,0x1a507603901be0be05782b414009103f810407e028), (231,0x3f81e00e405f02bc13e07f02800c0050020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b81b8801ae023e006b8091801ae0dd2006b82ad801ae0692006b823f801ae068e006b8289801ae0a0e006b827d801ae09ea006b8293801ae09e2006b834d801ae09ae006b826d801ae09b2006b8386801ae00d600758295801d608ae00758047801d60e9a07228035c108400d704350035c138400d705030035c143c00d702cd0035c0f6400d702cb0035c0dc400d7047f0035c0d1c00d705130035c141c00d704fb0035c13d400d705270035c1a6c00d704d90035c1c3400d7044d0035c0ee400d704770035c0a4400d705a50035c1e9c00d701e70035c16dc00d701ef0035c07c400d707c70035c12e400d702ad0035c0a3400d706750035c018c00d7006b003ac17fc00eb05fb003ac0adc00eb0071003ac144400eb00df003ac039c00eb07d1003ac0354090d00718126801c6049600718264812b200d702cd0035c0b2c00d700270035c10d400d700f70035c040400d706e50035c130400d706350035c18ec00d706190035c00e400d7036b02f94018e059a006381ec8018e07720063823b8018e08420063821a8018e09c2006380418018e0112006382828018e0a16006380e38018e038a0063821b8018e0856006381248018e036e05e2802fc1ef400bf073f002fc062400bf02bb002fc13bc00bf02cd002fc0f6400bf02cb002fc0dc400bf06a9002fc10d400bf0075002fc0a5400bf044b002fc1c0400bf06ff002fc1be400bf0527002fc141c00bf04f1002fc144c00bf04d7002fc0d1c00bf080b002fc018c00bf006b002fc01c400bf078b002fc0c2400bf06f1002fc017c013f02ff004fc11f4013f06e3004fc1f4c013f01ff004fc024c013f0099004fc1724013f06fb004fc1e04013f0147004fc041c013f04d1004fc17fc013f05fb004fc0a7c013f034f031c4017e0e7e005f83de8017e0576005f82778017e00ea005f814a8017e0df2005f82838017e0a26005f82258017e0e02005f837f8017e068e005f80318017e00d6005f80388017e0de2005f81848017e0f16005f81438017e0312005f81668017e07b2005f81658017e06e2005f821a8017e052e005f804f8017e0a56005f83ac8017e0dc6005f83e98017e03fe005f80478017e0b92005f802f81902013f04ef004fc0b34013f0075004fc018c013f0299004fc1ef4013f006b004fc1e24013f03d9004fc0ee4013f041b004fc01e4013f073f004fc0aec013f0295004fc1be4013f0507004fc144c013f044b004fc1c04013f06ff004fc0d1c013f0071004fc1bc4013f0309004fc1e2c013f080b004fc0b2c013f0371004fc149c013f0189004fc1084013f04b5004fc1cc4013f066d004fc1e1c013f04b9004fc064c013f009f00e7c17fc039f05fb00e7c0adc039f016d00e7c0c1c039f01a900e7c094c039f04c900e7c12b4039f041300e7c1d2c039f0407021b4027e09de009f837f8027e0df2009f82838027e0a26009f81a38027e1016009f839f8027e0312009f83548027e020e009f80a28027e030a009f80ff8027e0d5e009f83008027e013e01cf84018073e029e01cf81c28073e0d1e01cf81da81882013f06ff004fc1be4013f0507004fc144c013f0347004fc202c013f06a9004fc19bc013f0167004fc1884013f03a70347401e607b200798206801e603d60079821b801e6080e04268038c13bc00e302cd0038c0f6400e302cb0038c0dc400e305270038c13c400e304d70038c1cfc00e301890038c0ee400e304790038c1f2c00e3080d0038c0bfc00e3076b0038c14ac00e301270038c12e400e3009d0038c12ac00e307cd0038c0abc00e3024f0038c1f7c060d006b814c801ae09de006b814a801ae0df2006b8283801ae0a26006b81a3801ae08fe006b81a4801ae08d6006b837f801ae1016006b8166801ae07b2006b8165801ae06e2006b8380801ae0a4e006b8278801ae09ae006b8225801ae0e7e006b80c4801ae05aa006b83d7801ae019e006b802e801ae0972006b83e3801ae0f16006b8184801ae093e006b8371801ae0fb6006b83e9801ae03fe006b837d801ae020e006b82ff801ae0bf6006b815b801ae053e006b81a7801ae02da006b8186801ae0616006b83fb801ae060e006b810f801ae04c2006b82c9801ae0b0a006b8163801ae0406006b8317801ae00ce03008031c1ef400c704ef0031c01d400c702950031c1bfc00c706f90031c141c00c705130031c0d1c00c7080b0031c0b3400c703d90031c0b2c00c703710031c1c0400c705270031c13c400c704d70031c112c00c7073f0031c062400c702bb0031c0ee400c7009f0031c0abc00c700cf0031c1bc400c706f70031c11e400c707cb0031c203400c707cd0031c0bfc00c7052b0031c12e400c701270031c027400c704ab0031c1f1400c707650031c189400c7062d0031c18d400c7063b0031c018c00d704870035c01ac00e3035f0038c1b5c00e306070038c01c400f3017f03004018e09720063803c8018e06ce0063836b8018e00c606b0809ac03e4026b0185035a4027e0f7a009f82778027e00ea009f814a8027e0dfe009f837c8027e0a0e009f82898027e068e009f84058027e059a009f81ec8027e0596009f81b88027e0e02009f82938027e09e2009f826b8027e0896009f839f8027e0312009f83548027e086a009f804f804d6026a01cf83c58073e061201cf80e78081605fe0205823e808160dc6020583e98081610320205809880816025e02058049808160132020582e4808160df6020583c080816028e020580838081609a2020582ff808160bf6020580ac8081602ea063880e7c13bc039f007500e7c112c039f07bd00e7c0a54039f070100e7c1bfc039f06f900e7c141c039f051300e7c0d1c039f009f00e7c04d4039f030900e7c1e2c039f073f00e7c0624039f02cd00e7c0f64039f03b900e7c0b2c039f037100e7c1084039f065100e7c106c039f01cf0102c14ac040b07590102c1b8c040b07d30102c04c4040b008f0102c0254040b009b0102c0b04040b04b90102c0c0c040b03010102c075c040b02170102c19cc0b85) (ReplayFast.packedGroup 3 0x6382268018e03120063815d8018e0106006380448018e00c6009f83ec8027e0a26009f81a38027e1016009f803a8027e028a009f82ff8027e0bf6009f815b8027e0566009f80388027e0b62009f828a8027e047a009f84008027e01be009f82f28027e0802009f828e8027e048e0436803ac144c00eb0347003ac11fc00eb0349003ac13bc00eb02cd003ac0b2c00eb0029003ac1cfc00eb06a9003ac14f400eb012f003ac044c00eb010d003ac139400eb0537003ac093400eb03f7003ac145400eb044f029d401ae0e7e006b8277801ae0f8e006b825c801ae00b2006b8166801ae0596006b8014801ae0312006b8210801ae086a006b8270801ae0a06006b8287801ae0d52006b829e801ae07b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14782fd8051e058e014781c58051e06fe0147815b8051e0fa2014780388051e0692014782888051e08d6014780728051e0d2a0147834b8051e0cc206bc804fc1cfc013f04b9004fc0164013f04ef004fc0b2c013f0101004fc0514013f063b004fc00ec025d006382338018e0e7e0063802c8018e09de006381668018e07b2006381dc8018e08ee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14782818051e0a1e014781668051e07b2014781658051e06e2014782898051e0a0e0147827d8051e09ea014782938051e0d360147826c8051e0c02014783018051e0bfe) (ReplayFast.packedGroup 0 0x51e08420147821a8051e09c2))))))
def a2 : List (Nat × Nat) := [(47,0x3f81e00e405f01fc050020), (49,0x7803b01c80d106782bc1540a704f824011808803f81b80c205002080fc052020), (53,0x78039019e0be05782400fe06f0308140052020), (56,0x3b01c80dc068833c19a08c), (58,0x32f85c01e00e4068833c10007f0370140060029), (60,0xef076839017c0b005782b414a08e), (79,0x161078030010006e02800f8052020), (154,0xd6216104001fc0dc05401f008003e00e), (163,0x1a7034a17e0b003b01c80d106782f011808003f81e00dc06102f014007c020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1718270805c6059a017181ec805c60596017181b8805c60a0e01718282805c60a160171827d805c608460171827a805c6099e01718268805c60a4e01718368805c6069e017180c3805c60d6e01718070805c602e201ad8401806b606fe062e8030c11ac00c304ef0030c0b3400c302cb0030c00a400c300270030c1cfc00c306a90030c14f400c304350030c03dc00c301010030c051400c3012f0030c1b3c00c3010d0030c00ec00c3003d0030c044400c306970030c14dc00c306330030c1a5400c303f70030c1af400c3053b0030c0b3c00c3077f0030c113c00c305bf0030c17cc00c306150030c0184035b035500d6c0dac0b9d017f839f805fe0312017f83c5805fe0942017f8035805fe08fe017f81a4805fe09de017f8166805fe0772017f81ec805fe08d2017f83f1805fe0842017f8148805fe0b4a017f8165805fe0052017f81b8805fe086a017f827f805fe09f2017f8294805fe0d52017f829e805fe0f4e017f8248805fe03ce017f80f7805fe03da017f825c805fe0b6e017f8041805fe0112017f83ec805fe02fe01ad80d6806de0a2601b78273806de04ba01b780e3806de038a01b7821b806de0a6e01b78215806de021a01b78097806de0de601b780db809be09ae026f824f8136a036f047f00dbc0d24036f046b00dbc1254036f081500dbc06dc04df06970137c09bc0bbd02358277808d6059a023582d6808d60b460235811a80af6048a04ac812ec1cfc04bb04ef012ec0b3404bb03d9012ec0b2c04bb0371012ec10d404bb0421012ec0b6c04bb04e3012ec081404bb04fb012ec13d40a4d024581ec809160772024580e380916038a0245821b80916048a042a8102c13c4040b04d70102c127c040b04810102c03040da501ad8166806b6077201ad81ec806b608d201ad8210806b6086a01ad8270806b60a0a01ad8285806b6038e01ad80e2806b6086e01ad8215806b6036e01ad82ef806b6082e05e280bfc11ac02ff078b00bfc13bc02ff02cd00bfc0b2c02ff002900bfc009c02ff073f00bfc1aa402ff053d00bfc10d402ff00f700bfc040402ff014500bfc04bc02ff06cf00bfc043402ff003b00bfc00f402ff011100bfc1a5c02ff053700bfc18cc02ff069500bfc1af402ff03f700bfc071c02ff02cf00bfc1dfc02ff053b00bfc0cbc02ff045900bfc16fc02ff05f300bfc113c02ff000d00bfc018402ff036b02e7401ae0e7e006b83f1801ae09de006b8166801ae0596006b8014801ae0842006b821a801ae09c2006b8281801ae0a1e006b81ec801ae06e2006b81a3801ae09d2006b8289801ae0a0e006b827d801ae09ea006b8293801ae09e2006b834d801ae09ae006b826d801ae093e006b83f2801ae0e66006b8254801ae025e006b807b801ae0182006b83f4801ae075a061e801cc13bc00730421001cc0b34007303d9001cc017c00730291001cc1694007302cb001cc00a4007307bd001cc1cfc00730189001cc0aec00730371001cc10d4007304ff001cc13e400730529001cc13cc007306a9001cc14f4007303b9001cc1f1c0073044d001cc11dc007304b9001cc1e9c00730059001cc07c4007301e7001cc07bc007305b7001cc00e400d702af0035c033c00d700cb0035c1bf400d707950035c136c00d704dd0035c0b8400d706e90035c0ae400d704670035c13c400d701ad0035c0b4c00d705270035c13d400d704fb0035c141c00d705130035c0d1c00d7006b00bfc05fc040b01830102c18d4040b063b0102c01b4040b06910102c10f4040b01c50102c0d9c040b04d50102c1814040b0351030b401ae0572006b8172801ae0c02006b8301801ae00c6006b80a9801ae029e006b816d801ae038e05368031c13ac00c708030031c0f7c00c701670031c114400c70241029d400e609de00398166800e607b200398226800e607720039823b800e608420039802f800e60522003982d2800e60f4e003980f3800e60b6e003980f6800e603de003980f8800e60e7e003983e3800e609720039802c800e60f7a003980c4800e60596003981b8800e6086a00398035800e600c6003980d6800e60f320039804f800e6039e003981a3800e60a260039801c808160a0e020583ca8081609f60205815c8081609ea02058300808160a4e0205829580816058e020582788081609ae0205826d8081608ae02058399808160142020583ad81d5a035b02cd00d6c0f64035b044d00d6c0ee4035b047700d6c16dc035b07c700d6c12e4035b042100d6c023c035b008300d6c0224035b02f300d6c0bc4035b042300d6c071c035b01c500d6c133c035b043700d6c10ac035b024900d6c178c035b05e100d6c06d4035b03f100d6c0854035b026f00d6c1294035b046500d6c1174035b020700d6c099c035b01ad02ec4018e00d6006382778018e059a006381ec8018e089a006381dc8018e08ee006382108018e0522006382d28018e0f4e006380f38018e0b6e006380f68018e03de006380f88018e0e7e006383e38018e09720063802c8018e055a006380c48018e051a0063833e8018e0cea006380958018e00c6020583cc80816013e0205801c80816068e01cf80e7808161016020581b98081606ea05f080e7c1804039f060300e7c17fc039f05fb00e7c0e2c039f037f00e7c0dd410050039839f800e603120039804f800e609720039802c800e60f320039825e800e609de00398166800e6059600398013800e607b2003981b8800e60d520039821a800e6084200398289800e60a0e0039827d800e609ea00398293800e609e20039834d800e609b6003980a3800e601e200398076800e60aaa003980c9800e6026e0039809e800e609820039831a800e60c7600398372800e60c320039801c8073e06d605f280c9c13bc032702cd00c9c0f64032702cb00c9c0dc40327042100c9c10d40327051300c9c141c032704fb00c9c13d40327052700c9c1a6c0327002900c9c1cfc032704e100c9c140c032706a900c9c04bc0327011300c9c04340327051700c9c157c0327024d00c9c113c0a21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd80068004609b6001183bf80046102a001182678004609a20011835b800460da20011806e8004601a60011806c800460ff608028006c139c001b04a10006c1cfc001b01890006c17ec001b05ff0006c11fc001b03490006c1e2c001b04ef0006c0b34001b02cb0006c00a4001b03d90006c0dc4001b04210006c10d4001b04ff0006c13e4001b05290006c1aa4001b02050006c149c001b04f50006c13ec001b05090006c108c001b04cf0006c1344001b06d10006c1bcc001b000d0008c127c0023001100d6c135c035b055100d6c2054035b063900d6c0374035b00d300d6c0364035b07fb0401405c609de017183ec805c608fe017181a4805c608d60171839f805c6031201718210805c6086a) (ReplayFast.packedGroup 2 0xd839f800360312000d83c5800360942000d80358003608fe000d81a48003608d6000d83f18003609de000d81668003607b2000d81658003606e2000d821080036086a000d827f8003609f2000d8294800360972000d8041800360112000d83ec8003600c2000d82ff800360bf6000d80b8800360a26000d82738003604ba))))
def a3 : List (Nat × Nat) := [(6,0x3c01c80ce06002400fe06101f80c0052020), (28,0xfe078039019e0be05782400fe020), (48,0x1c0c2c20f0072030012008003f81b80a003a01b00c0052020), (49,0x1d08e066b107703901be0d0067833411c07f03d81900ac054), (53,0x1ac01e00ce04802000dc06102f00c0052020), (184,0x1ac4cbc0f007201fc0dc06102f01740b205001d00d8060029), (191,0x1e00ee072033817c0af04f82400fe06101f80c0052020), (201,0x69c0b803c01a20cf04001fc0dc05a02b0140060029), (231,0xd6217e0b002000fe06e030814007c020), (258,0x6b12d3058010007103701840a805002780a4040011), (282,0x7803b01c80e006e034419c0b7057829c12008c), (290,0x39019a0cb05b82bc14e0a5), (302,0xd6216007802d812008003701840a805002780d8052020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a500bfc1c7402ff007900bfc10d402ff02cb00bfc0dc402ff04db00bfc13c402ff052700bfc13d402ff04fb00bfc141c02ff051300bfc0d1c02ff047f00bfc0d2402ff02e300bfc0b9402ff078b00bfc00a402ff073f00bfc1aa402ff053d00bfc051402ff018500bfc12a402ff06af00bfc180402ff03ab00bfc14ec02ff03f700bfc076c02ff041300bfc14dc02ff042700bfc054402ff017f016d407a60e7e01e983f1807a6094201e983c5807a6031201e98035807a608fe01e981a4807a6002201e980e7807a6030e01e980d781e62002301450008c06bc013d000d839f800360f7a000d801c800360fc6000d8250800360f16000d827780036059a000d81658003600be000d8014800360312000d81ec8003606e2000d821080036086a000d827f8003609f2000d82948003609e6000d8354800360a7a000d800880036001a01e9802d807a609b601e98172807a605c601e98169807a609e201e983aa807a6012a01e9804d807a60a4e01e983bf807a609ea01e98267807a609a201e9827d807a60a0e01e98289807a6068e01e98379807a608fe01e983ed807a6095201e981a4807a608d601e980db807a6020e01e982ff807a60bf601e9840a807a60d6e01e9806e807a601a601e9821e807a601c6080280dbc11fc036f034900dbc187c036f062300dbc0eb4036f053b00dbc0fdc036f053700dbc02c4036f03a700dbc200c036f038d0317400360e7e000d83f1800360942000d83c5800360312000d827780036059a000d81ec800360596000d81b8800360842000d821a8003609fe000d827c800360a52000d82798003600d6000d8006806de08fe01b781a4806de035e01b780a2806de0bfe01b781ba806de0fca01b783aa806de0a5a01b78169806de040a02f480d7c11ac035f04ef00d7c1084035f02cd00d7c0f64035f029100d7c1694035f01f500d7c1114035f073f00d7c0ee4035f04a900d7c04bc035f06cf00d7c0b04035f011100d7c1a5c035f069500d7c1fdc035f021f00d7c1af4035f058500d7c160c035f02d100d7c0f2c035f020300d7c132c035f046300d7c075c035f03cf02e1400460e7e001183de800460072001183f180046094200118277800460842001181668004607b20011802f800460522001182d28004603120011815d800460596001181b880046086a0011827f8004609f20011829480046077200118008806be053201af802c806be00b601af801f806be005e01af825c806be09b601af8172806be08c201af8278806be0a4e01af827a806be09f601af8283806be0a2601af81a3806be08fe01af81a4806be08d601af80d6806be0bfe01af82fd806be102a01af834b806be043e01af82c1806be0fee01af806e806be01a601af821e806be01c6080280d6c13bc035b042100d6c10d4035b02cd00d6c0f64035b02cb00d6c0dc4035b04db00d6c13c4035b052700d6c13d4035b04fb00d6c141c035b051300d6c0d1c035b047f00d6c0d24035b03b900d6c11a4035b04b900d6c1184035b066900d6c0b8c035b04ff00d6c13e4035b052900d6c13cc035b04dd00d6c0a44035b05a500d6c1c74035b007900d6c1e2c035b002900d6c1cfc035b06a900d6c14f4035b010700d6c0514035b027d00d6c12a4035b015f00d6c101c035b043700d6c14dc035b041300d6c05fc035b02db00d6c17a4035b058900d6c0544035b009100d6c0ef4035b054b00d6c0b74035b05e700d6c02bc035b021700d6c0b7c035b05d300d6c160c035b070700d6c08340b01017f8083805fe09de017f8210805fe086a017f8166805fe07b2017f8165805fe06e2017f826d805fe09e2017f8293805fe09ea017f827d805fe0a0e017f8289805fe068e017f823f805fe0692017f8235805fe0772017f8234805fe0972017f8230805fe0cd2017f8171805fe05ca017f827f805fe09f2017f8294805fe09e6017f826e805fe0f16017f80e2805fe0856017f826a805fe0866017f8059805fe0a96017f80a7805fe0292017f8275805fe1006017f834a805fe07b6017f81f1805fe016a017f8101805fe085a017f8170805fe0e0a017f80d8805fe02ae017f813d815b202bf04ef00afc108402bf043500afc0b3402bf03d900afc0b2c02bf037100afc136c02bf04f100afc149c02bf04f500afc13ec02bf050700afc144c02bf034700afc11fc02bf034900afc0ee402bf046900afc12e402bf046100afc19a402bf071d00afc01e402bf073f00afc1aa402bf053d00afc109c02bf01e900afc076402bf01db00afc075c02bf05d300afc160c02bf042b00afc10dc02bf053b00afc1d2402bf02dd00afc083402bf040300afc045402bf009100afc15fc02bf02e100afc0b6c02bf020100afc06bc02bf046300afc166402bf025b00afc19840f650011827780046059a001181dc8004607b200118234800460e7e001183de800460072001183f1800460942001183c58004608420011802f800460522001182d28004605960011801480046031200118354800460a7a001180358004608fe001181a48004608d6001180bf80046001a001180fa8004608c20011803c800460cd2001180088057e084e015f81478057e080e015f821b8057e0a6e015f82088057e021a015f80978057e028a015f82ff8057e0bf6015f81ba8057e056e015f80af806b6029e01ad80a4806b6100601ad8070806b60d2e01ad83fb806b6043e059280afc0dd402bf018700afc18bc02bf054d00afc0e2c02bf037d04014055e09de015781668055e07b2015781dc8055e038a015782158055e034a0157811a816aa002301f50008c13bc002304450008c1aa40023047f0008c0d240023046b0008c1504002307bd0008c1cfc002301890008c0aec002304210008c0b34002301e90008c075c002305d30008c160c002307490008c0a740023020d0008c13b40023057f0008c04440023012f0008c057c002301450008c061c002304310008c17fc002305fb0008c0adc002300d30008c1984002308030008c13440023038b0008c055c0c5d) (ReplayFast.packedGroup 3 0xd81ec8003600be000d8148800360b4a000d83de800360e7e000d80c4800360576000d81658003606e2000d821a8003609fe000d827c800360a52000d8279800360772000d801c800360f16000d8250800360fc6000d8006807a603d2025b814c8096e00b2025b802d8096e007e025b80178096e0972025b826d8096e05ca025b81718096e09e2025b82938096e09ea025b827d8096e0a0e025b82898096e068e025b823f8096e0fa6025b81a48096e050a025b83aa8096e08d6025b82968096e08c2025b80bf8096e0bfe025b82fd8096e102a025b834b8096e043e025b82c18096e0fee025b806e8096e01a6025b821e8096e01c6080280bfc13bc02ff02cd00bfc108402ff03d900bfc0a4402ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e98283807a609f601e9827a807a6007201e9822f807a60f9a01e983c3807a6033a01e98295807a60b7a01e9804d807a60ce6050a801cc0b34007303d9001cc0ee40073041b001cc108400730435001cc1384007304b9001cc18cc00730083001cc0224007302a1001cc14140073050b001cc075c0073067302e14003609de000d821080036059a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e98006807a60ca201e9820d807a60f1201e9803c807a60f7a01e9839f807a6031201e9815d807a6086a01e98270807a60a0601e98165807a606e201e98289807a60a2e) (ReplayFast.packedGroup 0 0x1e98277807a6059a01e98210807a607b201e9802f807a6052201e982d2807a60772))))))
def a4 : List (Nat × Nat) := [(6,0x7f03c01c80be05782400fe020), (8,0x7030b083c01c80be05782000dc05001f00c0052020), (28,0x32f06942800ec06002f81600af056824410007f01f80e0060020), (171,0xf007603901c00dc06703341940b705782b414e090), (175,0xfe07803901c00be05802bc15a0a604f82400fe06d032010007e010), (191,0x16107803901c00ce05f02c015e09f048023810007f03401780a004001f00a404c010), (214,0x16107f03c01c80e006702f81600af04f824010007f03401780a004001f80a404c010), (215,0x38185c01e00e406082f815e0800370140060029), (219,0x1d08d6217e0a7039010007f03701b40c805e02a014009e00e), (244,0x69c0a003f81e00e405f02bc0fe04801f80e0060020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31d829680c7605e6031d81a780c76053e031d810b80c760fee073c818ac0dd4062b02cd018ac0ee4062b0421018ac12e4062b045f018ac11fc062b0349018ac11ac062b0435018ac1384062b03d9018ac0b2c062b0371018ac0bc4062b04e3018ac0254062b04fb018ac1434062b04f5018ac085c062b0527018ac1cf4062b05d3018ac0d3c062b020d034a40c4e09720313827780c4e0f960313828980c4e09ce031381a380c4e09420313816680c4e0842031381ec80c4e0522031382d280c4e07720313832880c4e0836031383c480c4e00f20313816180c4e05960313801480c4e0e7e031380c480c4e028a0313825480c4e043a0313818980c5605ee0315804d80cc2062701850189c041c0627047f0189c0d24062706a90189c14f4062701b70189c0c040627009b0189c019c062700910189c18bc062702f30189c0b1c062703ab0189c075c062702170189c177c0627053b0189c170c062705610189c0fdc062702b50189c14dc0627054b0189c02c41005021d80818087609de021d81668087607b2021d81dc808760836021d825c808760f9a021d82108087608be021d8328808760ce6021d82de80876033a021d827280876043a031381b980c4e06ee060e810ec13bc043b07cb010ec0aec043b02cd010ec0f64043b03b9010ec106c043b04b9010ec1f34043b0421010ec117c043b0651010ec19cc043b05bd010ec0674043b05af010ec0aac043b04e5010ec1324043b0185010ec041c043b0103010ec144c043b04e7010ec0d1c043b04a1010ec1e24043b02c3010ec1cfc043b0189010ec1aa4043b053d010ec0b2c043b0371010ec06dc043b02bd010ec0adc043b021d0189c183c062704850189c182c062705770189c02fc062700af0189c02b40627054f0189c1574062704eb0189c200c062703590189c0eac062703db02a4408760972021d823f808760692021d8235808760576021d80688087601b2021d8275808760d2a021d81ed808760406021d8382808760ba6021d813d80876043a056c815ec13bc057b02cd015ec0f64057b03b9015ec106c057b0421015ec1944057b0673015ec16f4057b019d015ec1394057b07cb015ec0aec057b05af015ec1324057b0513015ec139c057b0347015ec1e24057b0079015ec0b8c057b04ad015ec182c057b0245015ec02b4057b0427015ec13ac057b03db02b1400e60f7a0039815d800e600be00398148800e6001a003980f4800e60a26003981a3800e608fe003981a4800e608d600398277800e60f9600398273800e6094200398166800e60842003981ec800e60b4a003981dc800e60ca20039820d800e60f120039803c800e605860039839f800e603120039821a800e609fe0039827c800e60596003981b8800e6007202bd82ff80af60bf602bd81ba80af6056e02bd815e80c4e09720313822f80c4e0f9a031380d780c4e0f0e031380c380c4e0dc60313817180c4e06020313804d80c4e00ce0313804880c4e0a5a0313831780c4e05e6031381a780c4e053e0313816380c4e042e0313834b80c4e0fee05928180c0b34060303d90180c0b2c060303710180c10d4060304210180c0bc4060304e30180c11b4060304fb0180c135c060304f50180c149c09e102e3828980b8e068e02e3827780b8e059a02e381dc80b8e084202e3832880b8e07b202e3820d80b8e0f1202e3803c80b8e0f9602e3815d80b8e0ce602e382de80b8e033a02e3826480b8e0b5e02e3827280b8e095a02e3806880b8e048a02e3827580b8e084e02e381ed8158a057b073f015ec0624057b04ef015ec1f2c057b04a1015ec17fc057b0375015ec17ec057b0513015ec0d1c057b047f015ec0d24057b046b015ec139c057b0421015ec10d4057b04ff015ec13e4057b02cd015ec0f64057b02cb015ec0dc4057b008f015ec020c057b0089015ec0af405c7052d0171c0bcc05c702f10171c0d3c05c7029f0171c108c05c706950171c1af40d2d02bd815b80af606ea02bd828980af6068e02bd827780af6059a02bd821080af607b202bd82d280af6077202bd832880af6083602bd83c480af600f202bd815d80af6086a02bd827080af6059602bd81b880af6096a02bd839880af604de02bd828680af609c602bd80eb80af60ea602bd827d80af60b8602bd827a80af6035202bd829380af602da05148137c13bc04df02cd0137c0ee404df04210137c194404df04b50137c1dec04df07310137c0f6404df041b0137c1e2404df00790137c1f2c04df06730137c16f404df019d0137c132404df05af0137c12b404df024503a54096e0a26025b81a38096e08fe025b81a48096e09de025b81668096e0596025b80148096e0e7e025b83548096e0a7a025b815f8096e0226025b80868096e09ca025b829b8096e033a025b820281c1a03d304ef00f4c0b3403d3042100f4c0f6403d305a500f4c0ee403d3065100f4c106c03d3078900f4c01e403d3043500f4c138403d302cb00f4c0dc403d3050700f4c13ec03d304f500f4c07a404b704b9012dc117c04b70787012dc14ac04b70095012dc026c04b70505012dc142c04b701d7012dc085c04b7067302e1407a6084201e9821a807a60a0e01e9827d807a609ea01e98166807a607b201e982d2807a6077201e98328807a6083601e983c4807a600f201e98270807a6059601e981b8807a6011e01e98041807a6011201e98295807a60a0a01e98285807a6096a01e98398807a603ae01e983a9807a60ce605c2801cc13bc007302cd001cc1084007303d9001cc017c00730291001cc1694007303b9001cc003400730651001cc106c00730789001cc01e4007302c3001cc0b2c00730029001cc1ef40073073f001cc0624007306a9001cc14f400730101001cc05140073012f001cc044c0073010d001cc00ec007301e9001cc0d1c0073047f001cc0d240073046b001cc06bc007306cf001cc14dc007304b9001cc00e404b70697012dc0fdc04b7008f012dc139404b7053b012dc1e1404b7044f012dc12d404b70515012dc094c0ef5) (ReplayFast.packedGroup 3 0x3d9001cc0b2c00730371001cc1aa400730347001cc13a400730513001cc141c007304fb001cc13d400730527001cc14ac0073069b001cc1f7400730617001cc181c0073067903df400be0f7a002f8277800be001a002f83e5800be0942002f8166800be07b2002f81dc800be0836002f8210800be0ca2002f802f800be0522002f82d2800be0e7e002f80c4800be0576002f821a800be09fe002f827c800be0596002f81b8800be03d2002f8289800be068e002f8273800be08fe002f81a4800be08d6002f801c800be00b2002f801f800be006e002f80178024609720091822f802460f9a009183c3802460626009182ff802460bf6009181ba80246056e0091817180246062a0091804d802460122))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9182108024608be009182228024607b20091820d80246086a00918270802460596009181b8802460a0e009182858024609f6009183398024604060091827a802460b8600918382802460a4e0091829580246042e009183fb802460d360091809a8024602ca0774801cc128400730421001cc10d4007304e1001cc140c0073050f001cc0b340073) (ReplayFast.packedGroup 0 0x91823f80246069200918235802460d2a00918166802460772))))
def a5 : List (Nat × Nat) := [(23,0xfe078039017c0af03f814007e020), (28,0x6b00d2853823c0ce04f02000fe06e030814007c020), (72,0xd6265e0d285841d80ce06082f81600af05682a813c09104001fc0f607803700f806c020), (244,0x19781fc0f0072038017c0af05402440fe03f), (270,0x65f0b083c01c80be05b82bc15a09103f81b40d00640308140080008), (301,0x65f07803bc1c80d806882440d2029), (311,0x1e00e4070037017c0b705782b413e091), (350,0x65f0a403c01c80dc06882f816e0af056828012206803081500a0008), (384,0x34a0b604f013c06c00f), (393,0x65f0b083c01c80be057827812207f03401840a004001f80a404c008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f90036c14a400db04f30036c1d8400db009d0036c1e8400db05010036c0b6400db04750036c133c00db04d10036c13d400db04d70036c1b4400db05270036c04dc0901006181ba8018609de0061838f801860d520061829e801860e7e00618166801860596006180148018608fe006181a4801860dd2006182358018603120061821080186086a0061827f8018609f2006181ec8018606e20061801780186102200618169801860a5a006182678018609a20061827880186069e0061835b8018609ae0061822d81b82002704ef0009c0054002700170009c1114002706a90009c14f40027073f0009c0b34002702cb0009c00a40027047f0009c0d24002706e90009c11ac002707af0009c1084002703d90009c0a44002705a50009c0624002703b90009c03dc002701450009c0614002704a90009c04bc002706cf0009c0434002701110009c1a5c002705370009c1a54002707f70009c0fdc002706bd0009c14ec002707a10009c0eac0027002f0009c1284002707ab0009c18bc002704610009c019c002707050009c080c002703250009c0b6c002704590009c004c065d002f8408800be0e3e002f8049800be0132002f8179800be084602f0800bc13bc002f06a9000bc14f4002f073f000bc0b34002f02cb000bc00a4002f047f000bc0d24002f06e9000bc11ac002f07af000bc0624002f03d9000bc0dc4002f0435000bc1084002f04b9000bc129c002f008d000bc020c002f0089000bc1404002f032b000bc0c9c002f0061000bc13d4002f080b000bc108c002f05ff000bc17ec002f0527000bc133c002f04d1000bc0d3c002f06d1000bc1adc002f013d000bc05dc002f00e9000bc18cc002f006d0243400560f5e0015839f8005603120015827780056059a001581ec800560596001581b880056086a0015821080056068e00158289800560a0e0015827d8005609fa0015827a80056024e0015804680056013a0015825c800560a560015838f800560942006a8006c13bc001b04210006c0b34001b03d90006c017c001b02910006c1694001b07bd0006c0aec001b073f0006c10d4001b04e10006c140c001b03b90006c0a5c001b000d000ac1e24002b07cb000ac1944002b041b000ac01e4002b0015000bc0abc002f00cd000bc1bc4002f0453000bc1f04002f0517000bc06a4002f05a7000bc0f24002f0195000bc118c002f042b000bc0f44002f01d902e1400560f7a0015827780056001a001583e5800560942001583c4800560586001581668005607b2001581dc80056083600158210800560ca20015802f800560522001582d2800560e7e001580c4800560576001581658005606e20015821a8005609fe0015827c800560a5200158017800560122001582ff800560bf6001581ba8005602e60015823f80056039e001581a48005608d6001581718005608be001583e6800560f0e0015818e8005609ea0015827d800560a0e001582898005609ce001583e9800560662001582968005608da0015800a8005e002e035d826b80d76102a035d834b80d76043e035d839e80d760fee035d806e80d7601a6035d82a980d7601c608028198c11fc066303490198c11ac066303750198c0d3c0663029f0198c1a5c066307f70198c087c0e79031d81ba80c76059a031d81ec80c760596031d81b880c760a4e031d829580c7609e2031d80b680c760fae031d826b80c760f06031d823680c7604a6031d819b80c7601a2031d806d80c761006031d80718121a05c7073f0171c12e405c7005903cc405ce09de01738210805ce086a01738270805ce0a0601738287805ce0f7a0173839f805ce031201738006805ce0f9601738250805ce0122017382ff805ce06ea0173826c805ce056e017382fd805ce005e01738166805ce07b20173802f805ce0522017382d2805ce077201738328805ce0836017383c4805ce00f201738161805ce059601738014805ce0576017381b8805ce0d52017381a3805ce09d201738289805ce0a0e0173827d805ce09ea01738293805ce09e20173826b805ce05c60173822f805ce0f0e01738295805ce0fba01738385805ce0cee0173833c805ce0fae017381a4805ce0c0201738301805ce08d601738163805ce062a01738254805ce0756017380b980c760abe031d834b80c760292031d810f80c760fee0592818ac04e4062b0143001c40b8e068e02e3828980b8e056e02e381ba80b8e09de02e383e580b8e094202e383c480b8e058602e3821080b8e059a02e381ec80b8e052202e382d280b8e059602e3801480b8e0e7e02e380c480b8e057602e3821a80b8e09c202e381b880b8e0d5202e3825c80b8e00b202e383cc80b8e0c0202e3830180b8e071602e381bf80b8e018e02e3813780b8e0a1602e3803480b8e02a202e3831d80b8e0abe02e3809e80b8e075604a88063c1cfc018f01890063c12e4018f00590063c1e64018f04bd0063c13bc018f04210063c10d4018f03470063c144c018f05070063c13ec018f04f50063c1384018f05030063c143c018f04e90063c1284018f02cd0063c0f64018f02cb0063c0dc4018f052b0063c1f74018f021d0063c01a4018f063b0063c028c018f00c7001c4087609de021d8354808760c02021d81c58087606ea021d83018087606fe021d82ab80876058a021d839f808760fe2021d82f580876025e021d81d380876028606228048c00bc012307bd0048c13bc0123000d0048c1f2c012304a10048c0b34012304210048c0f640123005f0048c0a44012305a50048c0ee4012306510048c106c012307890048c01e4012302c30048c0b2c012300290048c1cfc012301890048c0aec012306a90048c14f4012300f90048c041c012301450048c06140123009f0048c12a4012306010048c180c012304450048c117c012303ab0048c1e1c012300390048c11fc012303490048c00440123053b0048c00fc012300370048c0fdc012301db0048c14dc012301490048c054401230091010ec144c043b021d0171c139c05c703310171c0c040fa5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4630074c08540b2100e182ff8038606ea00e182fd8038608fe00e181a4803860e7e00e1827780386059a00e181ec80386059600e181b880386084200e1821a8038609fe00e1827c803860a5200e1836780386102a00e18070803a601d2017183f2805c60fea04da8048c13bc012306a90048c14f40123073f0048c0b34012302cb0048c00a40123047f0048c0d24012306e90048c10d4012304210048c141c012304fd0048c024c0123009900b8401860e7e006180c48018609de0061838f8018605ee00618405801860bfe00618030817ea00db04ef0036c1aa400db053d0036c1cfc00db02cd0036c0b2c00db00290036c1ba400db07af0036c0f6400db03710036c108400db04350036c13fc00db) (ReplayFast.packedGroup 2 0x34e06ea00d3839f8034e031200d382778034e086a00d380888034e01ba00d38069805c601b201718097805c60ff608028074c0b3401d301ed0074c07bc01d301f10074c1a5c01d304450074c0ee401d304210074c1a5401d307f70074c1af401d307050074c164c01d302d10074c080c01d3020b0074c132c01d3))))
def a6 : List (Nat × Nat) := [(6,0x3f81e00e405f02bc0fe020), (9,0xb083c01c80be05702400fe06102800fc052020), (10,0xd600f005f02b812007f03080fc052020), (11,0x35883c01c80c005702400fe06102800fc052020), (23,0x1b30d2839019e0c105f01fc07e01e), (48,0x35885801e00e4067830417c09003f81840a003f01800a404001e), (54,0x38183c01c80ae04802000fe05001f80a404001f), (72,0xd6265e078039015c07f03081780ba05902800fc060029), (99,0xd600f0067030013c07f03701840ba05902800f8052020), (105,0x6b107801fc0f206e03081780ba059028013c060029), (112,0x35885801e00e4067024010007d03701840bc05002780c0052020), (116,0xe821a506e030417c0b105682800f8078), (270,0x5f81e008003f81e00dc05e02e81640a004f01f00d806000e), (369,0x17f078030010006e02800f8052020), (394,0x35806942e20ce04f02000fe06e030814007c020), (408,0x358969834a160072030417c0ad04882000c205d02c814009e020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9581658025606e20095821080256001a0095821a8025600be0095839f802560f7a0095815d802560522009582d2802560026009580488025602660095804e8025600a6009582808025609ea00958293802560a26009581a3802560656009584058025608fe009581a48025607720095822f802560e42009582228025600520095807480256031200958354802560a7a0095823c802561022009583e680256012a009b804d805de049e01778128805de064e01778192805de0a2a01778272805de042e017783f0805de0e7a017782e9805de028a01778101805de040201778254805de0afe01778231805de022a017780d3805de0e2e053a804ec144c013b0347004ec11fc013b0349004ec11ac013b04ef004ec0b34013b03b9004ec1084013b0013004ec0244013b045f004ec1c84013b0445004ec0b2c013b0029004ec03a4013b03d9004ec0a44013b05a5004ec1cfc013b0189004ec0dc4013b0435004ec027402ef04a100bbc139c02ef017300bbc051402ef05ff00bbc17ec02ef00d300bbc0cc402ef069500bbc149c02ef04f500bbc13ec02ef050100bbc024c02ef009900bbc142402ef04e300bbc085c02ef020302e9405ce08d601738277805ce084201738166805ce07b201738148805ce0b4a0173839f805ce025e01738367805ce02220173834b805ce0fee0173810f81cf2013b0513004ec0d1c013b0091004ec13bc013b02cd004ec0b2c013b0029004ec03a4013b0013004ec1cfc013b0189004ec0f64013b03b9004ec0dc4013b0435004ec1084013b0479004ec2034013b07cd004ec093c013b0251004ec01d4013b0515004ec1394013b0145004ec05c4013b00f3004ec027402e707e100b9c140402e704f50293405c608420171821a805c609fe0171827c805c6059a017181ec805c60596017181b8805c60a5a0171817b805c6101607e08099c13bc026702cd0099c0ee4026704210099c117c026707210099c1114026704350099c1384026703d90099c0b2c026703710099c141c026704fb0099c13f4026704f50099c0274026700930099c02640267052b0099c14140267050b0099c085c026704230099c1cf4026705d30099c133c026702030099c08040267057f0099c118c026702790099c069c026701b302c8403a60e7e00e98277803a60d5200e9829e803a6086a00e98210803a6024e00e98374803a609fa00e981a4803a60a0e00e9823f803a6068e05128048c004c0123073f0048c0624012304ef0048c0b34012303d90048c0b2c012303710048c10d4012304210048c12e4012304a70048c1dac0123008d0048c023c012300830048c1404012304fd0048c0cac012302ef0048c0c9c012304f50048c141c012307310048c2034012304230048c149c012305130048c0ae40123078b0048c139c012304cf0048c1344012303470048c11fc012303490048c11ac012306d10048c0514012305ff0048c17ec0123034f0048c0a7c0d6d001382778004e059a001381658004e00520013839f8004e03120013815d8004e07b2001381b88004e08420013821a8004e09fe0013827c8004e0a52001382798004e0d520013829e8004e0f5e0013800980246055e0091806480246019e0091806580246019a009183f1802460dfa0091826d8024609ba009181728024605b20091816f8024605c2009183748024609e2009182938024609ea0091827d802460a0e0091828980246068e0091840580246012200e98074804ce0e3e01338169804ce0ec206dc8074c13bc01d306a90074c14f401d3073f0074c0b3401d302cb0074c00a401d306e90074c1ebc01d304210074c0f6401d302910074c169401d303b90074c1bb401d304c30074c1d9c01d307a90074c119c01d306750074c037401d301810074c060c01d301870074c1b3401d306350074c18ec01d302a10074c00c401d3003b0074c18ac01d301330074c0a4c01d3035b0074c0b0401d305c30074c069409a500dd830080376101e06028048c02340123009d0048c12e40123071f01694004e0f5e001382778004e059a001381658004e00520013839f8004e0312001381ec8004e06e2001382108004e086a0013827f8004e09f2001382948004e09e6001383548004e0a7a0013800980246002e00918030802460a0e0091828980246068e0091823f802460692009183748024600da009180e78024602fa009180c080246030e0091825480246025e0091808680246007a00918019802460a6e009181fb802460a76009181d7802460c560091816c8024608ea0091830a8024609ae009183b080246093e009184088139a00db04ef0036c1aa400db053d0036c1cfc00db02cd0036c0b2c00db00290036c11fc00db03490036c1ba400db01890036c03f400db01450036c061400db04a90036c04bc00db010d0036c00cc00db05370036c0fdc00db053b0036c0eac00db03af0036c180400db062b0036c0cac1015006183d7801860e7e0061827780186059a006181ec801860596006181b880186086a006182108018609f60061827e8018609ea00618093801860a4e006182788018609ae0061826d8018608b607ac800bc13bc002f02cd000bc0b2c002f0029000bc1cfc002f0189000bc1aa4002f053d000bc0054002f0507000bc144c002f0347000bc11fc002f0349000bc1ba4002f02e3000bc027c039d001583d7800560e7e0015827780056059a001581ec800560596001581b880056086a001582108005609f60015827e8005609ea00158093800560a4e00158278800560db60015826b8005608b604da8009c1ebc002704ef0009c1084002702cd0009c0f64002702910009c1694002702cb0009c00a40027073f0009c0624002706a90009c14f4002703b90009c00540027047f0009c0d240027046b0009c1ba4002700170009c1114002700130030c01b400c300610048c1284012307ab0048c17fc012305fb0048c1184012302b70048c024401bb0513006ec139c01bb00e1006ec1a5c01bb00d3006ec087c01bb07f7006ec03a40b05) (ReplayFast.packedGroup 4 0x42b04ef010ac1f34042b02c1010ac144c042b04e7010ac0d1c042b047f010ac0d24042b046b010ac0b34042b03b9010ac1084042b045f010ac1c84042b03d9010ac1694042b073f010ac1aa4042b053d010ac0acc042b0201010ac1394042b0253010ac0674042b0515010ac16f4042b0119010ac0454042b01f3010ac0684042b0697010ac14ec042b073d010ac134c042b03f7010ac09ec042b0653010ac1604042b02a503834080609de02018398808060f9a0201823f8080606920201823580806059a020181dc8080608420201822f80806088a0201815d8080607b2020181538080601a20201806d8080601b202018264808060b5e0201827580806090e02018291808060d2a020180d48080607b6020181f180806051602018105808060cc602018216808060e0a020182158080604f6020181e2808060ada04ac80d2c0a14034b051300d2c139c034b034700d2c0aec034b02b700d2c026c034b017700d2c1394034b025300d2c0674034b051500d2c16f4034b00e700d2c069c0a490177823f805de069201778277805de0d520177829e805de059a017781dc805de054e01778305805de090a01778264805de0b5e01778057805de015a0177826a805de03520177829b805de09d6017781db805de095a017781fb805de07b6056a804dc144c01370347004dc05b401370515004dc094c013704e5004dc0344013700db004dc200c013700e302434025609de009581668025607b2))
def a7 : List (Nat × Nat) := [(9,0xf007202f815c09003f8184052020), (10,0xc440f006002b812008003f80f8052020), (11,0x3c01c80c005702400fe06102800f8052020), (48,0xc440f0057024010007f02800f8052020), (54,0x1ac42c20f007202b80fe06102800f8060029), (72,0x3c01c80c005f02b80fe06102800fc052020), (74,0xfe078039019e0be03f814007e020), (77,0x32f96981a209103081740b2054), (78,0x32f83c01c80be05701fc0c205001f80c0052020), (110,0xe846b10bf03bc1c80de068033c19a0c904702000fe06e03201780a803e), (116,0x1e00e405701fc0de064), (153,0x32f03f81e00e4070030417c0ae05682440fe03f), (184,0x35886942c009e04001fc0c2050026812404001e), (185,0x38185c01e00e406082f81220800370140060029), (187,0x6b12aa05201e00ec07203801b80d106702b412206803201600a8050027812401e008), (210,0x65f2d315502900f007603901a20ce05802b414009103401900c205d02a014001e008), (256,0x35896981e00ec07203381820be056827c12208e03081640a8049), (266,0x65f2d3155029c0f007203381820be054027c12208e03701b40c806102f01640a8050)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b8348804ee05e6013b834a804ee084606bc804ac1084012b02cd004ac0f64012b0291004ac1694012b02cb004ac00a4012b03b9004ac11d4012b032b004ac1b9c012b02ef004ac135c012b080b004ac0404012b00a3004ac060c012b06eb004ac1804012b0603004ac0254027705fd009dc0adc0277038b009dc200c0277051d009dc0e1c0277023f009dc1814027705ab009dc0a2402770359009dc07ac027705e30269402560c0200958163802560c06009581668025607b2009581658025606e20095821080256086a009582808025609ea009582938025605de009581958025608fe009581a48025608d600958354802560a7a009581bf8025609d6009584018025607b6009583dd802560722009580b58025602ce0095834b802560c0a00958193802560a760095810d8025606a2009581b080256087e009580ee80256090e00958140802560bbe00958145810a2007f02cd001fc0f64007f02cb001fc0dc4007f0435001fc1084007f04fb001fc13f4007f04f5001fc149c007f00910295400de08420037821a800de09c200378281800de0a1e00378166800de07b200378165800de06e2003781a3800de09d200378289800de101a00378283800de09f60037827e800de09ea00378293800de0122052a801ac13bc006b02cd001ac0b2c006b0029001ac03a4006b0013001ac1084006b03d9001ac0a44006b05a5001ac1cfc006b0189001ac0dc4006b0435001ac0254006b0177001ac1284006b013b001ac141c006b0513001ac0d1c006b04e7001ac0684006b0053001ac00fc006b0037001ac00d403e7050100f9c02b403e704f500f9c17fc03e705fb00f9c149c066101a1809d806860a0e01a1828980686068e01a1823f80686069201a180098068609de01a1816680686059601a180148068601d201a1804a806860e7e01a180c48068600da01a180b980686030e01ce809dc05dc02770013009dc13bc027702cd009dc0b2c02770029009dc03a402770095009dc009c0277073f009dc062402770421009dc10d4027704e1009dc140c0277050f009dc0f6402770371009dc13ec0277078f009dc13f4027704f5009dc149c027704f1009dc1a6c027704d7009dc13640277013b00d0c13a40343047f00d0c01b40343034900d0c073c0343018700b9404ee0e7e013b80c4804ee09de013b823e804ee0cee013b833c804ee0fa2013b83b7804ee0692013b809d805ca02ef001300bbc13bc02ef02cd00bbc0b2c02ef002900bbc03a402ef009500bbc108402ef03d900bbc0a4402ef05a500bbc1cfc02ef018900bbc1aa402ef053d00bbc0ee402ef037100bbc10d402ef047900bbc203402ef07cd00bbc093c02ef025100bbc02bc02ef050700bbc144c02ef051500bbc139402ef034700bbc11fc02ef034900bbc11ac02ef00bf00bbc014c02ef050100bbc0cac02ef04f500bbc202c02ef052700bbc1f8402ef014500bbc061402ef04a900bbc180402ef060300bbc0eac02ef011900bbc14ec02ef069700bbc0fdc02ef021f00bbc14dc02ef073d00bbc05240fed00bf8289802fe068e00bf8277802fe059a00bf8165802fe005200bf8074802fe0e7e00bf80c4802fe00ea00bf8036802fe030e01ce8057c13bc015f02cd0057c0b2c015f00290057c03a4015f00270057c1cfc015f01890057c0f64015f03710057c10d4015f04210057c13ec015f078f0057c13f4015f04f50057c149c015f052b0057c13c4015f00f30057c135c015f04ab0057c1f5c015f009d0057c0d1c015f006d00e7402760e7e009d8277802760842009d821a8027609c2009d8281802760a22009d828b802760226009d83f080276028a012e804ac1cfc012b0189004ac13bc012b0421004ac10d4012b04e1004ac140c012b050f004ac0b34012b03d9004ac0b2c012b0371004ac12e4012b02e3004ac027c012b076b004ac073c012b04bd004ac0d1c012b0513004ac141c012b04fb004ac13f4012b04f5004ac149c012b04f1004ac135c012b0091004ac14ac012b0731004ac2034012b02b9004ac13a4012b05ff004ac17ec012b047d004ac1b640439009182788024609ae009181658024601e600918255802460d56009183b2802460c4a00918018818ea011f07bd0047c017c011f000d0047c004c011f04ef0047c1084011f02cd0047c0f64011f02910047c1694011f02bb0047c1cfc011f03b90047c0244011f02af0047c0324011f008d0047c12e4011f01330047c1f34011f05130047c11e40de1008d80468023e011e0095819480256101a02ee8048c1ef40123005f0048c0034012300130048c13bc012304210048c0b34012303d90048c0a44012305a50048c1cfc012301890048c0aec012302cb0048c0dc4012304350048c0244012b0133004ac144c012b0347004ac0274012b0053004ac00fc012b0037004ac00d4012b0501004ac0cac012b04f5004ac202c012b0527004ac0254015f04e70057c02b4015f05ff0057c0cc40bf500ad8289802b609ce00ad8277802b6059a00ad81ec802b6059600ad81b8802b6084200ad821a802b60a0200ad827a802b60a4e00ad81a3802b6065600ad8405802b608ea00ad826b802b608fe00ad81a4802b608d600ad81dc802b608be00ad8390802b6005200ad8074802b6052200ad82d2802b60e7e00ad80c4802b6057600ad8354802b60a7a00ad80ae802b6020600ad8083802b6028a00ad80c2802b6095200ad8160802b6036e00ad8142802b60f1a00ad83e6802b605de00ad8398802b6034a00ad810a802b6015a00af8272802be04a600af80ce802be0a2a00af82de802be023200af808a802be03e600af80d0802be0a7600af839e802be09a600af81fb802be0fee00af8329802be0a6e00af81d3818f2015b02c10056c040c015b04ef0056c0b2c015b03710056c1aa4015b02a70056c182c015b060f0056c1214015b01770056c1324015b05af0056c02fc015b00af0056c02b4042f0455010bc0f94042f02ab010bc200c042f0359010bc15dc042f0549010bc0eac0ab9) (ReplayFast.packedGroup 3 0x3103124024608fe009181a48024608d60091821080246059a009181ec802460522009182d280246059600918014802460d520091829e802460d3600918048805de10160177809d805de0202017780c1805de0c0201778301805de02c601778401805de0a3a017781bf805de029e0177811f805de0bfa0177829b805de056e017781fb805de0b560177829d805de04c2017780b080be202c7046b00b1c1aa402c7053d00b1c058c02ef016b00bbc059c02ef069700bbc0bcc02ef053b00bbc0fdc02ef053700bbc052402ef015100bbc1a5402ef02f100bbc108c0d79013b8166804ee07b2013b8165804ee06e2013b8295804ee0972013b8148804ee0dca013b831d804ee0982013b834b804ee00de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23f00bbc17f402ef053700bbc0adc02ef03f700bbc16ac02ef053b00bbc098402ef0161034b4052608d601498354805260a7a014983dd8052602d6014980b3805260d2e01498284805260a76014981fb805260a6e014980a4805de02a20177834a805de09c60177821181af201fb0291007ec0b2c01fb00fd00bbc040402ef063b00bbc1da402ef) (ReplayFast.packedGroup 1 0xbbc03cc02ef047f00bbc0d2402ef046b00bbc1aa402ef053d00bbc180402ef060300bbc052402ef080300bbc147402ef037f00bbc053c02ef))))
def a8 : List (Nat × Nat) := [(26,0x1e00e405f02b80fe06102800f8052020), (27,0x1ac034a0c005f02b812208003f81b80c204e01f00c0052020), (31,0x6220d2830015c09e04001fc0dc06101f00c0052020), (70,0xd282f815c09103f813808203f), (71,0x3f81e00e405f01fc07e020), (72,0x358969834a0e4068033c19a0c0057027811808003f81b80c203e01800bc052020), (74,0x6b10d283901a00cf066830017c0ae04f023811808003f81b80c203e01800b8052020), (78,0x69c2d303c01980c804001b80c205e02800c0052020), (86,0x65f0b083c01c80ce06082f815c09103f81a00c205001c00b8052008), (87,0x62207803901980c805702780fe06102800f8052020), (95,0x65f07803901a20cf05701fc0c205001f00c0052020), (126,0xd285841800ae04001b807c03001780a404001f), (157,0x3a0969834a140060027810003e01800a404001e), (164,0xe066230d285f81c808003f81ec0ee06e032016c07c01f), (177,0xe061a507202780fe07b03b81900b601e), (187,0x358988c34a17e0b003901a00cf06682b411808003f81b80c806102a00f804001f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68d003dc12bc00f7041f003dc195c00f700f7003dc030400f70117003dc1cd400f707f3003dc0dec00f700eb03e8400de09de00378166800de07b200378226800da00bf04ef002fc108400bf0435002fc138400bf0503002fc143c00bf000d002fc0d0400bf04d9002fc146400bf06a9002fc14c400bf0541002fc11ac00bf0349002fc11fc00bf0347002fc144c00bf0507002fc1e8c00bf052f002fc1cfc00bf02c3002fc00dc00bf033f002fc048400bf01250362400de09de0037839f800de0d5200378006800de0a62003782a0800de08d6003783de800de05760037837e800de05d2003781a4800de08fe003781a3800de0a2600378283800de0df20037825c800de00aa00378246800de061e00378166800de07b200378165800de06e200378210800de086a0037827d800de09ea00378293800de09e20037826b800de09c200378281800de0a1e003781a0800de09b2003781dc800de08ee00378395800de0396003782db800de006a0037817d800de0e5200378043800de0e820037822b800de0666003780f0800de03be00378211800de086e00378215800de09a20037811d800de0e5e00378326800de04ca0342801ac13bc006b02cd001ac0f64006b03b9001ac11dc006b000d001ac0c3c006b072b001ac072c006b05b7001ac0754006b01d3001ac0ab4006b073f001ac1aa4006b0531001ac1504006b046b001ac1ef4006b02bb001ac1bf4006b048d001ac0b2c006b01bb001ac1084006b0435001ac1384006b0503001ac143c006b0341001ac1364006b0519001ac0d24006b047f001ac0d1c006b0513001ac141c006b07a3001ac14bc006b0521001ac14fc006b028d001ac119c006b067d001ac19d4006b0037001ac00d400bf05b1002fc0cec00bf0791002fc08f400bf0801002fc179400bf02b3002fc0f3400bf0449002fc106400bf05f1002fc118c00bf03db002fc0f9c00bf03ef002fc10dc00bf00e5002fc0f4400bf0571002fc193400bf0533002fc09ac0b25003583de800d6057600358006800d6006e00358277800d6059600358166800d6061e003580dd800d607b2003581dc800d608ee00358395800d60396003582db800d6055a00358210800d60cfa00358009800d6051a0035833a800d608ce003580e8800d603aa0035839f800d60d5200358298800d60a8200358235800d60dfa00358174800d606920035823f800d6068e00358289800d60a0e0035837c800d609720035802a800d6091a003581b8800d6086a0035827d800d609ea00358293800d609e20035826b800d609c200358281800d60a1e003581a0800d609b200358126800d604960035801a8017e0672005f82f28017e027e005f809b8017e0052005f83468017e08ca005f828f8017e01a2005f82f88017e056e005f80388017e081e005f821b8017e0af6005f82048017e0476005f82158017e09aa005f81e18017e090a005f82e68017e021e005f813a8017e04e6005f82ca80d0a006f028d001bc13bc006f02cd001bc0f64006f03b9001bc11dc006f02ad001bc19d4006f0421001bc19f4006f0467001bc0c3c006f072b001bc072c006f05b7001bc0a4c006f01d5001bc074c006f073f001bc1aa4006f0531001bc1504006f046b001bc1bf4006f02e9001bc0d24006f047f001bc0d1c006f0513001bc141c006f06f9001bc12e4006f0055001bc1234006f02cb001bc06ec006f0435001bc1384006f0503001bc143c006f0341001bc1364006f0519001bc1e8c006f052f001bc1484006f053f001bc03ec006f0145001bc00d4006f05b1001bc0cec006f04c5001bc1e44006f023d001bc2004006f011d001bc189c006f05e5001bc0f34006f02a1001bc01ec006f075d001bc1124006f0533001bc09c4006f03db001bc0f9c006f0593001bc1274006f026302b8400d6051a00358277800d6059a003581ec800d607720035823b800d6055a0035833a800d608420035833e800d608ce00358187800d60e56003580e5800d60b6e003580e8800d603aa00358125800d60bca00358014800d608ca0035801a800de07d20037812c800de0b3a003781e381292006b024d001ac0ce4006b024b001ac13bc006b02cb001ac0b34006b030f001ac06ec006b0013001ac1aa4006b0531001ac1504006b046b001ac0d24006b047f001ac0d1c006b0513001ac141c006b06f9001ac1cfc006b03d9001ac0ee4006b07ff001ac01c4006b012d001ac103c006b010f001ac10dc006b057b001ac0d0c006b0409001ac08ec006b042b001ac0f0c006b05cd001ac09d4006b027302ca400a607b2002981dc800a6046e0029811c800a6086e002980f1810aa002702830009c0f3c002703c102e0400360f7a000d839f8003609de000d821080036086a000d8270800360a06000d828780036059a000d81ec800360772000d8165800360312000d802f800360052000d80068004e002600358074800d6011e0035801a800de055e00378064800de006e009583e680256050a0095823c8025608de009582748025606520095819e8025605ea009583e28025600a606de801bc1cfc006f0035001bc0334006f00cb001bc0324006f02af001bc13bc006f02cd001bc0b2c006f0029001bc03a4006f0013001bc0a1c006f0421001bc0f64006f0291001bc1694006f0189001bc0aec006f03b9001bc12e4006f06ed001bc1dac006f0037004ac025401fb06f1007ec114c01fb0337007ec144c01fb01a9007ec141c01fb003f007ec12d401fb0731007ec199401fb05a9007ec079c01fb0199007ec065401fb0463007ec10ac01fb01b1007ec178c01fb042d007ec0fac01fb03e30232402560842009581668025607b200958148802560b4a009581658025600520095821a8025609fe0095827c8025606e20095840680256007e00958283802560a2a009580d480256012a00fd8048803f60a5a00fd8079803f601fa01dd80d08077602ee01dd81b98077606ea05fc80d0c0a44034302cb00d0c06040343018300d0c18ec0343076900d0c00c40c49) (ReplayFast.packedGroup 4 0x8f80068023e067e008f81618023e09de008f83548023e0a62008f82a08023e08d6008f81a48023e08fe008f81a38023e0a26008f82838023e0df2008f839f8023e0972008f802a8023e0f7a008f815d8023e091a008f81878023e059a008f81ec8023e0596008f81b88023e0842008f821a8023e09f6008f827a8023e0a4e008f82788023e09ae008f82708023e0a06008f82878023e0682008f826c8023e0a32008f83d18023e0a5e008f81dc8023e096a008f83988023e096e008f815c8023e00be008f80a28023e0286008f839a8023e0bfe008f813e8023e0566008f803d8023e0b5e008f819d8023e0336008f83838023e01be008f80738023e04be008f83e88023e090e008f806b80d0a00f701ab003dc094c00f705bd003dc0ce400f70197003dc036c0a45005f82778017e0d52005f82988017e0a82005f839f8017e095e005f80988017e023a005f808b8017e0676005f83628017e04a6005f808580ce2006f04ef001bc1aa4006f000d001bc14c4006f0541001bc11ac006f0349001bc11fc006f0347001bc144c006f0507001bc1be4006f073f001bc12e4006f0055001bc1ef4006f02bb001bc1234006f030f001bc0b34006f03d9001bc0b2c006f0371001bc1084006f0435001bc13ec006f04f5001bc149c006f04f1001bc135c006f07a3001bc1384006f0503001bc143c006f0341001bc1364006f02e9001bc1bf4006f005f001bc00dc00f7033f003dc127c00f7073b003dc1f9400f7))
def a9 : List (Nat × Nat) := [(6,0x1fc0f007202f80fe020), (9,0xac055828412008d), (20,0x3901ae0cf06382bc1560a5), (26,0x7f03c01dc0e4067830017c0af04f8240050020), (27,0x1fc0f0072030017c0af04800fc050020), (47,0x38b85c01fc0f0068824410007e037014006002d), (61,0x2d303f81a20cd05802a414009104701f80c2059), (71,0x1fc0f0077839019c0c005f02c013e0910470140050020), (208,0xd285fc1800ae04001b807c03001780a404001f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ef001ac1aa4006b0531001ac1504006b046b001ac0d24006b0421001ac10d4006b04e1001ac140c006b050f001ac0d04006b04d9001ac0aec006b02cd001ac0f64006b024d001ac092c006b0071001ac0ce4006b079b001ac1794006b03d3001ac0344006b00d9001ac102c006b03bf001ac1294006b07d1001ac0d0c006b0437001ac1624006b0473001ac081c006b02b5001ac1784006b0597001ac09dc0ad9002182778008608420021821a8008609c200218281800860a1e002180068008606820021826c800860a3200218354800860a62002182a08008608d6002181a48008608fe002181a3800860a2600218283800860f4600218297800860f7a0021839f80086059a002181ec8008607720021818780086006a002183e38008609220021819f800860042007b8174801ee0f12007b820d801ee08be007b8161801ee0e1e007b83e6801ee05f6007b803b801ee0592007b80c5801ee031a0770803bc13bc00ef02cd003bc0f6400ef02cb003bc0dc400ef0421003bc10d400ef06a9003bc14c400ef0541003bc11ac00ef0349003bc11fc00ef0347003bc144c00ef0507003bc13ec00ef04f5003bc149c00ef04f1003bc135c00ef046d003bc138400ef0503003bc143c00ef0341003bc136400ef0729003bc0ee400ef045f003bc1cfc00ef00c9003bc1be400ef030f003bc00dc00ef04af003bc01cc00ef0107003bc1cd400ef05ff003bc01ec00ef033b003bc037c00ef00e7003bc1f4400ef00d50243401ce057e00738166801ce07b200738165801ce06e200738210801ce086a00738235801ce06920073823f801ce068e00738289801ce0a0e0073827d801ce09ea00738293801ce09e20073826b801ce08da0073830f801ce0c46007381d0801ce0d8a0073805b801ce01760073837a801ce08820454801bc0514006f0143001bc1cd4006f05ff001bc187c006f0623001bc0e24006f037d03e8400860f7a0021839f80086001a0021827780086006a002183e380086067e0021806480086059a002181ec80086092200218222800860d5200218298800860a82002182358008606920021823f80086068e00218289800860a0e0021837c80086061e002181658008606e20021821080086086a0021827d8008609ea002182938008609e20021826b8008609c200218281800860a1e002181a08008609b20021828c800860f4600218297800860a420021829f8008607720021802b80086093e0021834680086009a0021801b800860592002180c580086031a002183b8800860a66002181a18008608c200218104800860d7a0021817d800860b0a002182c6800860cb6002181678008605a2002183938008605420021810c80086094a0021829280086066a002182658008607920021800280086004200738039801de037e00778325801de0d16007782cd801de0c4e007782a3801de086e00778133801de04d200778160801de056e00778232801de04da058e801bc03dc006f04ef001bc0b34006f03d9001bc0b2c006f0371001bc1084006f0435001bc1aa4006f000d001bc14c4006f0541001bc11ac006f0349001bc11fc006f0347001bc144c006f0507001bc13ec006f04f5001bc149c006f04f1001bc135c006f049f001bc1ef4006f073f001bc0324006f0445001bc1384006f0503001bc143c006f0341001bc1364006f0519001bc1e8c006f052f001bc1484006f053f001bc0ee4006f0737001bc1cec006f0735001bc0d0c006f0533001bc0acc006f0209001bc09ec006f06bd001bc1dc4006f0585001bc1634006f02d1001bc1184006f0219001bc1494006f02fb001bc132c006f0729001bc192c006f071b001bc04940a6900358277800d60d5200358006800d60a62003582a0800d608d6003581a4800d608fe003581a3800d60a2600358283800d60df200358166800d607b200358165800d606e200358210800d6086a0035827d800d609ea00358293800d609e20035826b800d609c200358281800d60a1e003581a0800d609b20035828c800d60f4600358297800d60f7a0035815d800d60e7e003581dc800d6097200358246800d600aa0035801b800d6006a0077819f801de019200778040801de05d2007783c4801de0ca20077820d801de058600778047801de05f600778394801de08da00778392801de01460077809c801de0c6a0077825d801de00ee07ea8040c12e40103047f0040c0d1c010305130040c141c010306f90040c0b34010303d90040c0b2c010303710040c1084010304350040c13ec010304f50040c149c010304f10040c135c010307a30040c127c010307370040c1cec0103068d0040c03dc010300a10040c1cd4010306350040c18ec010304bb0040c01dc010303650040c1ff40c7d0035801b800d609de00358354800d6001a00358298800d60a8200358235800d606920035823f800d6068e00358289800d60a0e0035837c800d60e7e0035825c800d600aa00358166800d607b200358165800d606e200358210800d6086a0035827d800d609ea00358293800d609e20035826b800d609c200358281800d60a1e003581a0800d609b2003583de800d60576003583e5800d6089a0035801a8020605d20081837e8020605f6008183948020608ae0081839180206004a068c801bc13bc006f06a9001bc0034006f0531001bc1504006f046b001bc0d24006f047f001bc0d1c006f0513001bc141c006f06f9001bc1cfc006f04b9001bc0154006f07bd001bc0aec006f048d001bc0c3c006f0297001bc0b34006f03d9001bc0b2c006f0371001bc1084006f0435001bc13ec006f04f5001bc149c006f04f1001bc135c006f04e1001bc140c006f050f001bc0d04006f04d9001bc1464006f07a3001bc14bc006f03b9001bc00dc010307890040c1f2c010306510040c106c010302c30040c0cfc010307cf0040c023c010302fb0040c1ca401030081004ac021c012b046d004ac1fac012b0145004ac050c012b0735004ac17fc012b061f004ac188c012b0389004ac0df40fa1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4f10003c135c000f04e10003c140c000f050f0003c0d04000f04d90003c1464000f07a30003c14bc000f015d0003c03dc000f01030003c0414000f01450003c1204000f007b0003c000c000f05b10003c0cec000f023d0003c1794000f02a90003c01bc000f03430003c023c000f03450003c0394000f01190003c04b4000f05f90003c1954000f02bf0003c00ec000f003d0003c001c012b0455004ac2004012b0487004ac0d44012b03cd02a1401be0e7e006f80378025602220095831e80256025a009581d280256075206c48047c1084011f06bd0047c023c012b02b1004ac1194012b03e7004ac0fbc0cc1008f835e8023e059a008f81ec8023e0842008f83e88023e0a3e008f815a8023e04aa008f84008023e0802008f821b8023e082e008f83308023e07a605688001c09340007024b0001c0ce4000705e50001c044c000700030047c0a940c15007b8095801ee09de007b839f801ee0d52007b8298801ee0a82007b8235801ee0576007b837e801ee0842007b821a801ee09c2007b8281801ee0a1e007b81a0801ee09b2007b828c801ee0692007b823f801ee068e007b8289801ee0a0e007b83d1801ee0a5e007b8290801ee0a7e007b8166801ee07b2007b8159801ee006a007b82d8801ee0676007b811e801ee1002007b82f2801ee057e007b8200801ee0b02007b8096801ee086e007b808c801ee082e007b8123801ee0a66007b835e801ee0cc2007b81e9815a2006b02b3001ac0a3c006b) (ReplayFast.packedGroup 2 0xf02910003c04ac000f02bb0003c1cfc000f048d0003c12e4000f02e90003c016c000f04ef0003c1aa4000f05310003c1504000f046b0003c1bf4000f02cd0003c0f64000f02cb0003c0dc4000f04210003c10d4000f03490003c11fc000f03470003c144c000f05070003c13ec000f04f50003c149c000f))))
def a10 : List (Nat × Nat) := [(1,0x2900fe07703781a20cf06682380fc07102c0140052011), (3,0x2c20fe07803b81d80e406f034419e0c005e02a814e0a1048023811807e0378184052020), (16,0x3f81e00e405f02bc050020), (26,0x1fc0f007703b01c80de068833c19a0aa054029c14208e04601f80c2059), (27,0x1bb8d8a17104001b80c205e028013c04000e), (57,0x74038b869429c0c104881b80d205e028013c05001f), (59,0x38b83f81e00d106082c012208e04001f80dc06102780a004001f), (61,0x2e00fe07803b81d80e406f034419e0bc05502a014e0a1048023811808003f01840b2030), (64,0x6ee3628694180080030814009e03e01800a0040011), (71,0x6ee36286941fa0f907603901c00d106783301960c905e029c142088)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb002dc1f4400b700e302434016608d6005981a4801660c3e0059831180166075a0059836280166016200598059801660fa20059805c81152007b07bd001ec1cfc007b000d001ec13bc007b0007001ec1f2c007b033f001ec0324007b0789001ec0b0c007b02cd001ec0f64007b03b9001ec106c007b0421001ec1944007b0021001ec0a44007b05a5001ec0b2c007b0371001ec10d4007b06a9001ec14c4007b0541001ec11ac007b0349001ec11fc007b0347001ec144c007b0507001ec13ec007b04f5001ec149c007b04f1001ec135c007b04e1001ec140c007b050f001ec0d04007b04d9001ec1464007b07a3001ec14bc007b02bb001ec12e4007b048d001ec0164007b003d002dc0bec00b70729002dc11b400b70037002dc12a400b7012f002dc043400b706c5002dc14d400b703ad002dc101c00b7061f002dc109c00b700c3002dc075c00b707410392400f60e7e003d8010800f60972003d802c800f60f7a003d815d800f6091a003d8006800f609de003d8003800f60f96003d819f800f60192003d83c4800f60586003d8166800f60772003d8210800f60ca2003d81ec800f60522003d82d2800f60596003d81b8800f6086a003d8354800f60a62003d82a0800f608d6003d81a4800f608fe003d81a3800f60a26003d8283800f609f6003d827a800f60a4e003d8270800f60a06003d8287800f60682003d826c800f60a32003d83d1800f60a5e003d825a800f60e62003d83bd800f60572003d800f800f6028a003d809e800f60bfe003d815b800f604de003d8199800f600d2003d831d800f60c66003d803e800f60542003d81b7800f6066a003d8292800f6034e003d80d981642003f04ef000fc1aa4003f0531000fc1504003f073f000fc12a4003f012f000fc044c003f010d000fc0ce4003f06c5000fc094c003f0115019d4001e09de000782108001e059a000781ec8001e0042000781488001e0b4a000781658001e06e20007821a8001e0d52000780068001e0a62000782a08001e08d6000781a48001e08fe000781a38001e0a26000782838001e09f60007827a8001e0a4e000782788001e09ae000782708001e0a06000782878001e06820007826c8001e0a32000783d18001e0a5e000782908001e0a7e000783de8001e05760007839f8001e0772000781748001e0dfa0007802d8001e000e001f82228007e0f8e001f80fa8007e067e001f824f8007e006a001f83998007e01ee001f80128007e0182001f801d8007e0592001f80c58007e031a001f82998007e0686001f810f8007e0b06001f82c28007e08c2001f814e8007e0796001f81018007e05f6001f82918007e0666001f83968007e0e52001f80008007e003e003d8341800f60c3e003d8217800f601aa003d81c781f420077047f001dc01ac00770735001dc0dec007700eb03e84001e0e7e000780108001e001a000781748001e00b6000782778001e0d52000782988001e0a82000782358001e0f7a0007815d8001e0dfa000781668001e07b2000781658001e06e2000782108001e086a000781a48001e08fe000781a38001e0a26000782838001e09f60007827a8001e0a4e000782788001e09ae000782708001e0a06000782878001e06820007826c8001e0a32000783d18001e0a5e000782468001e000e003b819f800ee093e003b8399800ee01ee003b839a800ee006a003b8035800ee06f6003b807581f42006b0121001ac04940d89000783de8001e05760007839f8001e091a0007825c8001e0042000780068001e05d20007802d8001e09de000783548001e0a62000782a08001e08d60007837e8001e0842000781668001e07b2000781488001e0b4a000781658001e06e20007821a8001e06920007823f8001e068e000782898001e0a0e0007827d8001e09ea000782938001e09e20007826b8001e09c2000782818001e0a1e000781a08001e09b2000781dc8001e089a0007823b8001e0e3a000780f88001e03ce000780f78001e03da000782db8001e000e0035817d800d60e520035822b800d60e660035807b800d6004a003582ff800d60e46003583a0800d6010e00358199800d6038e003580e2800d6086e00358215800d60492003582f1800d60372003580da800d60a360035807181492000f02ad0003c1ef4000f02bb0003c1cfc000f048d0003c0034000f02e90003c016c000f04ef0003c1aa4000f05310003c1504000f046b0003c1bf4000f02910003c1084000f04350003c1384000f05030003c143c000f03410003c1364000f05190003c0d24000f047f0003c0d1c000f05130003c141c000f07a30003c14bc000f02cd0003c0f64000f03b90003c0a34000f04670003c19f4000f06750003c04ac000f00350003c00ec000f01030003c0514000f0007001ec000c007b04a9001ec04bc007b033b001ec0454007b010d0362400ee0576003b839f800ee091a003b8277800ee0d52003b8298800ee0a82003b8235800ee0dfa003b8210800ee086a003b8270800ee0a06003b8287800ee0682003b826c800ee0a32003b81a4800ee08fe003b81a3800ee0a26003b8283800ee0f46003b8297800ee0a42003b829f800ee084a003b82f8800ee0a36003b815b800ee00e2003b82d8800ee0676003b811e800ee01ca003b82f2800ee0a66003b81f7800ee011e003b82be8164a006b0291001ac04ac006b073f001ac0ba4006b005b001ac13bc006b06a9001ac14c4006b0541001ac11ac006b02bb001ac1bf4006b02cd001ac0f64006b02cb001ac0dc4006b0421001ac10d4006b0349001ac11fc006b0347001ac144c006b0507001ac13ec006b04f5001ac149c006b04f1001ac135c006b04e1001ac140c006b050f001ac0d04006b04d9001ac0ee4006b02b3001ac00d40077007b001dc16c40077033b001dc050400770137001dc08f400770801001dc1204007705e5001dc1004007702a9001dc10dc00770581001dc092400770247001dc023c007704d3001dc146c00770345001dc0d54007700df001dc04640bf1) (ReplayFast.packedGroup 3 0x5a50003c001c007b0789001ec1f2c007b0651001ec106c007b02c3001ec0cfc007b003d0037c117c00df07cd0037c1e1c00df02fb0037c1ca400df046d0037c01a400df02c90037c062c00df073d0037c087c0a650069839f801a6019200698277801a6059a006981ec801a60596006981b8801a608420069821a801a60d5200698298801a60a8200698235801a606920069823f801a6068e00698289801a60a0e0069827d801a609ea00698293801a609e20069826b801a609c200698281801a60a1e006981a0801a609b20069801b801a609520069802c801a6020e0069839a801a60bfe0069802d801a6067200698129801a6033a0069819d801a60b7a00698073801a6034e0524802dc034400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4350003c1aa4000f000d0003c14c4000f05410003c11ac000f03490003c11fc000f03470003c144c000f05070003c13ec000f04f50003c149c000f04f10003c135c000f04e10003c140c000f050f0003c0d04000f04d90003c1464000f07a30003c14bc000f05210003c14fc000f07bd0003c0aec000f073f0003c0ee4000f00210003c0a44000f) (ReplayFast.packedGroup 0 0xf04ef0003c0b34000f03d90003c0b2c000f03710003c1084000f))))
def a11 : List (Nat × Nat) := [(3,0x1fc0f007202f815e020), (15,0x38b85c01fc0f0068824410007e0370140060029), (26,0x74038b81c40de04f), (29,0xddc6c50b003c019c09004001b80c205002780c0052020), (44,0x1d00e2e6c52aa05380dc06d02f014009e00e), (45,0x1bb8d8a5a603081740b2049), (52,0xe2e0fe07803441600ad050024411c08003f01b80c205e02780a404000e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47f0027c0d1c009f05130027c141c009f04fb0027c13d4009f05270027c13c4009f04d70027c12ac009f04b90027c022c009f07230027c1aac009f0139002040136000a004d80008013609de004d835480136001a004d8298801360a82004d8235801360692004d823f80136068e004d8289801360a0e004d800380136065a004d83d2801360e7e004d821080136086a004d8270801360a06004d8287801360682004d826c801360a32004d83d1801360a5e004d835980136059a004d81ec801360596004d81b88013609f6004d827a801360a4e004d82788013609ae004d83de801360e62004d8406801360572004d819f8013608fa004d801b801360262004d802080136018a00588002c0004000b04ef0002c1aa4000b000d0002c14c4000b05410002c11ac000b03490002c11fc000b03470002c144c000b05070002c1ef4000b02bb0002c1cfc000b02cd0002c0ee4000b04210002c0c3c000b06f90002c0134000b00050027c0b24009f018b0027c1234009f018d0027c117c009f072103b8401360002004d8277801360d52004d8006801360a62004d82a08013608d6004d81a48013608fe004d81a3801360a26004d828380136000e004d8196801360f4a004d839f801360842004d821a8013609c2004d8281801360a1e004d81a08013609b2004d828c801360f46004d8297801360d66004d81668013607b2004d81658013606e2004d827d8013609ea004d82938013609e2004d826b801360f7a004d81dc80136055e004d806480136067e004d84068013608f2004d817d801360f9a004d8394801360956004d825c80136011607768002c13bc000b06a90002c0034000b05310002c1504000b046b0002c0d24000b047f0002c0d1c000b05130002c141c000b06f90002c001c000b032d0002c1e94000b073f0002c1084000b04350002c1384000b05030002c143c000b03410002c1364000b05190002c1e8c000b052f0002c1acc000b02cd0002c0f64000b02cb0002c0dc4000b04fb0002c13d4000b05270002c13c4000b04d70002c1ef4000b00050026c0cfc009b047d0026c0134009f02fb0027c1ca4009f00370027c0084009f01310027c031400b1004d8277801360002004d80268013e0e42004f81668013e07b2004f81658013e06e2004f82108013e086a004f83548013e001a004f82988013e0a82004f82358013e0692004f823f8013e068e004f82898013e0a0e004f827d8013e09ea004f82938013e09e2004f826b8013e000e004f81968013e0df2004f80028013e067e004f823e8013e061e004f83d28013e0e7e004f82708013e0a06004f82878013e0682004f826c8013e0a32004f83d18013e0a5e004f83598013e0f7a004f81dc8013e0e62004f825b8013e0572004f801b8017a009b04ef0026c0b34009b03d90026c0b2c009b03710026c1084009b04350026c1aa4009b000d0026c14c4009b05410026c11ac009b03490026c11fc009b03470026c144c009b05070026c13ec009b04f50026c149c009b04f10026c135c009b00070026c0cb4009b06f90026c0014009b033f0026c11f4009b00010026c1e94009b073f0026c1384009b05030026c143c009b03410026c1364009b05190026c1e8c009b052f0026c1acc009b07bd0026c12e4009b06a10026c0214009b007f0026c1b04009b07310026c0ae4009b003703f540016000200058277800160d5200058006800160a62000582a08001608d6000581a48001608fe000581a3800160a260005828380016000e00058196800160f4a0005839f8001608420005821a8001609c200058281800160a1e000581a08001609b20005828c800160f4600058297800160d66000581668001607b2000581658001606e20005827d8001609ea000582938001609e20005826b800160f7a000581dc80016101a0005823c8001605f600058394800160956000583bb800160d820005825c800160f9a000581278001604a20005802f8001606760005819c80016028a07e08000c13bc000306a90000c0034000305310000c15040003046b0000c0d240003047f0000c0d1c000305130000c141c000300070000c0cb4000307a50000c1cfc000304210000c10d4000304e10000c140c0003050f0000c0d04000304d90000c1464000307a30000c14bc000306b30000c0b34000303d90000c0b2c000303710000c13ec000304f50000c149c000304f10000c135c000305210000c14fc000307bd0000c0aec000303b90000c0ba4000306fd0000c116c000307330000c01340003004f0000c0304000301370000c0014000302910000c1694000300410000c0b240003018f0000c062c0003048d0000c0634000305330000c0d0c0003021f0000c1af4000302cf0000c0b44000307030000c00f4000302fb0000c1c7c000304610000c0cfc000307730000c161c000301ef0000c0a74000302030000c082c000303330000c132c000304630000c148c000300650000c06cc000300010037c151400df064f0037c03d400df00d50037c0cec00df061f0037c02d40fa10041839f8010609de004181658010609520041809780106021a00418019801060d8a004181d7818a2000b04ef0002c0b34000b03d90002c0b2c000b03710002c1084000b04350002c1aa4000b05310002c1504000b046b0002c0d24000b047f0002c0d1c000b05130002c141c000b04fb0002c13d4000b05270002c13c4000b04d70002c116c000b073f0002c1acc000b05210002c14fc000b04e10002c140c000b050f0002c0d04000b04d90002c0aec000b03b90002c0c3c000b06f90002c06ec000b06ad0002c0084000b02c90002c063c000b018b0002c1234000b018d0002c14cc000b03430002c1af4000b003d0002c0bec000b071f0002c1184000b033f0002c191c000b02a10002c1a24000b02210002c0864000b04a50002c1494000b03350002c095c000b00050020c010400df051f0037c189c00df00ef002c400f60926003d804b800f6084603328010c1cfc004301310010c1ed4025d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x782988001e0a82000782358001e06920007823f8001e068e000782898001e0a0e00078003800c6065a003183d2800c60e7e00318210800c6086a00318270800c60a0600318287800c606820031826c800c60a32003183d1800c60a5e00318359800c6059a003181ec800c60596003181b8800c609f60031827a800c60a4e00318278800c609ae003183de800c6077200318026800c6055e00318064800c6067e00318406800c608f20031817d800c60f9a00318394800c609560031825c800c6011600318391800c60d5600318312800c6014600318018818ea009b00050026c0004009b04ef0026c1aa4009b000d0026c14c4009b05410026c11ac009b03490026c11fc009b03470026c144c009b05070026c001c009b032d0026c1e94009b073f0026c1084009b04350026c1384009b05030026c143c009b03410026c1364009b05190026c1e8c009b052f0026c1acc009b02cd0026c0f64009b02cb0026c0dc4009b04fb0026c13d4009b05270026c13c4009b04d70026c1ef4009b004d0027c0bec009f07290027c12ac009f004f0032c019400df033f0037c00dc00df01310037c010400df00c5002c4019609de006581668019607b2006581658019606e20065821080196086a00658289801960a0e0065827d8019609ea006582938019607720065823c801960f9a006581278019604a2009c8027c13bc009f02cd0027c0f64009f02cb0027c0dc4009f04210027c10d4009f046b0027c0d24009f) (ReplayFast.packedGroup 0 0x1e000a000780008001e09de000783548001e001a))))
def a12 : List (Nat × Nat) := [(0,0x1fc0f007202f8120020), (2,0x1fc0f007202f8050020), (3,0x1fc0f007202f8100020), (16,0x3a01c5c2e012e07802000dc05001800bc05a00e), (30,0x3660fe03f00fc05e01f), (32,0x3a01c5c2e012e07802000dc05001800bc05200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4970028c202c00a301890028c0f6400a303710028c126c00a305270028c133400a304d70028c012c00a3031b0028c1c7c00a3047b0028c1ee400a304570028c04d400a307d700e74012e040a004b824f8012e01ee04808022c13bc008b04210022c10d4008b02cd0022c0b2c008b00270022c137c008b04fb0022c141c008b05130022c0d1c008b073f0022c0624008b04b90022c00c4008b009f0022c0b8c039d00318041800c60112077c8002c13bc000b02cd0002c0004000b03ff0002c0fe4000b02cb0002c06f4000b04470002c1ef4000b02bb0002c1cfc000b03d90002c0ee4000b030f0002c1224000b02fd0002c141c000b05130002c0014006302d50018c00c4008b02af0022c032c008b00cd0022c1bc4008b048b0022c0c14008b06430022c10ac008b02430022c068c097d00318277800c6059a00318165800c60002003180de800c60f7a00318187800c6000a0031816a800c60e7e00318223800c605fa00318244800c60a0e00318289800c6068e0031823f800c6069200318365800c6092e00318405800c60312003181fe800c6099e003181dc800c6084200318006800c6088a0031822f800c600620045814c8011600a20045824c80116008a004b823d8012e0f72004b80278012e095e004b80328012e030a004b83008012e0c06004b8025801be073e006f82e9801be0b06006f836a801be041a006f80b3801be0616006f80a58200a00cb02cd0032c0f6400cb03b90032c106c00cb04210032c117c00cb05130032c0d1c00cb02cb0032c0dc400cb04470032c06f400cb049b0032c149c00cb04970032c17fc00cb05fb0032c05b400cb009b0032c122c00cb04710032c197c0bad004b81668012e0596004b80de8012e088e004b83008012e0c06004b81cf8012e0daa004b80b08012e02d2004b834e8012e043203028022c13bc008b02cd0022c0f64008b03b90022c0b2c008b00010022c06f4008b07bd0022c0c3c008b00050022c0b54008b04470022c0bf4008b073f0022c00c4008b00510022c1264008b041b0022c0a64008b04210022c0ff4008b04cf0022c125c008b04890022c141c008b05130022c0d1c008b080b0022c0034008b045f0022c1114008b02d10022c0fd4008b03f30022c0a34008b080d0022c1774008b07b70022c167c008b05b90022c0114009702230025c174c009701f90025c19ec009704cb0025c0ef40097021302164011609de004581668011605960045800080116037a004582238011605fa0045839f801160062004580288011609320045814c8011607b2004581dc801160f7a0045818780116000a0045816a801160836004581f98011607ea00458406801160bba004582dc801160b3e004581fe80116099e0045816880116092e00458244801160a0e0045828980116068e0045840580116001a004582228011608420045822f801160f6e00458184801160e62004580228012e0096006580c48019606e20065824d801960a4e006581868019600ca006f80bd801be0bfe006f814f817ea00cb04ef0032c111400cb04890032c141c00cb05130032c0d1c00cb073f0032c0c3c00cb01890032c0aec00cb04210032c0c3400cb057f0032c204c00cb020d0032c147400cb05d30032c0fb400cb020f0032c10b400cb01fd0265400c60f7a00318277800c6059a00318165800c60002003180de800c607fa00318267800c6061e00318223800c605fa0031824b800c6091200318283800c60a26003181a3800c6101600318006800c6000a0031816a800c60e7e0031823f800c6069200318365800c6031200318266800c609ae0031801880196101a0065823d801960f720065802780196072600658026801960956006580fb81262009f01450027c061c039d004d827780136059a004d81dc801360842004d822f80136088a004d8244801360a0e004d828980136068e004d823f801360692004d81a58013605fa004d839f801360d7e004d8098801360f86004d8185801360236004d82c1801360ba2004d834e801360442004d810581292006304ef0018c0b34006303b90018c1084006302cb0018c0004006301bd0018c1ef40063030f0018c0014006302d50018c0ff4006304cf0018c111c006302fd0018c125c006304890018c141c006305130018c0d1c0063080b0018c00340063045f0018c11140063073f0018c11fc006303490018c1b2c006301890018c0b44006303d90018c0dc40063049b0018c149c006304cd0018c135c006303f50018c0fcc006303090018c1774006300310026c1edc009b04990026c11f4009b07d30026c024c009b009903c0400c608fe003181a4800c608d6003181a5800c60f86003180a2800c60bfe003182fd800c6053e003181a781fda001b04ef0006c1cfc001b04890006c141c001b05130006c0d1c001b047f0006c0d24001b06cb0006c12e4001b00550006c1f9c001b00830006c02240f0100058277800160e7e0005822380016059a0005816580016037a0005817e80016091200058283800160a26000581a38001608fe000581a4800160d960005824b800161016000580c48001607b2000581b88001609360005829380016099a0005826b8001607fa0005826780016019e0005802b80016000a000d8003800360612000d838f8003608f6000d83dc8003608ae000d83a780e4a000f049f0003c1a34000f00f70003c03040da50005839f8001600ae000580678001609de00058244800160a0e0005828980016068e0005823f80016069200058365800160972000583f38001601060005804481e02000307bd0000c0aec0003073f0000c13bc000304210000c10d4000304e10000c140c0003050f0000c0b34000303d90000c1aa40003000d0000c14c4000303410000c1504000304d90000c11ac000305190000c0d240003047f0000c0d1c000305130000c141c000307a30000c14bc000305210000c14fc000300010002c0014000f02910003c1694000f00070018c0b240063018b0018c12340063073d0018c087c0a65) (ReplayFast.packedGroup 4 0x33c13bc00cf02cd0033c0b2c00cf00050033c009c00cf00010033c111c00cf07bd0033c0c8c00cf00510033c0b5c00cf080d0033c0c6c00cf07310033c0ff400cf04cf0033c1cfc00cf03f50033c0fcc00cf06a90033c14f400cf04210033c10d400cf04df0033c13ec00cf05070033c144c00cf03470033c11fc00cf03490033c0d2c00cf041d0033c011400cf046b0033c06f400cf04970033c202c00cf01890033c0f6400cf03710033c126c00cf05270033c0fe400cf00670037c17fc00df05fb0037c0a7c00df00d30037c0acc00df07f70037c0c7c00df05a10037c162c00df02030037c0f840ae50067839f8019e07ea006781f98019e09de006783548019e0a7a006782108019e086a006782238019e059a006781658019e004e0067826f8019e09f6006782838019e0a26006781a38019e08fe006781a48019e06960067820e8019e037a006780838019e028a006780c28019e0262006780978019e0226006780868019e02220067836a8019e0756006781d68019e0c02006783178019e0c42006782198019e058a00678033801be070a006f8221801be02aa05ea8028c13bc00a304470028c0b3400a303fd0028c133c00a3073f0028c0fd400a303f30028c1aa400a3053d0028c108400a304350028c0b2c00a300270028c137c00a304fb0028c141c00a305130028c0d1c00a3047f0028c0d2400a3034b0028c107400a300450028c06f400a3))
def a13 : List (Nat × Nat) := [(0,0xfe078039017c020), (2,0xfe07802f8050020), (3,0x6b12d3155010006e03081500a004f01800b4040011), (6,0x6cc1e00c005401fc0c205e02800b4050020), (24,0x3660ac03f810407e02c), (34,0x3660f006002b00fe06e0308140052020), (37,0x6b12d3155010007103701840a805002780a4040011), (38,0x170078030417c0b005602a01220800370140060028), (39,0x6b10b882000fe06e030814007c020), (40,0xf007282f80fe06102800a4040011), (50,0x65f0d285801ca0c105802bc12208003081780a0020), (51,0x3f81e00be04f8140060020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c30013c08cc004f02310013c119c004f03330013c0cd4004f075d0013c1e74004f04bb0013c10e4004f015b0013c0404004f00a10013c0294004f00a90013c04f4004f04d10013c0024004f00270024c0a4c009305650024c17940093023d0024c00a4009305b10024c0ce40093051f0024c0e0c0093037b0024c17c4009302b70024c012400a301290028c046c00a306590028c14cc00a306bd01a14012609de0049821080126086a00498270801260a06004982878012606820049826c801260a32004981668012605960049819180126005600498297801260d5200498298801260a820049839f80126025a0049831380126073a004980878012605060049829a801260686004980388012607ee0049835e815ea004f04ef0013c0b34004f03d90013c0b2c004f03710013c1084004f04350013c1aa4004f05310013c1504004f046b0013c0d24004f047f0013c0d1c004f05130013c141c004f04fb0013c13d4004f05270013c13c4004f04d70013c0c8c004f068d0013c1484004f053f0013c0b0c004f00010013c0a8c004f073f0013c0ee4004f00270024c0b04009303a90024c0474009300490028c046c00a305390028c0cec00a305f30028c14cc00a302410028c178400a3034d0028c179400a3026d0028c135400a3023902324009e09de002781668009e07b2002781658009e06e2002782108009e086a002783548009e0a62002782a08009e08d6002781a48009e08fe002781a38009e0a26002782838009e09f60027827a8009e0a4e002782788009e09ae002781918009e0e7e002781dc8009e025a002781ce8009e0d8a002781d88009e07660027830d8009e0c4e002781448009e06b2002781418009e098a002782698009e049605e28004c0b34001303d90004c0b2c001303710004c1084001304350004c1aa4001305310004c15040013046b0004c0d240013047f0004c0d1c001305130004c141c001304fb0004c13d4001305270004c1384001305030004c143c001303410004c1364001305ff0004c17ec0013005b0004c0ce40013024d0004c0cec001300e50004c037c001300e703f640016097200058151800160e7e0005827780016059a000581ec800160596000581b8800160d520005821080016024e0005808f8001602460005800280026052a00098225800260e020009837b800260d1e0009817f800260a4e0009802e800260732000981ca80026072e000982788002609a2000983638002609ae000981688002608ae00098175800260466000981188132a000b073f0002c048c000b011f0002c049c000b04b90002c13bc000b06a90002c1084000b02cb0002c0014001302d70004c1a3c001303110004c0174001303990004c1e4c001304d10004c0bb4001302d10004c08cc001302310265400160f1600058402800160e7e0005809180016023e00058161800160972000582778001608420005821a8001609c200058281800160a1e000581668001607b2000581658001606e2000583548001600560005802a800160d9600058074800160aba000583c98001606920005823f80016068e00058289800160a0e0005827d8001609ea00058293800160a5600058278800160d36000581188001608ce0005826d8001609b200058403800160f3a000583868001602020005805e800160bfe000582fd8001600b60005828b80016047a00058126800160bca00058263800160a2200058154800160aea0005808e80016001205f68000c1cfc000304ef0000c0b34000303d90000c0ee4000304350000c1084000302cb0000c1ef4000302bb0000c0004000b03fb0002c111c000b03f90002c0ffc000b00050013c009c00a304df0028c13ec00a305070028c144c00a300510029c0abc00a700cf0029c032c00a700cd0029c1bc400a702d70029c122c00a703170029c190c00a7042b0029c090c00a701a302e5401460e7e005182778014600020051822380146059a0051816580146000a00518013801460646005181fa8014607e600518354801460a7a0051821080146086a0051826f8014609f600518283801460a26005181a38014608fe005181a48014606960051820e801460f7a005180de80146092e00518405801460312005181fe80146099e005180228014600a20053816b8014e00ce0053823d8014e0f72005380278014e0952005380198014e053200538029801ee0932007b8032801ee030a007b8300801ee0c06007b81d5801ee0daa007b80a8801ee029e007b83be801ee02d608028019c1cfc006701890019c0fd4006703f30019c13bc006706a90019c14f4006704210019c10d4006704470019c0b34006702cb0019c009c006704df0019c13ec006705070019c144c006703470019c11fc006703490019c0d2c0067041d0019c1ee40067004f0019c12a4006703b90019c0ff4006704cf0019c0114006702d70019c117c006701bd0019c125c0067080b0019c0f640067012f0019c044c0067010d0019c00cc00f70317003dc1b5400f7044f003dc0eac00f703af003dc122c00f70601003dc094c00f70181003dc1f5c00f7062b003dc0a1400f70499003dc07dc0cd5006782778019e059a006781dc8019e0842006783de8019e0002006782238019e07fa006782678019e000a006781658019e004e006781918019e0e7e006781fa8019e07e6006783548019e0a7a0067821a8019e09be0067827d8019e0a0e006782898019e068e0067823f8019e0692006781a58019e083a006780228019e00a20067816b8019e08be006782228019e037a0067824b8019e1016006780c48019e05a2006781ff8019e07f6006781ec8019e08de006784068019e0bba00678033801ee0532007b8029801ee0932007b8032801ee0f6e007b82cf801ee0b72007b80a2801ee0952007b8037801ee0ba6007b8111801ee041e007b8190801ee0bb6007b82b2801ee0f3e007b81ea801ee07ae04ac8037c0a3400df02cd0037c0ee400df04210037c07e400df067b0037c132c00df03bd0037c084c0859) (ReplayFast.packedGroup 3 0x2782358009e06920027823f8009e068e002782898009e0a0e0027827d8009e09ea002782938009e09e20027826b8009e004e0049817d801260e520049822b801260e660049801281c8a004f04ef0013c0b34004f03d90013c0b2c004f03710013c1084004f04350013c1aa4004f00010013c0aec004f073f0013c1234004f00050013c14c4004f05410013c11ac004f03490013c11fc004f03470013c144c004f05070013c13ec004f04f50013c149c004f04e10013c140c004f050f0013c0d04004f04d90013c1464004f030f0013c06ec004f03230013c00ac004f052f0013c1484004f053f0013c0a8c004f02e90013c12e4004f005d0013c0204004f033f0013c2014004f06c90013c0cb4004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5821a8001609c200058281800160a1e000581668001607b2000581658001606e20005835480016000a002782988009e0682002781748009e0a820027826c8009e00ba) (ReplayFast.packedGroup 0 0x5815d800160e7e000582468001609720005800080016054600058277800160842))))
def a14 : List (Nat × Nat) := [(0,0x7f03c017c020), (2,0x1fc0f0072030012006f0308140050020), (4,0x1a50b003f81a20cf04001f80ea06403081780a0020), (25,0x1e00e503f81840a0030014808003e010), (55,0x1a505f02e41660ab053828013e08e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x371002ec108400bb0435002ec13fc00bb04f9002ec14a400bb04f3002ec017400f702d1003dc159c00f7007b003ec149c00fb052d003ec13d400fb00f3003ec1d8400fb0501003ec1f2400fb0373003ec10ec00fb05fb003ec135c0cfd007b839f801ee09de007b8166801ee07b2007b8165801ee06e2007b8210801ee086a007b827f801ee09f2007b8294801ee09e6007b8354801ee0a7a007b81dc801ee09e2007b834d801ee09ae007b803d801f60a0e007d8289801f6068e007d823f801f61016007d8027801f60692007d8257801f6083e007d8021801f6022e007d832e801f6073e007d81d1801f60c06007d80be801f60302007d8346801f60c56007d83b080bba00f704f1003dc135c00f7069b003dc13bc00f702cd003dc0f6400f702cb003dc0dc400f70435003dc108400f704fb003dc13f400f704f5003dc116c00f707c902954017609de005d821080176086a005d8270801760a06005d828780176059a005d81ec801760596005d81b88017609a2005d802e801ee06f2007b81a3801ee09b2007b8289801ee0a0e007b827d801ee09ea007b8293801ee0a56007b8278801ee01e6007b826b801ee08ae007b8399801ee004a007b809b801ee0e46007b81c980d2200cf02a30033c1cfc00cf04ef0033c0b3400cf03d90033c0b2c00cf03710033c10d400cf04210033c08ac00cf02290033c15e400cf02d10033c133c00cf04d10033c019c00f704db003dc13c400f70527003dc13d400f704fb003dc141c00f70513003dc0d1c00f7047f003dc013c00f70349003dc04c400f7046b003dc1afc00f7011b035b4019e09de006781668019e07b2006781658019e06e20067821a8019e08420067802e8019e068e006782898019e0a0e0067827d8019e09fa0067827a8019e0a4e0050802ec13bc00bb04d1002ec133c00bb073f002ec11fc00bb004f002ec0d2400bb041f002ec11ac00bb06bf002ec046c0d6d005182788014609ae005182778014608b60051837781de2001700050005c0004001702a30005c1cfc001704ef0005c1084001704350005c1384001705030005c143c001702cd0005c0f64001702cb0005c0dc4001706a90005c002c00a305310028c0d0400a3030f0028c0ba400a305410028c136400a301bb0028c11ac00a306c90028c0c8c00a303490028c0cb400a300570028c11fc00a3022b0028c0d1c00a302fb0028c144c00a307290028c141c00a304fb0028c13d400a305270028c13c400a304d70028c115c00a307330028c00940e45000b839f8002e09de000b83548002e0842000b81658002e024e000b808f8002e0246000b8005801460d1e005181cc8014609a200518168801460ace0051818880146089602fe8005c1e2c001702a30005c1cfc001704ef0005c1084001704350005c1384001705030005c143c001702cd0005c0f64001702cb0005c0dc40017002b0005c1b2c001700e90005c0d24001705670005c123c0017047f0005c0b44001703470005c1344001705130005c0de4001705070005c1364001704fb0005c1c34001704f50005c149c0017052b0005c13c4001704d70005c136c001700570005c115c001707330005c00940e450005815d80016000200058151800160e7e000582778001608420005821a8001609c200058281800160a1e000581668001607b2000581658001606e2000583548001609720005824680016000a000b8005801460a62005181a080146061e00518174801460a820051826c8014603760051802e8014608d60051828c801460646005181a48014600560051823f801460a5e005181a3801460a26005182838014609f60051827a801460a4e005182788014609ae0051802980146065a005180288019e05f6006783948019e08ae006783998019e004a07228029c12e400a7073f0029c017400a7045b035d4014609de005181668014607b2005181658014606e20051821080146086a00518354801460a62005182a08014608d6005181a48014608fe005181a3801460a26005182838014609f60051827a801460a4e005180008014605460051839f801460576005182468014609720051802e801460d4e005181a2801460466005181188014606660051819a8014609760051821c80146027a0051835e80146095e0051820f8014606860051808b80146021206c48005c12e4001702a30005c1cfc001704ef0005c0b34001703d90005c0b2c001703710005c002c00a307010028c1bfc00a306f90028c1bdc00a305270028c141c00a3005d0028c13c400a305130028c135c00a303470028c11fc00a3080b0028c013c00a303490028c014400a700490029c14ac00a7045701c94014609720051839f8014600ba005182778014601560051840e80146089602fe8024c141c009305130024c0d1c0093047f0024c0d240093046b0024c0a8c009304210024c08cc009302310024c138c009304cb0024c1424009302d10024c1d14009304cf0024c1344009306b70024c0534009306a30024c060c0c05000b825c8002e0546000b839f8002e09de000b81668002e07b2000b81658002e06e2000b821a8002e0842000b802a8002e0fce000b80798002e01e2000b80768002e001e000b8005801260eda00498013801260a560049817b8012609ea004984058012609f6004981a3801260a2605068007c0b34001f03d90007c0b2c001f03710007c10d4001f04210007c136c001f02e50007c13c4001f080b0007c149c001f03470007c13d4001f05130007c141c09f5000b825c8002e0e7e000b802a8002e09de000b81658002e06e2000b835d8002e0016000f80078128a004f02a30013c12e4004f073f0013c0154004f07e70013c03b4004f00f10013c1a9c004f04ef0013c0b34004f02cb0013c00ac004f04210013c10d4004f04e10013c140c004f050f0013c1aa4004f02330013c08c4004f04cb0013c0b44004f04d10013c0de4004f04d90013c202c004f05590013c1c34004f03470013c18e4004f03490013c144c004f06bf0013c04f4100d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7b827d801ee0a0e007b8289801ee068e007b823f801ee009e007b81a4801ee095e007b8235801ee00ce007b835b801ee102a007b80b2801ee030a06008033c053400cf01590033c180c00cf018502fd401760546005d839f8017609de005d81668017607b2005d81658017606e2005d821080176086a005d827f8017609f2005d82948017609e6005d80338017600ba007b826d801ee05a6007b8007801ee09e2007b8293801ee09ea007b827d801ee0a0e007b8289801ee068e007b823f801ee009e007b81a4801ee0262007b8235801ee0d7e007b81c9801ee0236007b8173801ee0ec2007b834b801ee0ace007b816881af200bb0067002ec0a8c00bb04ef002ec0b3400bb03d9002ec0b2c00bb) (ReplayFast.packedGroup 2 0x1760546005d839f8017609de005d81668017607b2005d81658017606e2005d821080176086a005d827f8017609f2005d82948017600ba007b802b801ee0f5e007b826d801ee05ca007b8007801ee0ace007b8112801ee044e007b8278801ee05a2007b816e801ee05b6007b8293801ee099e007b8268801ee09ea))))
def a15 : List (Nat × Nat) := [(2,0xfe07803901800900308140050020), (5,0xfe078039012006f0308140050020), (7,0x34a09003f81840be010), (19,0xf006002fc15e09f04001fc0dc06102800b4050020), (36,0x6232d306941800bf057827c10007f0370178060020), (40,0x2d303c016c080037014007c03001780b4040011), (41,0xaa80f006002000dc05001780b4040011), (46,0x78030417e09004001fc0dc06102800b4050020), (51,0x4001fc0f207503701a40c205e02800f806e020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b823c8006e0a26001b81a38006e09e2001b826b8006e0546001b814d8006e045a001b80e48006e03f6001b82598006e0efa001b803e8006e049e001b81288006e00ba001b818c8006e062e001b830e8006e0bde001b803f8006e06ae001b830b8006e0c0e001b822a8006e0046001b800d8200a00ff0105003fc040c00ff0655003fc115400ff034d003fc0d4c0c19007d82b2801f607b2007d81dc801f60f3a007d8343801f608a2007d818b801f6054a007d81ef801f60c26007d8068813aa00bb0103002ec03e400bb04ef002ec0b2c00bb039b002ec0e5400bb02cd002ec0f6400bb03b9002ec11e400bb04f1002ec135c00bb073f002ec093c00bb0251002ec026c00bb0319002ec0c5c00bb0649002ec1a0400bb060f002ec0a9400bb04d5002ec09fc0b75002b8119800ae046204ca8012c2064004b01450012c04f4004b05ff0012c17ec004b06350012c18ec004b036f0012c0d94090d000b815d8002e0e7e000b82468002e0972000b80028002e0002000b81518002e09de000b82108002e086a000b82708002e0a06000b82878002e059a000b81ec8002e0772000b81658002e06e2000b83548002e052a000b80158002e00aa000b82d28002e0d92000b8005800960a62002581a080096065a002582a08009609b20025832880096083600258235800960a32002581a4800960a5e0025823f80096006a002581a380096067e00258289800960a0e0025827d8009609ea0025829380096004a005d817d801760e52005d802b801760202005d8051801760bfe005d82fd8017600b6005d819c801760336005d8128801760b4e005d83bd80176079e005d82928017601c6005d81b4801760fa2005d81c08181200af02cd002bc0f6400af02cb002bc0dc400af0421002bc10d400af06a9002bc14c400af0541002bc11ac00af0349002bc11fc00af0347002bc144c00af0507002bc13ec00af04f5002bc149c00af04b9002bc0a8c00af0635002bc12ec00af075d002bc08b406650025827780096059a002581ec800960596002581b88009608420025821a800960d5200258298800960a82002582358009606920025823f80096068e00258289800960a0e0025827d8009609ea00258293800960e7e0025801a80096067e002581dc8009608360025825c8009600aa002581618009605760025824680096000200258151800960466002581188009608ce0025825b8009606660025819a800960eba0025833380096049e0025825d8009608720025819c8009606760025809e8009602f20025808e80096025a002581ce80096021e00258362800960686002581d8800960d7a002581a28009601ca06308005c13bc001704210005c0b34001703d90005c0a54001705a50005c12e40017073f0005c0154001702cb0005c00ac001702c30005c0a8c001704350005c1384001705030005c143c001703b90005c0dc40017011f0005c048c0017078b0005c1b2c001700e90005c0d24001706510005c11fc001703470005c144c001705070005c13ec001704f50005c149c0017069b0005c13640017070d0005c002c004b052b0012c009400af0809002bc201c00af022d02854009608420025821a8009609c200258281800960a1e002581668009607b2002581658009606e20025823f80096068e00258289800960a0e0025827d8009609ea00258293800960d360025826c800960772002583288009608f20025814a800960b4a00258015800960d5200258080800960146002582ff800960bf60025802d800960a2e002580cd8009604a2002582d3800960ef6002581e7800960a4a002580718009606d2002582af80096070206048005c0b34001703d90005c0b2c001703710005c1084001704350005c144c001705070005c13ec001704f50005c149c001703b90005c11e4001704e10005c140c001702310005c119c001704b70005c201c001706670005c093c001701010005c145c001707e1028840016000200058151800160e7e0005827780016059a000581ec800160596000581b88001608420005821a8001609fe0005827c800160a52000582798001609c200058281800160a1e0005835480016000a000b800580096004a005780c58015e0312005780c68015e068a005782988015e0682005781878015e05d2005781a18015e0a820057826c8015e03760057835e8015e08d6005781918015e05a2005781a48015e00ae005d82bc801760ace005d817d80176065a005d83b0801760e5207768012c0004004b02a30012c1cfc004b04ef0012c1084004b04350012c1384004b05030012c143c004b02cd0012c0f64004b02cb0012c0dc4004b06a90012c0174004b05310012c0d04004b030f0012c0ba4004b05410012c1364004b01bb0012c11ac004b03230012c0d24004b00570012c11fc004b03470012c144c004b05070012c13ec004b04f50012c149c004b04f10012c135c004b007b0012c0bec004b07290012c115c004b07330012c00940e45007b8277801ee059a007b81ec801ee0596007b81b8801ee0842007b821a801ee0d52007b8298801ee0a82007b8235801ee0692007b823f801ee068e007b8289801ee0a0e007b827d801ee09ea007b8293801ee0e7e007b802b801ee0002007b8151801ee0456007b8114801ee00a2032c802ec0a8c00bb04ef002ec0b3400bb03d9002ec0b2c00bb0371002ec017400f70701003dc1bfc00f706f9003dc1bdc00f70527003dc141c00f704f1003dc144c00f704d7003dc0d1c00f7080b003dc01ec00fb07af003ec08ac00fb052b003ec115c00fb07d7003ec04d4039d007b8283801ee0a26007b81a3801ee08fe007b81a4801ee08d6007b8151801ee009e007b8277801ee059a007b81ec801ee0596007b81b8801ee0a4e007b8278801ee09ae007b839f801ee0842007b8098801ee025e007b803d801f60a56007d8114801f60af2007d8271801f605a2007d8267801f609a2007d8033801f60d6e007d80b7801f602ea007d8300801f6030a05fe803dc115c0725) (ReplayFast.packedGroup 4 0xcc13bc00330421000cc0004003302cb000cc0e64003304d1000cc0b44003304b9000cc0a8c003302bb000cc1cfc0033048d000cc141c00330513000cc0d1c003306a9000cc11fc00330349000cc11ac00330541000cc14c40033080b000cc00940033076b000cc00ac00330299000cc0b34003303d9000cc0ee400330479000cc06ec003300190011c17fc004705fb0011c05b40047009b0011c14540047001b0011c1c44004701c10011c07340047042b0011c068c0b4d001b83ce8006e07b2001b81dc8006e045a001b82598006e0aca001b83438006e08a2001b818b8006e07be001b8068813aa003304ef000cc0b2c003302cd000cc06ec00330421000cc000400330399000cc1344003302d1000cc12e4003302a3000cc0aec0033073f000cc123400330507000cc144c00330347000cc1aa40033047f000cc0d240033046b000cc150400330531000cc202c00330025000cc1dac0033002b000cc0a640033039b000cc0e5c003303d9000cc0ee400330479000cc13c4003304d7000cc03e400330105000cc006c003305d5000cc1c44003304e3000cc079400330211000cc0704003301c3000cc10ac003304d5000cc10dc00330249000cc178c003300190011c0a0c0047019f0011c068c004706050011c1494004703190011c0da40bdd001b80828006e0206001b807c8006e09de001b81658006e0732001b82688006e05a2001b81cd8006e072e001b81ca8006e059a001b81ec8006e0772))
def a16 : List (Nat × Nat) := [(2,0x7f03c01c80900308140050020), (5,0x1fc0f007203000de06102800b4050020), (12,0x6232d303f81e00ee072033c1800a904881940c205402800b004001f), (13,0x35883b81c80d006782fc16e0b005782b014a08e03081640a802c), (18,0x16981e00c004001940c205e02800f8060020), (21,0xbf05a02cc15e09f), (43,0xd285001fc0c005f82bc10007e01800b4050020), (61,0x3f81e00c104f82000fc06e02800b4040011), (63,0xaa816103601a00b8050026812408800f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3b90005c0b2c001703710005c1084001702c30005c002c00330701000cc1bfc003306f9000cc149c00330507000cc144c00330347000cc11fc00330349000cc0d2c0033046b000cc1acc00330541000cc14c40033078b000cc1ba40033080b000cc11e400330399000cc0e5400330397000cc0e6c003304d1000cc0b4400330025000cc0a640033076b000cc00ac0033052b000cc0064003b05a5000ec0074004705ff0011c17ec004702b70011c05b40047009b0011c14540047079d0011c06a40047005d0011c169c0047028f0011c1c4c0b69001d821080076059a001d81ec800760b4a001d8015800760772001d823c800760d52001d8283800760a26001d81a38007608fe001d81a48007608d6001d82a0800760a62001d82788007609ae001d825c800760546001d807f800760206001d8082800760046001d82ea800760e22001d82718007603ca001d810880076051e001d802e80076060e001d800e801f60c3a007d82f7801f60552007d8141801f606ae007d82f18134a00bb0421002ec0b3400bb03d9002ec169400bb03b9002ec11e400bb0287002ec093c00bb01a9002ec1dec00bb05a7002ec0f240e29001d806f8007601ce001d840180076090e001d80a980076003a005d8349817b2004703d90011c0ee4004704790011c0724004701fb0011c12cc004701d90011c076c0047042b0011c10dc004706450011c08ec004703050011c16ec0047027f0011c06440047060f0011c036c0a45) (ReplayFast.packedGroup 3 0x2380238008e0be200238080818d2003b02a3000ec12e4003b073f000ec0154003b07e7000ec03cc003b04ef000ec1084003b0435000ec1384003b0503000ec143c003b06a9000ec14f4003b02cd000ec0f64003b03b9000ec0b2c003b0371000ec1a6c003b04d9000ec202c003b070d000ec0d1c003b0349000ec144c003b0507000ec13ec003b04f5000ec14ac003b0027000ec13f4003b0019000ec029c003b013d000ec12bc003b0131000ec010c003b0117000ec18ac003b03a3032e4006608420019821a8006609c20019840480066100e001981178142a001702bb0005c1cfc0017048d0005c12e4001700050005c0004001702a30005c13bc001706a90005c14f4001702cd0005c0f640017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d81b880076086a001d8210800760fce001d800e8008e0a4e0023827a8008e09f6002382838008e0a26002381a38008e009e002384058008e0262002381b98008e06ea) (ReplayFast.packedGroup 0 0x760e7e001d802a800760546001d827780076059a001d81ec800760596))))
def a17 : List (Nat × Nat) := [(5,0xfe078039018006f0308140050020), (12,0x65e2d306942800c005f827c10007f01800b4050020), (14,0x78030017e08003f81b80c205002080b4050020), (46,0x6941dc0e406783341600af054024405c026)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1041 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1041 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1041 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1041 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1041 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1041 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1041 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1041 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1041 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1041 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1041 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1041 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1041 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1041 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1041 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1041 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1041 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1041 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1041 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1041 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1041 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1041 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1041 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1041 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1041 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1041 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1041 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1041 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1041 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1041 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1041 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1041 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1041 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1041 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1041 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1041 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1041 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1041 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1041 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1041 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1041 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1041 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1041 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1041 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1041 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1041 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1041 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1041 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1041 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1041 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1041 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1041 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1041 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1041 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1041 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1041 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1041 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1041 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1041 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1041 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1041 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1041 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1041 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 22, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1041 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4054) : outRef i%2≠0 → outRef i/2<1041 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4054 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4054 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4054 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4054 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4054 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4054 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4054 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4054 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4054 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4054 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4054 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4054 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4054 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4054 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4054 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4054 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 17, newAt (1024+i.val)<4054 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1041) : newAt i<4054 → wantedMask (newAt i)=get4 s18 i := by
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
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
