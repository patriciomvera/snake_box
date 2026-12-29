import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x59c16b05a823c070c1c205981692bdcae72afc0f703e00fd03ecabe03200b307901e202bcabd0150aa0069803a067c19d0670036013804f01400c7014812900cc03102b40ab047c11c046c02e00b402c02a00a702980e103740dc027809d027006d01cc06f01b8023008001f007801b else 0xfd0422072c3232c0418f06441900bd43de0f7c3d90f0417f05d817505f817c0c741740c703662c00ac22a601060b7810704281090bc812c0bbcac103302c50cf009102f033d02ec33802e033701f407e01e8ae3004c0430bc404201002e82a042cb0b0c2be2b4c27e04e41700714168) else (if page < 3 then 0x2c18ac82abc10d043811204404ec03100c3150c0c0150053f2c1005a017804b0128049141004701184fc2d20b032ba8ac5096425a0eb025d097025b0f082740ef83bf111449c090824608fc2480e782400e682490e7c241091439d121420b0db82060fe81f10f8833e0f844460734325 else (if page < 4 then 0x2b98aa52ec4b8a2d38b092be8acb167026509a0267092c5910930593093424f174859009445f0164820f084c20e15b420d15b021117b856b2b941bc07441d5074053007501cf14bc1d3173c52e2c1c193062c18514b018815a418214a05270628189163818314a852906185672e70b4b else 0x1238bd817e047b11e860111d447711e05f51974be42f5cb8e1768439112444b179442d10bc5d51750432175c6402b7c3eb1ad0be32ed0b520ebc3b40ec03b30ec866816cc6740e903a10e883a30ea45990e943a7199c3700dd45711960bb30cc03270cb053518a832a18e8b500b88b1c))) else (if page < 8 then (if page < 6 then 0x568160057815d1ea07c304581171cb072a1ca47841e087811c9c7251dfc77e1ea40d51eb47a71e907a31de47761dd4099018875c1d547511c7471b1c687190064b2112b44c2130c4c7187c4c818804cc1a444c918844cd1a484ce1a4cbf32fb8bd92edcb902d54b452b40605124048f else (if page < 7 then 0x1ff08e20e503910e409081ecc8b91ec433323ec8e30c4c3170c547651d888b11d808b022b075f22a873c234c73b231c7040ad42b70b702db22287f220a87eb1fb88691fc07ef20a085321d022e08d823208c423007f878d211078b1e2483d20f078706fc8171ccc7321cc480c202c7ff else 0x248495f21bc91d25e4871261447e11fc480217490e216085c2434977216c90c25e84661190462118c84b251484a212494310f443f20b883223b082d20c48ea256883023a4960256c417107441a106481b207894220748d6250093f0f9c93b24b83b50ee47fe1fdc8e41fd89091fe491a)) else (if page < 9 then 0x201c80627b4801272c9ca202480827dc9cd1624582161858516107e1158855a156c55e157055d1ef879c1e687991e60797276c9ce148c51d148051f1db87441d0c7421d049bb1cfc9b826dc9b226b087d12e44bd12f04bb12e84db13444d722144d2125049521b491e21a88722480873 else (if page < 10 then 0x245c9f527c8a4d24589f427cca60195464323b88f327609d529288f223c4a5318d861c185861a1864618185c88c223889121e087927eca3017f45f917f05fa17ec861219486027c4864218ca2e27bc5eb177c5db17785dc177483a20d49d420e49d320e0a1b27485cc168080a20109d0 else 0x265ca3f1b8c6e11b806df1b746de261ca6825f898028cc97d28c898128d0a651b346cb1b286c91b2096d25bc97428a49642598a20258c965259ca212960a741ad8a4f1a3068b1a246881a5069c1a546991a7c6961a689301a746971a6c6a0282866f19b892324a09ff299c6631980912)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x1b406be19ec66c19786541904625183060417d85e917605b6166c573152c53714304f3129048d11e444f10d03d10eac3760d1832d0bf0289095421407e01d606d418c04d80f50318086013499d26789a1290899f2688a432690a6f26809a329109a52698a711bc06ee1bb46ec1bac6ea else (if page < 13 then 0xa7c41c0a783930a703600a6c22b08a822908a022708982250890220087c21e087421c0868217085823708541530538163051c145051014104f06ab184c55611784160d6870e0ab822c05544c60b602d20b38bf82fd8bf429c86b229b868f26704c124e83d722a42b81bec6f21b946d7 else 0x1a3461d15f85781628550159054c1460524143c4b312c84b112fc4aa12a445d117045b1168469115045311484501054412104440e10784091020407100c3790d643580d583550d503520d883510d4034f0d3034b0d283480d1c3100c3c30e0c642ff0bf46ac22902b00a885610a84467)) else (if page < 15 then 0x3064c863060c853210363305cc833208c153204c800c68c1431fcc133048c1131f029631ecc0b31e8c0a31e4c0931e0c7708e0c08301cc0631d4c0531d0c7307fcc033008c7131c01c03000c6a31a41642ff0c682ff8c670260bfa2fecc660060bf91b606c018486ef17106e21b306ad else (if page < 16 then 0x32a85ec30dcca830d8ca732985cd30d4c343294c3332905b830c8ca330c4ca2328458b30c0ca0327cc9e1594c2d3274c9c326c52530a8c9730a4c9632544c03098c943094c93324846a3090c91308cc90323c41f3088c8e3084c8d30803ef3074c8b3070c8a306cc8932203953068c87 else 0x17d05d617445c016ec5b90fec29d0a5c0e708080e401e01c601d4011075c21008201ca07040b402b00a3028409f011403d00ec0320098024008401d02dc03f009c6f133006e432fcc4b32eccba3114cb832dc6563104cb53100cb418dcc3e30f4cb0189cc3b32b8cad1878c3932acc38))) else (if page < 20 then (if page < 18 then 0x204080f203419706606ff253c7121c40862216870d20dc82f1c308261e5878c1e0077d1dd07341cb472b1ca07211c6070b1c2478f1cdc7231c287080f946a61a943420be050b0b582d50b5065f19086340a502aa197062f18a01f4151c1f617bc54506c450806cc5d3174050617dc5d9 else (if page < 19 then 0x2370a572950a5223048c426d48c329388c2292ca552930a49214484e279885028c49e5213ca2f279082520889c52090a1e208ca1c270ca1a2850a122840a1d2844a0f13d44f713e04e2138c4e425388bf252893e24f493c228885e1eb8856215084121001de077c8331d7882b20a475b else 0x1ab86af2274a0d22643d30f508eb12d489527e887e2838402160094c255038a08f425430305ca1a8c6900fc00f921d400d2198c513140c4c31186fc2554771057ca5132c45c9044c95e1c0470318d49532fd4702269c6fe29408a83268c993260c6d31b0903279ca61297c8da23749c8)) else (if page < 21 then 0x158c8a300f8161303487f0650009303815706e0295056431e055023917208800a4c46b3040881040028f108040a132c7051c180a504644b8260898f08cc22d097c9181854577160423508d087710989f91b9c876286016e26407002978c0f0fe03641a906d11b486ba1ae09461ac46b0 else (if page < 22 then 0x4bc272153464f09a86fa22f089a1a0c9921b1846e10a042725586dc185032f0a203aa11c0260095846f10cc60b1374a48048089828646322270a13285c3d2056015611948e015806db22788002450521100417128582582fdc028040800c0a2c0031c1c1b700ac63825844df146c557 else 0x330428a04dc13003d816526104a6051866b1268493219ca15167850e1564269019810c09b02e109846c4098c4de09884a5042c3961f0895716d40a4)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x23447f230987221becc3f05a889e307070805782eb087872b1cc4028040c6be16108c8315c056016803e0dc03771a182d4040410c1f0838b331c6b326286df08e41db01d013f05b0136041089d135c105233413304bc23809083cc30f0cc7040868710ec00105f836b061c24e064c257 else 0xdc45ad09a028c1cb041913643c314c88dc094c8d01be07d0077827b331cc5f331c0433108cc715dccc7331c4cf0648cc7331ccc707d849e0ef874c1680058331c099331ccc7331ccc713486e105c06f71be8c310e24cc71cd824f331c4d41c9839f331c24307acc2e052c16b1c70183) else (if page < 3 then 0x1cdc53109946ca331c732331cc47331c71e1c9433f331c2371b247451aa8cc7331ccc70d04cc70950cc73078707234cc1918a07330c1400e124c255307cc2c30e0c3b1cc0c3e1c840d2310425a331c920331ccc71ce8cc731245a3233c4d816e012504383b7006c0ac16a8c4f3148c5b else (if page < 4 then 0x17f4cc7331c653331c5ff331ccc7331c5fc331ccc7187018218745b90d44a3f1d34cc730a46ec2a70a2d331c5fe331c506331ccc7331ccc70a14619186ccc71868cc7331c5072988cc7331c7271ca472e331ccc71c90cc7331c723331c23e331ccc7331c6cc331c97d1b20cc7331ccc7 else 0x331ccc7331ccc722b0cc7233872a331ccc7331c42c331c5dc331ccc721646fc331ccc704dc40f1fd440e331c5d9331ccc71c7ccc7331c003331ccc7331ccc7331ccc73118cc7331c6000468cc7331ccc7331ccc7331c2510e6ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7))) else (if page < 8 then (if page < 6 then 0x331ccc7331ccc7331c14f054011d331c74626b4cc71c803b5331ccc7331ccc7331ccc7331cc32331ccc7331ccc7331ccc71070cc7331ccc7331c15d331ccc730b472d22c4cc71b34cc7331ccc7331c6cb331ccc7331c26d331cc55331ccc7331ccc7331cc4b17b0c5d331ccc7331c06d else (if page < 7 then 0x331c9c41688cc7331ccc7331ccc7331c634331ccc7331ccc7331ccc7331ccc7331c597331ccc7253ccc7331ccc7331ccc7331ca2c22accc7331ccc730e48aa098886f1ca070621ec16e0984cc7331ccc7331ccc7331ccc7306ccc7331ccc72168cc7331ccc7331c260331ccc7331c18a else 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331c734331ccc7331ccc718d4cc7331c269331ccc7331ccc71ce0cc730d00af00b8cc7331ccc706c0585331ccc7331c53f331ccc7331ccc730cccb81b5ccc7331ccc7331c2b5331c9b8331c57910d8cc71cd4cc7331c169331ccc7)) else (if page < 9 then 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7 else (if page < 10 then 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7 else 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7 else (if page < 13 then 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7 else 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7)) else (if page < 15 then 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7 else (if page < 16 then 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7 else 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7))) else (if page < 20 then (if page < 18 then 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7 else (if page < 19 then 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7 else 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7)) else (if page < 21 then 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7 else (if page < 22 then 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7 else 0x331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7331ccc7)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x104042019008e101080740230404201d008e1020808403f8404201f00cc1010807c0330807c0320118403e01d008c7c23b1f08cc7c2231e04f00f804001f00d005801d1e04f017804001f00d005801d1e04f017807c02000f806801d1e04f017807c02000f805801d1d088c7013805c01e008003a01a0065b00f806c0176c07601d00ddb00f8074037f00e806c01719088c6013005801c008003201600445c2135c06e01f00bd700f805c00f5c06e01900bd700f806402fb807c032017f806402e00788024006002000880380180088802400a002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401c0089e02f00f803e780bc01e0079e01f007801e780bc01e00b9e01f007802e780bc02200f9e01f008803ef00f804401f3c02200f003de011007801fe011007801e7804401e00bbc02200f005fc02200f005cd016804401b3403a011006da01d00880366804401a00bb402200d005f402200d005c20190088026480a4022009920190088026900c804401324032009003c9008802400f48044012007c804401200783021808c02600b0038010007,0xd610d330d050cd70ca90c7b0c4d0c200bf30bdd0bc70bb10b4d0ae90a850a210a0b09a70979094b091d08f108db087708610833080507d707a9077c075006ec0688062405c0055c052e050004d204a404760448041a03ed03bf039203660338030b02df02b102830256022801fb01cf01a201740146011900eb00bd009000640000) else (0x3c8104072035f204101c80de080e406e0198203901b80a66e11f9b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c0169b02d80ec03e01b80c804c016ee037019809fb80e406e033b301d80dc0676603701a80ce040e2041018f102080c4023c4062029008c101880a4023c406202f008c101880bc023c406202f014e202f0148046080c405e029e203101780b65e11f9784465e1079702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede03f017809ff017809c01ff80c405e027968446580ac03600f006002d0150033d01680ac04bf80ec05e02b9502a80d402e01600ac04400ad602f015802f580ec05e02bec05e02b005eb01780b4057780b405600bec05e02d015e90148094013c80a404e009a404e025004c9c22f26053019806c028013808800d9c05e027003e701b80bc04fb80bc04e007bc052027003ee02f014809e4a103a503280b404b4a06501480969405a029012c8422b020610208086400a0030008403c01c00c004308104042011c2041010806708084032011,0xd420d140ce60cb80c8a0c740c100bac0b480b1a0aec0abd0a8e0a5f0a310a0309d509a70979094b091e08f008c208ac08960880081c07b8075406f0068c065e0631060405ee058a055d053004cc049e04700443041503e803bb038d03600333031d02b9028b025d0230020301d601c0019101620133011d00ee008a005c002e0000)) else (if page < 3 then (0x29e11fa784469e10ba703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00eba04d02581175813c09600bb604f025802f5816c09e04b9e04d025802f5813c09a04bb604f026812e9211fa403200b00500248118088008a403200d0058028012408c008ce057023801f3813c08e007ae04f023801f3815c09e047ae049023801e7812408e007ae04f024811e8212fa0847e82119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c0180082800c0040010407c0380180082800c00400104078038018008304102041018c081040620218102080f40630204101f80c70408203f01cc081fc08203ffe03f017807ff80fc06e01ffc06e02f00fff01f80ec03ffc07e03b017fe03b017807ff01d80dc05ffc08203f00fff02080fc05f0407e02f00fc101f80dc03f0407e03b017c081f408203dfa04101e8077e810407a02d8203d0168077e810407a035fc07603300dfb01e80ec067e80ec06602bfc07a03b019c081e4082039f204101c8067c8104072029,0xd4a0d340d1e0d080ca40c400bdc0b780b4a0b1c0aee0ac00a920a640a360a2009bc0958092a08fc08ce08a0087208440816080007ea07d407be075a06f60692062e05ca05660537050804d904aa047b044c041e03f003c303950367033a030d02df02b102830255022701f801ca019c016e0140011300e500b8008b005c002e0000) else (if page < 4 then (0xb1845ec6109b0853ec2141b084bec211fb08476c2111b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020be057027807ff817c0ae04fbe05b027807ff817c0b604fc205f027807f0817c0ae01ffe06102f815f0817c0ae04fc205f02d807ff81840be05bc205f02d813fe817409a01dfa06102e80770817409a01dfa06102e8136e816c09a01dfa05d02d8137081740b601dfa06102e816f081740b604dac845eb00d803001640ac0540240063c8164092019f206102c806708164092019f206102c8127c81640ae019b20570248067c81640ae049c205902b8067c81840b2057c205902b8126ae11fab03580ec05e02c015c08c016e2061028804788144092011e206102881278814409a011e2061028813688134092011e205102681270814409a049e205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04da785269e12f,0xba40b8e0b780b620b4c0b360b200b0a0af40a900a2c09c809640936090808da08ac087e0850082207f407c60798076a073c070e06e006b206840656062805fa05cc05b60552052404f604c8049a046c043e041003e203b403860370030c02de02b002820254022601f801ca019c016e0140011200e400b60088005a002c00160000) else (0x17e07f01fc0f4076037017807d7d0b0df01f808003e81e80e806c02e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7d03d81b40bbfc0f605b01dff03d81ac077fc0fa07b01dff03e81ec0b7fc0fa07b035de42cf790b0de42837807c02000f207603a01a00b17807c02000f20760340160071e40ea05901cf903a81a4073e40ee06902cf7033815c06ffc0ee05701bff03b819c0afe40ee06702bff03c81dc06ffc0f207702bff03c81dc0cf7508add01e807803a81c80c805401a7a81f40f2075b8859ee214fb884bee008003881b80d806802800c2e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3c4102071036f881c40de0518103f81c40dffc0de04f017ef033813c05fbc0d604f017f1037813c05ffc0e206f017ff03881bc09fc40de067017f103781ac05f0207d03881b7881b409a02dfa07103680b7e81c40da04dfa07103681aed614fb503a80f406e03601ac09402ae206902480a7c81c40d2029f20710348127c81c40d2065e206903380a7c81c40d2067b384becc0e603b01b80d0067023009ac6125,0xd710d0d0cf70c930c2f0bcb0b9d0b6f0b410b130ae50ab70aa10a8b0a750a1109ad097f0951092308f508c70899086b083d080f07e107cb076707380722070c06f60692062e05ca0566050204d304a404750447041903eb03bd038f03610333030502d602a8027a024c021e020801a401760148011a00ec00be0090007a00160000)))) else (if page < 8 then (if page < 6 then (0x1600a004882381180880086802c01400910470230021a00b0050024411c0880086802c01400910460220021a20b104882368413e091047e702b812008f045021801d9c0ae04f023c1140860076782bc11e087cf04f823c10f5e09f047821f3c15e08f045e7827c11e08baf04f823c1179e091047821e7c12208f043e7824411e08b9f048823c117a20cd0488236b0138090046822810800ccd056827411b9a0ad04882373413a091046d6827412208dad04e82341175a091046822e7412208d045e502a813408e046022c01590098048022410c0840046482a4132089c90548244113520990488226a4132089043e48244112087a9048822410f32091044821f1814c096047022010e006c084970010004081f80f80700300102040e2061020c081e40c20418103c81c4083020790388186040fa071020c081f40e20618103e81e40830207d03c81c6040fe071020c081fc0e20618103f81e40830207f03c81c6040fe07d020c081fc0fa071bf85f6fe171bf8586fe14fbf8506fe12fbf84b6fe111bf03f810007f03d01d80dc05ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03e,0xd390ce30c8d0c370be10bb20b830b2d0ad70aa80a790a4a0a1b09ec09bd098e095f0930090108d2087c084d081e07ef07c007910762073306dd06870658062905fa05cb059c056d053e04e804d2046e043f041003e103b203830354032502f602c702980269023a020b01dc01c601b0019a0184016e01580142012c00c800640000) else (if page < 7 then (0xc105882bc123e20b105782a7b817c0b005782a814c02eee05f02c015e0aa04700bbb817c0b0057829811c02ec105e82c415bda0ad0528237b41620ad052d882b414a08dea05d02b01560a204500abac1760af055e082e41620a9b805802a414c0a404400a3a01700b00548298148028e805c02c01520a604400a3a41620a9044f482a414a089e905882a414b620a90528226e41620a9052f482a414e0a5a90538294113620a905382979c15e0a7043f382dc15e0a7b7057829c10f6e0af054829f901680ac0540294144084b405602a014a0a20420093901680ac0528288108024e5056829404bca0a90528096020e10608287841820a1048f08304142099e10508264123c20a104e8247841820a104ff0828413e091c1050827c123c20a104f82678414209f04eff837c17e09fbe050027c134096047007b7817c0a004f826812c01ede05f028013e09a047007b7817c0a004f825811c01ede05f027c134096047007b701780a004e826811801cdb05d826c117b60bb04f826f6c13e09b045ed827413608bdb04f82741377609f04e826e7c13a09b045ec02e014009904b0220031ae0b704f825f5c13e097043db827c12e087d704c825c10fae09f04c825edc13e09904bf88344162091,0xe580e290dfa0da40d4e0cf80cc90c9a0c6b0c3c0be60bb70b880b320adc0a860a570a2809f909ca099b096c093d090e08df08b00881085207fc07a60750072106f206c2069306640635060605d705a80579054a051b04ec0496044003ea0394033e02e802b9028a025b022c01fd01ce019f0149011a00eb00bc008d005e002f0000) else (0x7f830417e0afff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f0107e830417b800bd05d02d015809c01e7e02f41740b40560270079f80c005e82d015809c01e7e830417a09dfd06082f415b820bd0568277f417a0bb04efe82f41760adfd06082f4177820bd05d82770417a0bb056ff83ec17e0bbfa05f02f01760b204d00ebe817c0bc05d82a813403afa05e02ec1640aa04d00ebe817c0bb05902a813403afb05d82cc137f60bf05d82cefc1760b304dde82ec16609bbf05e82ec167800b905b02d015009801c7c03001720b40540260071f20b90548267e41820b904cfc83041720a9c105c82a4133f20b905b8267e41720b7054fc83041720b7c105c82dc133820b905b82a7fc1ee0bf05bfc83dc1720b7be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0a604b00dbd817c0b7059029812c036f705b829c12fee0b7059825fdc17e0b7059df82dc166097bf05b82cc14fee0b905b82cefc1720b7059db82d4166033bb05b82d4167010788304163800b105702b01500900187803001620ae0560240061e20c10588247c41620a9048f883041620a9c105882a4123e20c105882b7041620ad048f883041620af,0xe0b0ddc0dad0d7e0d4f0d200cf10cc10c6b0c150bbf0b900b610b320b030ad40aa50a760a470a1809c2096c091608c0089108620833080407d5077f072906fa06cb069c066d063e060f05e005b105820553052404ce0478042203cc039d036e033f031002e102b202830254022501f5019f0149011a00eb00bc008d005e002f0000))) else (if page < 9 then (0x78834419a091e10688334123e20e106883374419a0c9048f8834419a0c9e10688334193e20d10678247841a20cf048f883841a20cff1068833c193dc0de068033c1940c60276f034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e02768833c18e08fec06e034019a0ca0620133701a00cd065031011804cec06803341940c40460133b01b80d0066832811804cec06e03341940c40460133b01b80d0066831011804ced068833411bd60db065822f6c19e0cb045f5833419608bdb066832c1179e0cd065822fac19e0cd065f083641a20c9e806c03401920c60620123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048e90688324113ce0d7063821f9c19e0c7043eb833c18e087e7064831c10fce0d7064831f3c1920c7043f3833c1920c7d7067832418fda0e506683179419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500102020c105e81070417a0a1020e082f4172041c105e82e4143820bf05081070017e0ba05b02b813c03efe05f82e816c0ae04f00fbfc17e0af04fff82fc16e0afbf05b82bc13ffe0bf05d827ffc17e0bb057ff830417e09f,0xf470f180ee90eba0e8b0e5c0e2d0dfe0dcf0da00d710d1b0cc50c6f0c190bc30b940b3e0ae80a920a3c09e6099009610932090308d408a508760847081807c2076c071606c0069106620633060405d505a605770548051904ea04bb0464040e03b70360030902b202820253022401f501c60170011a00eb00bc008d005e002f0000) else (if page < 10 then (0x7e83c41da0adfd07883b419be20ed0728337f41e20ed072fe83b41d60adfd07683ac19be20ed0758337f41e20ed075fd03b81d80eb06502a80d5e00e907303901900a80347883a41920a9f907883a4153f20f10748327c41d20e5064fc83c41d20e5f9074839c153e20e907382a7e41e20e9073fb03b81d00e706302980cd0007083781b80d80680183841bc0dc06c03401400608003841bc0dc06c02800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060e106e8344143c20dd06c8287841be0dd050ff837c1ae09fff06f836c13fc20df06b833ffc1c20df06dfe03801ba0da06a03300b9c00dd06d035019809c02e7e03801ba0da06a02700b9f80dd06d035019809c02e7e03801ba0d406602700b9fa0dd0668277f41c20dd04ef0837419a09dfd070837419bfa0dd06d8277841ba0db04efe83841ba0dbe106e836c19bf40de06e036c19409a02d7c03801b20d606a03200b1c00d906b035019009802c7c03801b20d606a02600b1f00d906b035019009802c7c03801b20d406402600b1f20e106c8267841b20c904cfc83841b20c9f906c835c133f20d906b8327841b20d704cfc83841b20d7e106c835c193ec0de06c035c18c09602b78034419c0cc06402400a1e20e10688247c41a20c9048f883841a20c9,0xf1f0ef00ec10e920e630e340e050dd60da70d510cfb0ccc0c9d0c6e0c3f0c100be10bb20b830b2d0ad60a800a2909d2097b092408f508c6089708680839080a07db0785072f06d90683062d05fe05cf05a005710542051304e404b5045f040903b3035d030702b102820253022401f501c601970168013900e3008d005e002f0000) else (0x7f83ec1de0bfff07d83dc1bf0007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07a837417bfa0fb07a83b7fc1f60db05dff83ec1d60bbff07d83ac1b7fa0fb06d82eff41f60eb06dff83f41f60bbff07e83ec1b7fe0fd07d83ae000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83a41b20b9f907b8364173f20f707a82e7e41ee0f506cff83dc1ae0b7ff07b839c16ffe0f7073835fe41ee0d705bfc83dc1ce0b7ff07c83dc16ffe0f907b835ffc1f20f7073c041fa0f907afe83e41ea075fd07c83d41cb0007883b81d80e806801c2000f107703b01d00b00384001e20ee07403401600708003c41d80e806802c00e1e20d105881c6020f106881c7c41d20b1038f883a41a20718083c41d2071f107682c40e3e20ed06881c7c41da0d1058f883b41d2071f107782c40e3e20ef06881c7c41de0ed038f883bc1da0d1fe07803bc1cc0ce05701bbf81de0ea073033815c06ef1077833c15ffe0f107782bffc1e20ef067c041fa0f1076fe03c01da0ea07202b00d9e00ed07503901980ac0367e83b419a0ad,0xeb70e880e590e020dab0d540cfd0ca70c500c210bf20bc30b940b650b360b070ad80aa90a7a0a2309cc0975091e08c708980869083a080b07dc07ad077e074f072006f106c2069306630634060505ae0557050004a9047a044a041b03ec03bc038d035e032f030002d102a20273024401ee01980169013a010b00db0085002f0000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0xf903cfb81dfbc0dfda06deb035f481a79c0cfc2061df02fee81776c0b7b2059d702be881473c09f9a04dcb025e481271c08f8a045bf01fde80f6ec07772039b701bd880c6bc05f5a02dab015d480a69c04f420219f00fce80766c037320199700bc880463c01f1a00d8b005c480261c00f0107883841830107c83841830107c83c41830107c83c41c30107e83841830107e83c41830107e83c41c30107e83e41830107e83e41e30107f83841830107f83c41830107f83c41c30107f83e41830107f83f41830107f83f41e30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07e,0x860084b08360821080c07f707e207cd07b807a3078e07790764074f073a0725071006fb06e606d106bc06a70692067d06680653063e0629061405ff05ea05d505c005ab05960581056c05570542052d0518050304ee04d904a904790449041903e903b903890359032902f902c9029902690239020901b2015b010400ad00560000) else (if page < 13 then (0x17403a011db028c06d6c036011d7028c05d5c02e011d6028c0595802c011ff02780fc01efc04f01f003df009e03c007a780e601ef004f01c003dc009e030007a780aa01ece04f013803d9809e026007b2013c04800f60027808001eba04f00e803d6c09e01b007ab813c02e00f56027805801ea804f00a003d4609e00f4f008c03dfc09003f0043801200600086a8240021800900200042e812003a0085b024006c010ac04800b00213c09000f0042140e7c00850306602140997408501d5b021406d58085016518216140473c08500f480214021ea0f106081d40e2041f507882940ea071012f8830414a0710208097d41660a503a80cc04bf00e0fd03641a5e006c8349f507a7d40e9f10787c40e1c1060704081b30596cc065a505269404901040ff81fff40fbf607b,0x951092f090d08eb08c908a7088508630834080507d607b4078507560734070506d606a706780649061a05eb05bc058d056b0549051a04eb04c9049a046b043c040d03de03c903a7038503630341031f030a02f502d302b10268021f01d6018d017701540131011b010500ef00d900c300ad00970081006b0055003f002a00150000) else (0x1e00d50387003540c1fc0ce03f013b8019c0600276a833809dc00cc03001335419804cce0660138099fc0c803f012354190048cc0640130091fc0c003f0103f018007c0207c03000f0040d50600103000aa040ce0600138081fc0ba03f00ebf017407c01d7c02e80f003aba03980eb5417403aba02a80eb3817404e01d6602e809803ac005d0100075fc0b603f00dbe016c07801b5b01cc06dc00b603000db5416c036b602a80db3816c04e01b6602d8098036ba05b00e806d6c0ae01b00bbf815807e0167e02b00f802cf805601e0059580730167802b00e002ce00560180059aa0ac0165601540599c0ac02700b33015804c0166402b009002cc00560100059740ac01d00b2d81580360165702b005c02cfe05401f8051f80a803e00a3e01500780146a82a00516c0a801b00a2b015002c0145181cf54147aa023ce027008f3014604ccc026008ee814603a,0xa610a3f0a1d09ee09bf099d096e094c091d08ee08cc089d086e083f081007ee07cc079d076e073f071006ee06cc06aa067b064c061d05ee05bf059d056e054c052a04fb04cc049d046e043f041003e103bf03900361033f031d02ee02bf029002610232020301d401a501760147012500f600c700b2009d00880066004400220000))) else (if page < 15 then (0x2fd179445b7e8bcf7e0bc622dbf05e5bec5e38b015802cbd05d3114de82eade62e9de42e788a6f21746f1173e2805400a2ea16fc447750b83748b7a223ba05bb111dce2dc888ee716ee22051008ae016b6df16a443f6f8b576f0b4e21fb785a9b745a510fdba2d3db82d2c3c09e00f5ac2cb8876d5165443b6a0b2621db50595b4c59110eda62c9da42c8c3809c00e5942bf8866c915f4433648aff640afb0c02600315a0aa6211ad0555acc553840120010aa853f105d542a0d52105d5229fc1408a005540295881e9f081e9f14ae06043001a950817f81f807e03e7f03e00fc078fe07001f80c1fc0d503f7f01f80abf80d503e7c03540f1aa073,0x7da07b5079d077807600748072406ff06e706cf06aa0692067a06560631061905f405cf05aa0592056e05560531051904f404dc04b7049f04870463043e041903f403dc03b7039f03870363033e0319030102e902c502a002880270024c0227020f01f701df01bb0196017e01660142012a00fb00cc009d007b0059003700150000) else (if page < 16 then (0x3771b6e5a06d016b6e1b1c4afb70d93b68d8a257db46c7db06c59581ac056d906b312aec63588957631acf621abc4abb10d632a03500a9ac8d3a24fd6469fd6069b127eb034eeae34dc9c0ce02769e34489374f1a2f4e1a274d1a1e4c06601334519d4493a28cefa20ceba18ce7240320091980c96241cc064dcbc649120e5e325e5c324c800c002064c31b88ef2618e72518d4477928c6f920c6b1d02e80758e0c46237c70625c6c62111be36311e34310c6c0b601b62430788d712184711183446b888c1f880c162358d0168034c205fb117e102fee0e2fc88bf0717ef0617dc45f830bf3828bef1702b805d7f0bce22dbf85e9,0x7a2078a076607410729070406ec06d406b0068b0666064e0629061105ed05c805b0058b0573055b0537051204fa04e204ca04a60481046904510439041503f003d803b3039b0383035f033a032202fd02e502cd02a90284026c0247022f021701f301ce01b60191017901540130010b00f300ce00b6009100790061003d00180000) else (0xe605be6057b6057e6055b6055ae055ea03d01ae6023940477403a00df404201d8403a00de4032009b202100ce402e0098b02580ac03600c005c00d32019aa01dd403ba8067a019ac03600bac01e00b9600d005d600d005ec01a00b8e027003c700b801e700b801e7007801e3802400f3802400f7004801fc0120078c0171801ec00f3f03f80fde48eff3e03f00f9df8ed7da8eaa273eac743ea8741e8472d135f42397f40396cd40ea03572e38c899f971c6f961c5c4cfcb0e333303980cdc68e0a265e30703132f16381cc80e40327043778987821bc7811bbe600700183781b6c4b7bc0dbbbb8db225b,0x7540740072c0718070406f006dc06bb06a80695067406540634061405f305d4057d056805540541052e051c04fc04dc04bb049b047c045b043a041a03fa03d903b9039a037c0369035603450321030902e502cd02a8029002780253023b022301ff01da01c2019d01850161013c011700ff00db00b6009e00860062003d00250000)))) else (if page < 20 then (if page < 18 then (0x6c826412f7209904bd0826412fac0b604c025c10c016d605b027812e08600b6a02d01380980426a82d75410b6a085d504eda82767410baa099b504ccc821674133960ab045d5826c1173608f045e582341171e08d045d3825c10f8e08f043d3823c10f2e08f043e3822410f1e089043c682162410b4608ba3043c5821e2c10b0e085e6033ee073ea073d604b015e7023809fb819c08fd40ca025da065012e90328097ac0d7ce067e5032d880e406a0330190045cc047cc0d7cc0cb9c0cb6c09601bf605b025df02d806fd81740b7740b604bae04700bf702b811ef815c02fdc0be057ee05902bd902b811f6c0b7ae057,0x77f075d073b071906d00687064b06360621060c05f705e205cd05b805a3058e057905570535051304f104cf04ad048b046904470425040303ee03d903c403af039a03850370035c03480334031302f202d102b0028f026e02590244022f01e501d101bd01a90195017401530132011100f000cf00ae008d006c004b002a00150000) else (if page < 19 then (0x3bc1ce0a7f7077839fdc1d20e7ef074839f9418a0a5f50728297d41ca0c5ed0728297d41da0e5e90728297d41d20e5eb073f583979c1cbf60db04ded832c137f60db065ef836c137f60df06def836c197ba0db04dfd83741b7ba0db065fb835c12fae0c704bfb835c18fbe0d704bfb837c1afb20d704bfb83641afb20d7063ef83641afea0d5dd06aec83576c1afb60d5d706aeb03381900c7043011b981ac0c8063821808dcc0d6067031c10c046d4066032018a0840227203501900c50420113901a80cc0628210089ea0bd05ade82d414bea0b905afa82d41677a0b5059dc82d4167660a3dd05e8276f413a08ddd0508276f414209ddd04e826ef413a09bda05d027013608a00d6d02e813c09b045006b64172099d904c822764142099b9050826684132089,0x936091408f208d008ae088c086a08480826080407e207c007ab07960781075f073d071b06f906d706b506930671064f062d060b05e905c705a505830561053f051d050804f304de04c904b4049f0456040d03c4037b033202e902c702a502830261023f021d020801e601c401a20180015e013c00f300aa00880066004400220000) else (0x3e01ea0e406a02d00e9f80f50720350168074ea0730390145b40d606a5d02d81680b30515b02d01660a20195d02d01660a20194001f20f407883601700a980030417c0b80580274081820bf05a02cc15e0a2ff06f835019f0007083781a80cd0648283fc1c20df06a69406bdc0de068033c18c08b0276cc1760b5b4c57d05af702f81600af053021810802eb5057d04e026008202100fef036381fc0be01fc4457d114888f781b1c0b4056fa06941e2071e003d41e2075038e242bf88a44460348f017804001f00d005801d0007083601a00cf060827eaa14ac0140068d043009df2627fefe27deae273e5e26ba204502181096a0afe0b5da05d027013608ad006682c014009f048822c021c141cdd08e0bbc0db66c702d015a5a12b05380dc05e02e81640a004f0076cc1760b7d406082d014209f0427083501820b40508213801b2032e9416bf00d24001c20de06d83501a00c905a0280109d00d8068032418c0c4d406082d01420910427003640e5e0028f3b19873a197f391976bf15a6be159fb41d60abed075832fec1da0ebef07683af9c18e0a7f7073829fdc1ce0c7,0xcfa0cb10c680c390c170bdb0b9f0b630b0c0ab50a6c0a3d09e609b709a1094b0928090308a00847080807d607a40774073706f806a1064a061805f405dc05c405ac059405650540050404a104890471043203b30390034702fe02db02c502af023101e8019f017c0166014e0136011e010600ee00cc00aa00880066004400220000))) else (if page < 21 then (0x6c6343835019804cd406403141474e03701780a004f024807c00fa00b0057828814009104600431115f445e2238003841b80d70680282ac10007083501a00a003b01780ae04600b6602b012008e022005001b1215fc45e223d0058028012208c0438042d415fc038018afe27312a83f80fc022d0058028012208b0440042e008003881b80ca05002680c0053a80d006682d01600a0048822410e08400855429584b815c06e02f014009e03e01800bc04001fafe0558003dc1c20d70680282bf895417403a01163712a82e8075888afe2238003ec1c20db0680282fe06e02f016c0a004f01f008003e00ec4857f051024411408901a00a00456f44aa0b601b57d12a82d80b405601b7883041740b405982880e2041fd07083741b20d405a0213b41a80cc0628212b80dc05e02580f806002f00f805801c00bce057027812008f0074001820bc05b82c01400408003f41e80ec06e02f2000ff07703781a80cb06382fa000ff077035017c0a004f823803d7c0b6050027c134098047021803dfc08003f81b80c205e02d814009a03e01d8083660df06a033c1800bf0574001c20de06a034014009b04b8182000ee07083781a80d0067828011c0600277703781a80d0067826c12e08e0274001c20d4068030417c09f047007a000e106f03501a00c105f027c11c01ee106f835013fb301d80df841be0d4067c001fe0ee06f035017c0b704d81fb7c1a80cf04fec706ada82be827013002100f8046000ff07883ac1bc0db05f4001c20de06d83501a00c105a0260109d00e060eac4057d111d98288076035fe07e03e01e00ea07300b2720397e03ec1d40da05d01ebf81f60ea06d02e80f5fc0f807b839816c076fe07b83981ac0b603b7e03e01ea0e406a02d3f01f00f507203500e9f80f807a8350168074,0x14831444141513b1134e131c12d2124711f211c0116a113810ec109610250f9b0ef40edc0e920e530e210dfc0db20d340cc10c8f0c430be00b8a0b4e0ac40a7b0a2409da09760905089507fe07a7073606ab063b05ca054c051d04fa04cb045a042b041303ba036302e502c0029b026c021601ff01b6016d012400db009200490000) else (if page < 22 then (0x1aa04f017803fe014007f0354180020a704001d80eb06a81b80a204ce106a82440f2071034da80b003801aa079028008354103e20d506082c414be20ea07483241450007e83c41dc0e406802c01520a20386a82fe000f606a82e00f1aa0c102080f40777e07f03c01aa08003b80f806f3509982fc0fe06a82000ee07101f00de000fe07c83541700b68003e81aa0bc03e6a833c14009f0488182820fe06a82b810003e01b80cc055aa0c00308087540fe06f017df81fc0f606a82e010006e01f00ee800f106a830012208704000f8076020fe06a830010006e01f00ec056020bf03f81e20d505682000dc03e01dc001aa0b803f81dc06faa05f808384182041fa06c82020e1d5017804401ffe0ef07202bc145bb81aba506a8197fc1de0e4067828b4a0e506ae2206aea80c7401600a9050027c1220870086082c013e091046022010e010ff07e83041760aa04d00eb4a0ad054f8835415a0910267883541820ad03e7f83c41de0e40517883841aa0c1048e941ca0adf106a82a4122048d9835406b6a01aa0410108046bf83568010107883841aa03e01b80c0041f40e006ca780bc05002480f806e02000f804401c00c003d3819c07203701780a8050027813409202200740804400a0034900c803401600a004a02284022009002800c002400d0202122805401a0070031bc0d8e14e03701780a004f026803800fd00e060668003fc1f40f906f030416fa50608106000e106c03501a00cd064828011a0880244001c20dc06a034019a0c9050023011204c,0x118d115e111410b01067100e0ff90fbd0f810f030eee0eb10e750e110d920d480d0b0cc20c510c220bf30b820b040a940a2309d909c409940964093508f908e108be0882085f0847083207cf076c071606f306b7067b063f060305e005a405810542052a04b9049603ff0367033702e002890272023501b5019001390116008b0000) else (0x26607603541a00ce033013354182021d983c01aa0c1050003f660d506803041720a5050010001fb307883541820a0008003b660f106a830417a0a00086cc2fc10107883541820bdd9835407fe20d506783041780bb05c828007c010f8835412207d036df81e20d506082f007d7e080035417007d01f6a827bfc1ab4e078835419c0c105002440e2050f106a834019e0910388130091aa0d0067824411604cb5016007883801aa0cf04881c40a00209703540dc03e0070034013b30d284b81aa06e01f003ac00e006a81700b00209703e81aa0bc05d81b807c026bf03f81aa0bb02080f4041ec0f106a830416e078b5016006a81c40c204d0106cc1e20c1020d001aa0c005d80f4041aa0c001fecc25c0d503700f805a00ed501777034019e0ca063023be01ee0e606b02dbe210006a83380a30a045013c09a02a00d004401c00b,0xa0209aa0988093e08cd0876081f07c807a5072806eb06a106570642062d05bc055905100490043903e20398033402dd0294023b020b01c1019f0148013300ea00ae00710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1442 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3265 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000214000000000000000000000000040000010000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3266 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3266 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3266 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3266 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3266 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3266 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3266 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3266 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3266 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3266 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3266 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3266 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3266 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3266 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3266 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3266 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3266 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3266 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3266 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3266 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3266 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3266 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 34, refAt (1408+i.val)<3266 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1442) : refAt i<3266 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
        · have h := seedPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3266, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1442) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3266, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1442
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb09012ac2ca404ab0709012ac2b6404ab024d012ac192404ab0ac7012ac2c2c04ab06ab012ac2ae404ab05cb012ac031404ab00c7012ac090404ab0615012ac0a4404ab028d012ac0a1c04ab068b012ac1a2404ab0759012ac287c04ab07eb012ac1f8404ab07d5012ac1f2c04ab0997012ac1f0404ab07b5012ac1ea404ab08f3012ac2a8c04ab0795012ac1e7c04ab078d012ac1df404ab076f012ac1d8404ab074f012ac183c04ab023d012ac050c04ab0aed012ac2c4404ab0385012ac095404e309ad0138c0f7404e306c30138c107c04e30a9d0138c169404e306fd0138c1c0c04e301a3057b4095616120255832480956158e0255811e809560286025585768095615720255854f809561322025583948095611e202558547809560e22025583458095611e60255836a8095613ee025580578095613920255804b80956108202558349809560076025581d98095603460255820e809560b5206fc8126c2cac049b02550126c0cc40499025581468095605160255859a809560c1a0255811e80956028602558584809561652025583848095615b2025582e58095615ea0255855c8095611e202558547809560e220255854f80956132202558394809560e420255838c809560dc6025580a080956161e0255836a8095615aa02558084809560e260255806580956108a00c68126c16d4049b02410126c1854049b02910126c1a2c049b06890126c1d64049b0a1f0126c1fac049b07e10126c1f54049b07cb0126c265c049b07c10126c1ed4049b07a90126c23cc049b0aa30126c1e54049b079f0126c1e34049b077d0126c1dbc049b07610126c1d3c049b023d0126c050c049b0b090126c2bb4049b0b110126c2cec049b0aa90126c0e34049b0b390126c2bfc049b06fd0126c107c049b06f70126c2c4c049b05290126c2c84049b019f059240906051a0241814580906166a0241811e8090602860241859580906161202418594809060e120241856c8090615da024184d18090615fa0241830580906163a024185428090615e6024185638090615fe02418324809060dee024181988090608e60241859c80906167a0422811ec050c047b0b2b011ec2c24047b0b29011ec1c24047b0ad9011ec24fc047b061b011ec185c047b0621011ec268c047b0a9b011ec2cd4047b023d0120c0a2c0483028d0120c2c7404830afd0120c2cfc048303310120c2b1c0c91023d8380808f6141e023d84e0808f61056023d8561808f61012023d830b808f61346023d8560808f6157a023d8407808f61026023d840c808f6104e023d8412808f6103e023d849f808f60c36023d8310808f61536023d859a808f60dfe023d8584808f61652023d8384808f615b2023d857a808f6159a023d855d808f60f4a023d83d8808f60f7a023d84ca808f60f92023d83e9808f60fba023d83f3808f61366023d8405808f6126e023d849a808f60506023d8140808f615ca023d8361808f6135a023d836a808f604e6023d8138808f60ffa023d8410808f6100a023d84b4808f60fee023d840b808f604aa07f080a1c2cac02870b0900a1c2ca40287070900a1c2b6402870af500a1c2b3402870ab900a1c287c028707eb00a1c1f84028707d500a1c1f2c0287099700a1c1f04028707b500a1c1ea40287068b00a1c1a240287075900a1c24fc0287061b00a1c23cc028705c100a1c2d040287061300a1c1b8c02870b0d00a1c2b6c02870a9b00a1c183402870aa300a1c1e540287079f00a1c1e340287077d00a1c1dbc0287076100a1c1d3c02870aa100a1c192402870adf00a1c1bdc02870aff00a1c08f40287061700a1c268c02870b1d00a1c053c0287028b00a1c0a0c0287028100a1c17f402870ae700a1c1b0c028709ad00a1c1b5402870ad700a1c042c028705d100a1408f6047a0241838180906168202418371809060d1602418344809060eb20241850f809060fd6024183f0809060faa024183e580906132e024183e0809060f6a024183d48090611e60241849f809060c360241830980906153602418551809060f2a024183cf809060f1a024183be809060ede024183b0809060e9e02418550809060c920241856d809060dfa024182e080906127a0241849d80906090a024182d18133a047b0b09011ec2d04047b0adb011ec1704047b0b2b011ec1b8c047b068b011ec1a24047b0759011ec287c047b07eb011ec1f84047b07d5011ec1f2c047b0997011ec1f04047b07b5011ec1ea4047b08f3011ec24fc047b061b011ec184c047b0a9b011ec2a8c047b0795011ec1e7c047b078d011ec1df4047b076f011ec1d84047b074f011ec2a84047b0649011ec2b7c047b06f7011ec2bfc047b06fd011ec2c34047b0b29011ec1c24047b0ad9011ec2bd4047b0ab9011ec24f4047b093b011ec08f4048304850120c133c0483059d0120c1c14048302410126c0a2c049b02930126c2c2c049b06ab0126c2abc049b0b1d0126c268c049b06150126c2cc4049b0af90126c0614047d0241849f809060c36024183098090615360241858680906161202418594809060e120241856c8090615ea02418566809060506024181408090604de02418128809060daa024184d681b0a047b0b09011ec2d04047b0adb011ec1704047b0b2b011ec1b8c047b068b011ec1a24047b0759011ec287c047b07eb011ec1f84047b07d5011ec1f2c047b0997011ec1f04047b07b5011ec1ea4047b08f3011ec24fc047b061b011ec184c047b0a9b011ec2a8c047b0795011ec1e7c047b078d011ec1df4047b076f011ec1d84047b074f011ec2a84047b0649011ec2b7c047b06f7011ec2bfc047b06fd011ec2c34047b0b29011ec1c24047b0ad9011ec2bd4047b0acd011ec2b0c047b0809011ec2ae4047b0701011ec283c047b09c1011ec20ac047b0825011ec185c047b06ff011ec268c047b0af9011ec2af4047b0ac1011ec2c74047b080f011ec0904047b028b011ec204c047b0237011ec08f4049b02810126c207c049b05e50126c0614049b05f90126c09341685) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2810076c0a0c01db060d0076c08f401db01430076c2cac01db05cb0076c2aec01db07a50076c1ec401db07bd0076c265401db07c90076c1f4c01db07dd0076c1f9c01db0ab90076c23c401db0a8f0076c1c4401db07150076c2a7c01db09910076c1ca401db07230076c1c0401db0a0f0076c270401db082b0076c26cc01db080b0076c24dc01db09350076c23cc01db08e70076c26b401db0b170076c1b0c01db01410076c03bc01db02570076c094401db00ed00cac053c032b01f900cac2b74032b07f100cac1c0c032b00c500cac214c032b07f700cac2b1c032b0aff00cac1c6c032b080500cac1924032b06f700cac1ff4032b033300cac11cc032b0b2300cac09b4032b089300cac1bf4032b070500cac07ac032b059900cac065404ab0ae3012ac2a94078d024d8594809360e12024d856680936166a024d85848093615b2024d857a809360482024d8140809360bfa024d811e80936165e024d859b809360826024d85678093615ae024d836180936135a06d48120c2cd4048301430120c2cac04830b090120c2ca4048307090120c2b64048305cb0120c2ae4048302870120c0a2c0483028d0120c0904049b06150126c093404ab0649012ac2b1c04ab00c7012ac09c404ab025501c2c0cd4070b06fd01c2c068c070b003b01c2c2c7c0079027180a1809c6161202718594809c60e120271856c809c615ea0271855c809c60dc602718569809c602820271858781b5204ab0b35012ac0a2c04ab) (ReplayFast.packedGroup 1 0x1db024d0076c1b8c01db0b290076c1c2401db0acd0076c2cd401db0b090076c2b6401db0af50076c090401db))))
def a0 : List (Nat × Nat) := [(118,0xd983541760a1), (161,0x1aa021), (286,0x1e00d5), (288,0x6cc2fe0d5), (294,0xd983541820a1)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x241812f80906047e0241858d809060bca024182f88133a043b093f010ec186c043b00ed010ec187c043b061d010ec184c043b00ef010ec0f84043b0705010ec1844043b0417010ec08f4043b093d010ec24ec043b01cf010ec0744043b06fd010ec1bcc043b047b0267407e601de01f98584807e6165201f98384807e6127e01f9830d807e601da01f9830f807e60c3a01f98308807e6023e01f98309807e6047a01f98597807e6083201f9820a807e607c201f9859681c12032b0b0900cac2ca4032b070900cac24fc032b061b00cac03b4032b061f00cac1874032b061100cac047c032b061300cac08f4032b014300cac2b64032b0af500cac2b34032b0ab900cac1b0c032b019500fcc051c03f3028d00fcc0a0403f30b2f00fcc17f403f3025100fcc106403f304150575403be161200ef8594803be0e1200ef849f803be0c3600ef8076803be0c3e00ef830e803be0c2200ef808f803be0c2600ef811e803be028600ef856c803be15ea00ef8566803be157200ef836a803be15d200ef8077807e60d8601f980ca807e6028e01f98146807e6050201f98597807e60bfa01f98128807e6083201f9820a82baa032b06c300cac24fc032b061b00cac03b4032b061f00cac1874032b061300cac1844032b023d00cac2ca4032b05d100cac03f4032b070300cac169415c500ef849f803be0c3600ef8076803be0c3e00ef830e803be0c2600ef8308803be0daa00ef8574803be047a00ef84d1803be0c2a00ef8345803be11e600ef8525803be161200ef8594803be0e1200ef808f803be028600ef8595803be15b200ef82e5803be15ea00ef8576803be159a00ef855c803be11e200ef8547803be0e2200ef854f803be132200ef8394803be0e4200ef838c803be0b9e00ef80778065605020195814580656051a019580a3806560ba2019580ca807e6106e01f98057807e60e2601f98065807e6061201f982e180eb2032b029100cac0a3c032b028900cac24fc032b061b00cac03b4032b061f00cac1874032b061300cac1844032b0ae900cac268c032b061500cac08f4032b014300cac2cac032b0b0900cac2bd4032b0acd00cac2ae4032b08f100cac2a3c032b071100cac1c54032b0a9f00cac2644032b072900cac1c8c032b071b00cac2724032b010b00cac16d4032b033100cac2aa4032b02dd00cac1bf4032b038d00cac065403f306f300fcc066c03f301eb00fcc2c9c03f301cb00fcc11cc03f30aad00fcc0bf403f306ab00fcc16c403f300a900fcc087401750195811e80656127e0195830d8065601da0195830f806560c3a0195830980656071a01958595806560662019582da8065608fe09b68085c0a2c021702870085c2c2402170b290085c1c240217093f0085c186c021700ed0085c187c0217061d0085c18440217011f0085c268c021706150085c184c021701430085c2cac02170ad90085c172c02170ab90085c24ec021706490085c2b1c021700c50085c21040217003b0085c1794021701a30085c064c021706fd0085c1bdc02170ac904e5403be0b9e00ef849f803be0c3600ef8076803be0c3e00ef830e803be0c2600ef8308803be0daa00ef8574803be047a00ef84d1803be0c2a00ef8345803be11e600ef8525803be161200ef8594803be0e1200ef808f803be028600ef8595803be15b200ef82e5803be15ea00ef8576803be159a00ef855d803be0f4a00ef83d8803be0f7a00ef84ca803be0f9200ef83e9803be0fba00ef83f3803be157200ef8380803be141e00ef84e0803be105600ef84d9803be101600ef849b803be126a00ef82fe803be162a00ef8127803be0fe200ef83fb803be100a00ef83fe803be04e600ef8141803be051600ef8146803be028e00ef82e8803be075600ef82e1803be019600ef8062803be015200ef8563803be15fe00ef8355803be0c9200ef837b803be155e00ef8198803be15be00ef80cd828da01db023d0076c2c2401db0b290076c1c2401db0ad90076c2bd401db0acd0076c2aec01db07a50076c1ec401db07bd0076c265401db07c90076c1f4c01db07dd0076c1f9c01db07010076c283c01db09c10076c20ac01db09b30076c202c01db068b0076c24dc01db09350076c23cc01db060f0076c2cd401db02410076c0a0c01db02810076c17f401db00ed0077c03bc021706d50085c27dc021702730085c2c54021707fd0085c093c021708050085c1fdc0fe100ef8120803be047a00ef859a803be01da00ef8597803be165200ef8384803be159a00ef8584803be15b200ef857a803be050200ef8141803be157600ef83d2803be0f6200ef83de803be132a00ef83e4803be0fa600ef83ee803be0fce00ef8380803be141e00ef84e0803be105600ef84d9803be101600ef849b803be126a00ef84d6803be07c200ef8361803be0e0a00ef812b803be04da00ef83f8803be0ffa00ef840281fda01db00ed0077c2b3401df0af50077c2ca401df0b350077c1c2401df0b090077c2b6401df02410077c0a0c01df06010077c0a0401df060f0077c183401df01430077c2cac01df05bf0077c172c01df0aed0077c2ae401df08f10077c2a3c01df07110077c1c5401df0a9f0077c264401df07290077c1c8c01df08e70077c1b8c01df010b0077c26b401df0b170077c1b0c01df01410077c03bc032b014f00cac2b74032b00c500cac2c64032b085300cac16cc032b03cb00cac1c6c032b08c1051c4042e159a010b857a8042e1652010b859a8042e0e12010b85848042e15b2010b81208042e0506010b83008042e0c1a010b811e8042e127e010b849e8042e11e6010b84768042e0daa010b85688042e04de010b80858065607e2019583828065615c201958283815ca01db0acd0076c2bd401db0b290076c2cd401db07090076c2c2401db0ad90076c090401db02830076c180401db060d0076c08f401db093f0076c24f401db08f30076c23b401db024d0076c03b4032b06d500cac2b44032b026f00cac042c032b03f100cac1c14032b0ae100cac141c0ae5) (ReplayFast.packedGroup 3 0x103830e8040e0c26010380778040e07c2010383828040e07ba010383558040e0436010383088040e082e0103855c8040e02860103857a8040e1612010385948040e0e120103808f8040e03f2010381468040e028e0103814a8040e0526010381488040e15b20103850f8040e0fd6010383f08040e0faa010383e58040e132e010383e08040e0f6a010383d48040e11e2010385478040e0e220103838a8040e0e3a010383938040e131e010383458040e0d12010383ac8040e127a0103849d8040e11e6010384768040e11ce0103807f8040e0206021d83ca808760e5a021d83cf808760e66021d83c6808760efa021d83b7808760ec2021d83a7808760e82021d839b80876043a0241813b8090604ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef0081c268c020706150081c184c0207023d0081c2b640207068b0081c24ec020703dd0081c0f84020706ab0081c1c140207021b0081c040c043b0703010ec2c54043b0553010ec1504043b05f5010ec138c043b04e7010ec146c043b09fb010ec08fc043b06ed010ec065c15f50103849f8040e0c36010380768040e0c3e010384d18040e0c2a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x61f0081c1874020706110081c050c02070af50081c2c2402070b290081c1c240207011f0081c07e40207028d0081c051c020705d10081c0654020702930081c0a3c0207) (ReplayFast.packedGroup 0 0x2070ab90081c24fc0207061b0081c03b40207))))))
def a1 : List (Nat × Nat) := [(118,0x3660d5), (119,0x1aa0ba), (129,0x80035417a03c), (133,0xbf8354120007), (252,0x2fc0d5)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa250234409460d9e0251807581af2049b024d0128c066c04a3018f0378409360df2024d80c281bd203b705dd00edc27ec03b70af100edc10cc088101d580ed8075603aa09d48120c16b40483020d0120c082c0483020f0120c081c04830a910120c07f41145023d8076808f60cca023d83f2808f60ca2023d8327808f60eb2023d83a3808f60c5a023d8547808f60e22023d838a808f60e3a023d8393808f6131e023d8089808f60f4a023d83d8808f60f7a023d84ca808f60f92023d83e9808f60fba023d83f6808f60cd6023d8507808f61382023d8415808f61366023d8405808f60cc6023d80c9808f602ea023d80f0808f603ca09d48065c172c019700cb011ec031c047b0099011ec00841391014780768051e0f3a014783c88051e0f02014783b88051e0eca014783aa8051e0e7e014783988051e13760147839a8051e028e023d839d808f611ea023d83a8808f6138e023d83b0808f60f3e023d83b7808f60f1a077c810ec15e40cdd021b84088086e03f2021b84098086e0122021b84b28086e12ce021b840b8086e1042021b84138206a012305c90048c0d14012300910407407e6104a01f9840c807e6103e01f98413807e6102e01f984b48208203bf022300efc026c019501d3830c8074e0a6e061a80cfc03b4033f033900cfc0cdc11e901958076806560cca019583f2806560ca201958327806560eb2019583a3806560c5a01958547806560e220195838a806560e3a0195839380656131e01958089806560f4a019583d8806560f7a019584ca806560f92019583e9806560fba019583f6806560fea019583ff8065610120195833580656141e019584e0806561056019584128065604520195811580656045a0195830a80656134601958304806560c16019585588065606820195832a806560122019584078065610260195840c80656103e0195841380656102e019584b482082028f08e500a3c217c028f079d00a3c1e44028f078100a3c1dc4028f076500a3c1d54028f073100a3c29ac028f073b00a3c216c028f075100a3c1e54028f076100a3c1e7c028f076f00a3c1e340ef9014380d58050e02ae014381298050e04c2014381348080a023f01d9008fc074c13a9011383978044e0e72011383a68044e0ebe011383b58044e0ef2011383c48044e0f32011383cd8044e0f1a011383be8044e0ede011383b08044e0ea20113839d8044e0e7a011384ef8044e0e66011383ca8044e138e0113842d81cda021f00650087c0774021f01d70087c077c021f09d50087c1f64021f07ed03ef4042e057a010b821780ada020709b30081c26d40207082b0081c2594020709690081c2704020708210081c283c020709bf0081c22740207081d0081c2054101d010182e5804060d4e0101832a8040603be0a60807fc1bac01ff02d50351403be08fe00ef824181baa01db093f0076c186c01db0aed0076c2c2401db0b290076c1c2401db0b2b0076c08f401db00ed0077c187c01df061d0077c268c01df06110077c184c01df06150077c047c01df00ef007fc07e401ff028f007fc03fc020305d50080c0404020701030085c042c021f05b50087c0cc4021f038d0087c2c9c021f0b3302124042e0206010b80fc8042e0516010b81438042e1612010b85948042e0e12010b849f8042e0c36010b80768042e0c3e010b830e8042e0c22010b808f8042e0286010b856c8042e0b96010b855c8042e153e010b84c88042e0e52010b84788042e151e010b83888042e0c92010b80858043e158e010f84e48043e018e010f8427800f2020701010081c24fc0207061b0081c03b40207061f0081c268c020706150081c1874020706130081c08f402070b2b0081c24ec020705e50081c2c0c020709cb0081c1bf40207019f0081c068c0207019b0081c2c940c910101807f8040603f20101814880406127e0101830d8040601da0101830f8040613460101830a804060c3a01018309804060c220101811e8040602860101850f804060fd6010183f0804060faa010183e580406132e010183e0804060f6a010183d4804060d1601018344804060eb201018479804061592010182d2804060b3e0101837e804060e060101838280406021e01018089804060f2a01018355804060f3e010183c6804060efa010183b7804060ec2010183a78040615ee01018589804060346010185578192201ff01f9007fc0a4401ff028d007fc2c2401ff0b29007fc1c2401ff093f007fc186c01ff00ed007fc187c01ff061d007fc184401ff011f007fc268c01ff0615007fc184c01ff023d007fc050c01ff0af5007fc2ae401ff0a1f007fc1fac01ff07e1007fc1f5401ff07cb007fc265c01ff07c1007fc1ed401ff07a9007fc1a2c01ff0689007fc1d6401ff08f3007fc051c01ff0103007fc2b2401ff05a5007fc1bf401ff0703007fc03fc0203010100cac1e54032b069300cac1e7c032b078d00cac1df4032b076f00cac1d84032b074f00cac2bdc032b019f00cac068c032b0aa503244040e15720103849f8040e0c36010380768040e0c3e0103830e8040e0c22010380a18040e15ea010385848040e1652010383848040e023e010380fc8040e051a010380a38040e0ba2010381488040e13460103830a8040e0c260103811e8040e1656010385768040e143e010383f58040e0fc2010383ea8040e0f96010384cb8040e0f82010383da8040e0f52010383458040e0d12010383ac8040e11e60103808180656032a021b807f8086e0202021b83ca8086e0d26021b83cf8086e0712021b83c68086e084a021b83be8086e0662021b819a8086e0ede021b83248086e0dfa021b83b08086e0346021b83a782bda032b01f900cac0a1c032b093f00cac186c032b00ed00cac187c032b09a300cac1854032b061d00cac184c032b023d00cac050c032b0b2b00cac2c24032b0aed00cac2ae4032b093b00cac1c0c032b055300cac27c4032b052700cac139c032b069300cac1094032b06ed00cac0cc4032b064900cac2b1c032b01a100cac003c0075) (ReplayFast.packedGroup 4 0x3e601da00f984d2803e6134600f9830a803e60c1e00f9848f803e6123a00f98490803e60d9a00f9812f803e60c1a00f981cb803e60d7600f98369803e60fca00f9852c803e60f4a00f983cc803e60f1a00f98340803e60cfe00f983ac803e60c6e00f98547803e60e2200f9838a803e60e3a00f98393803e6131e00f984ef803e60e9600f983af803e60ed600f983bf803e60c2e00f98475803e611ca00f983be803e60ede00f983b0803e60e9e00f984eb803e6027e00f980a0803e601f200fd807d803f601fa011183b3804460e5a0111836c8044609d201118399804460e820111839b8044602220115808a809a60eea0269836d809a609fe026982cc809a60ae2026982bc809a613e2026982ac809a612aa026984a2827e204bf00ed012fc1b5c04bf0a0f012fc270404bf082b012fc26cc04bf06d3012fc1f9404bf07ad012fc1a0404bf067f012fc1d6404bf0637012fc2a3c04bf0711012fc1c5404bf071d012fc1c9c04bf098f012fc285404bf07a3012fc1ecc04bf07bd012fc265404bf07c9012fc1f4c04bf07dd012fc1fb404bf07f5012fc1ffc04bf080d012fc181c04bf02a1012fc0ac404bf02ad012fc0aa404bf06dd012fc201c04bf06d9012fc1b6c04bf025d012fc27e404bf048d012fc14f40aad025d8254809760abe0576812bc008c04af002904e4409560da20255807581afa04a700ed0129c178c04a7))
def a2 : List (Nat × Nat) := [(72,0x9901c80b4052828810802d), (101,0xaa852b09701b807c03701800bc054011), (118,0xd5), (119,0xf10688244098048), (124,0x1b30a003001740b501f00e8060020), (127,0x190091046813009002c), (128,0xaa852b097033815809e03701840a003e01800bc058020), (129,0xe0a06a), (133,0x67832414c096048823810e006), (135,0x3781a6c4aa11e06702780c203e010007c03400e), (137,0x31115f444621f), (143,0x6f036381840be04f), (161,0x7c039810007903701a00ce06102b813c070026), (163,0x6242bf888c43e084), (202,0x15209e037813c05e01e), (207,0xe105a0284122084), (233,0x7d41fa0f9), (234,0x6f036381fc0c205f), (237,0xf107503901a00c90620288110087), (239,0x12e05701c40ce03e01b80c005e02a), (252,0x3a11c640d4066), (269,0x74238182d014a0a204201a80cc02d), (270,0x8003e81e80ec05e02780f801e), (286,0x29c0ce04f01fc0e206e025007802200e), (288,0x7903901c40d40690110060012006), (294,0xe006703300e2051), (296,0x1980ba05b02cc098033), (297,0x1c20d0067832818c08e), (298,0x19c0ba05b02cc09c033), (299,0x554295813c02200f), (302,0x8003fc1fa0f4070836c17807c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19d0021c1794008706b90021c04740087002b0021c16fc008702650021c053c0087014d0021c0524008700e50021c16d4008707cb0021c265c008707c10021c1ed4008707ab0021c295c008709910021c1ca4008707210021c1c64008707fb0021c031c008700c50021c0284008707130021c05040087042f0021c213c008708550021c010c00a300690028c019400a305ad0028c16dc00a308630028c276400a3088b0028c1b2c00a307f10028c218400a3048b0028c0144014b01bf0052c1224014b01bd0052c10fc014b0a910052c17f4014b053d0052c17d4014b00a500ffc1b2403ff02ad01304028601da00a18360802860fca00a1836380286141e00a184e080286105600a184d980286101600a18401802860ff200a183f7802860f4200a1833e802860cf600a183ac802860c6a00a18547802860e2200a1838a802860e3a00a1839380286131e00a1850a802860f4e00a183d8802860f7a00a184ca802860f9200a183e9802860fc600a183ec80286144a00a183f0802860fae00a183e7802860b7e00a180a680286029200a182da802860faa00a183e580286132e00a183e0802860f6a00a183d58028614ae00a184c8802860e5200a18391802860fba00a183f6802860fea00a1840280286106e00a1842080286108e00a1838d80286008600a180318028600d200a18224802860b6200a184ec802860b7600a1844a802860d9600a183fe80286094e00a1822c80286094a00a1822e80286085200a182b380286157e00a184fd80286085a09e2804fc03b4013f067d004fc19ec013f0759004fc18d4013f0a8f004fc1c44013f0715004fc1c74013f0727004fc263c013f07a1004fc1b04013f07e5004fc1b1c013f0a0f004fc2704013f082b004fc26cc013f080b004fc200c013f07f9004fc1fbc013f07e1004fc1f54013f07cb004fc265c013f07c1004fc1ed4013f07ab004fc044c013f0747004fc1ae4013f002b004fc279c013f014f004fc0534013f0149004fc16d4013f05c1004fc2854013f07a7004fc1ec4013f07bd004fc2654013f07c9004fc1f4c013f07dd004fc1fb4013f07f5004fc1ffc013f0809004fc2044013f0a57004fc2644013f0729004fc1c8c013f0805004fc275c013f07e3004fc1f34013f003b004fc00f4013f05ad004fc0a04013f0229004fc088c013f0221004fc1f64013f046f004fc003c013f0837004fc0014013f0007004fc2104013f083f004fc1c6c013f0767004fc1f14013f00cd004fc018c013f0069004fc278c013f04eb004fc171c013f05bb004fc2254013f042d004fc1ff4013f0817004fc113c013f081b004fc209c013f0821004fc159c013f04a5004fc13bc013f04cb004fc129c013f0a47021e4003e01da000f83608003e0fca000f83638003e141e000f84e08003e1056000f84d98003e1016000f84018003e0ff2000f83f78003e0f42000f833e8003e0cf6000f83ac8003e0c6a000f85478003e0e22000f838a8003e0e3a000f83938003e131e000f850a8003e0f4e000f83d88003e0f7a000f84ca8003e0f92000f83e98003e0fc6000f83ec8003e0fc2000f83ea8003e0f96000f84cb8003e0f82000f83da8003e0f56000f80898003e0e8e000f835c8003e0056000f84f38003e029e000f80a68003e14ae000f84c88003e0e52000f83908003e0e32000f83ee8003e0fda000f83fd8003e0fae000f83e68003e0e26000f80a08003e109e000f800b8003e109a000f80668003e0f9e000f80348003e00ca000f82e18003e0b6e000f84318003e1116000f83f88003e10c2000f821a8003e0142000f80ff8003e01fa000f804f8003e1146000f82238003e001e0289845280a260f8a028984fd80a2615e2028982a28136a050300c70140c03140503084f0140c210402810277808e809de14c2027780f1809de03ce09d48139c03b404e706030139c181404e705850139c162c04e703c90139c14f404e7053b0139c27e404e704a90139c097404e705750139c14d404e704f104fd409c601da02718197809c6065a08f48074c1ed401d307a90074c183c01d3060d0074c1e6401d3079f0074c1e9401d307ab0074c1e5401d307b70074c284c01d300e90138c1eb404e309ad03d0400a601da002984cc800a614be0029812f800a60fca002983a7800a600520271847a809c60c5e0271831e809c60eb202718507809c60ec2027184e0809c60ede02718415809c60efa027184d9809c60f1a02718405809c61006027183fc809c60fde027183f0809c60faa027183e5809c6132e027183e0809c60f6a027183d4809c60f3a027183cf809c60f22027183ca809c60f0202718134809c60ee2027183b281d4a005300ed0014c297c005307e50014c26940053061d0014c18340053060f0014c2784005308710014c0e5c00530a5b0014c289c149d002383d48008e0f3a002383c88008e0f02002383b88008e0eca002383a98008e004600298014809c6005a02718197809c6065a0271819a809c60c26027180a0809c60e52027184c8809c614ae027183d5809c604be027183a7809c60ec2027183b7809c60efa027183c6809c60f3e02718134809c60f2a027184d2809c60c3a02718306809c60c1e027184f0809c6072e0271852d809c6144e07a08134c216404d3085b0134c1cb404d307370134c1d0c0e69025f83988097e0e7e025f83a08097e0e6a025f839b8097e10ae072c80a0c27240283071100a0c2a3c028308bd00a0c22fc0283071300a0c1c6c02830723038b400b6005a014183a3805060c5a0141854780506028e01418388805061322014183948095a022b0685008ac1a0c022b07cf008ac1d64022b07d7008ac295c022b07c9008ac1e94022b0995008ac1ef40f61011182f18044602e6011180ba8044602ca011180b6804460d0a01118341804460c72011183e7804460dd6011183ac80446151e011183eb8044602a601118388804460f92011184e480446132a01118394804460f7a011184c8804460f62011183d28295a01fb07d9007ec11bc08d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x43802180146044600518110801460466005180fc801460c2e0051840980146134600518304801460c16005184d28014604360051834e80146156200518553801460d22005180478203a008700ed0021c1b1c00870a0f0021c27040087082b0021c26cc008706c10021c1f94008707a10021c19f40087067b0021c1d64008706350021c2a3c008707110021c1c540087071d0021c1c9c0087098f0021c2854008707a70021c1ec4008707bd0021c2654008707c90021c1f4c008707dd0021c1fb4008707f50021c1ffc0087080d0021c068c008708070021c202c008708030021c1fe4008707ef0021c1f8c008701930021c1f6400870a250021c1f84008707d50021c1f34008701a10021c1f140087) (ReplayFast.packedGroup 2 0x10e01da0043835c8010e0d82004383f28010e0f420043833e8010e0cf6004383ac8010e0c6a004385478010e0e220043838a8010e0e3a004383938010e131e0043850a8010e0f4e004383d88010e0f7a004384ca8010e0f92004383e98010e0fba004383f68010e0fea004383ff8010e1012004383638010e141e004384e08010e1056))))
def a3 : List (Nat × Nat) := [(7,0x5041fe0f1077038416c0ae04f01a80cc04e01f00d80600200088034012006), (17,0x63812a888c1c20a1027808802200f), (20,0x2bf8700138098), (22,0xc4822304f013c02200f), (33,0x2820b605701c40a204101b008003e011), (79,0x5041fe0f1077038416c0ae05082780e205001f00d8060011), (116,0x64c30786cc1680a2), (126,0x12703c41dc0e106f032818c04e), (136,0xd3c14e06603200dc05e02d814009e00e), (138,0x34f15fc19804c), (160,0x1550014006), (303,0x2d415fc138098), (308,0x5aa2bf8270130035), (312,0xe105a028413e084), (313,0x8003fc1fa0fa07c83c41dc0e106f02ec1660a2), (315,0xde06c72aa14ac25c0ae037014009e04101800bc04001f), (320,0xaa812e05701b807c030017803801a009)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb983e2802e60d4e00b983a3802e6033200b9812b802e6045e00b9813b802e603020a968052c03b4014b06a90052c1f94014b06b10052c283c014b09c10052c20ac014b09b30052c202c014b08030052c1fe4014b07ef0052c1f84014b07750052c19cc014b06750052c1d64014b06330052c2a3c014b07110052c1c54014b071d0052c1c9c014b098f0052c1cbc014b07390052c1d24014b075d0052c1da4014b077b0052c1e24014b06150052c268c014b09a50052c2794014b07950052c1e6c014b07a50052c1ec4014b07bd0052c2654014b07c90052c1f5c014b07d50052c1f34014b05330052c14c4014b05e50052c11bc014b047b0052c1204014b04850052c1734014b037d0052c1a9c014b07cf0052c1f14014b06410052c1e14014b02570052c08bc014b01510052c0794014b001b0052c01ec014b01730052c05f4007900a382788028e0ace00a384ac8028e12a600a3850d8028e079205748050c03b4014305e90050c1814014304830050c0c04014305310050c0d8c0143056d0050c241c0143058b0050c25040941009f84d28027e0c16009f833a8027e0c66009f84b68027e09d203488034c042400d300b9034f401460b9e005182db80146009a005181d4801460a9207f08021c22a40087044d0021c15a409dd00258076800960b6a0025801e8009600760025833e800960cf6002583ac800960f4200258360800960fca0025836380096141e002584e0800961056002584d980096101600258401800960ff2002583f7800960fc2002583ea800960f96002584cb800960f82002583da800960f560025852b80096132200258394800960c6a00258547800960e220025838a800960e3a0025839380096131e002584eb800960e5e002584d28009613ca002583ca800960f36002583c4800960ef2002583b5800960ebe002583a5800960e760025839e800960e6600258015800960ece00258558800960d3a0025800a800960032002580a0800960e6e002580018009611c2072c800fc007c004b002500a0400ae0b6a002b801d800ae007a002b8002800ae0016002b80a0800ae0e5a002b8009800ae11c207368007c03b4001f09a50007c182c001f06090007c1b04001f07e50007c1e84001f067d0007c19ec001f07590007c18d4001f0a8f0007c1c44001f07150007c1c74001f07270007c263c001f0a150007c1e9c001f07b10007c1ef4001f09950007c1f24001f07d30007c1f74001f07ed0007c1fd4001f07ff0007c2024001f06c70007c283c001f09c10007c20ac001f01f90007c086c001f08130007c1a74001f0ab10007c0d0c001f06910007c023c101d000780768001e029e000780a48001e01ca000782da8001e0d82000783f28001e0f420007833e8001e0cf6000783ac8001e0c6a000785478001e0e220007838a8001e0e3a000783938001e131e0007850a8001e0f4e000783d88001e0f7a000784ca8001e0f92000783e98001e0fba000783f68001e0fea000783ff8001e1012000783638001e141e000784e08001e1056000784d98001e1016000784018001e0ff2000783f78001e0fc2000783ea8001e0f96000784cb8001e0f82000783da8001e0f560007852b8001e1322000783948001e13ae0007835c8001e00560007808e8001e00860007801d8001e007a000781408001e044e000781148001e0446000781108001e0d96000780288001e0ece000780038003e0c2e000f84d18003e0c16000f84d28003e1562000f810d81a72000f00ed0003c1ae4000f067d0003c19ec000f07590003c1e84000f06c10003c1f94000f06c70003c283c000f09c10003c20ac000f09b30003c202c000f08030003c1fe4000f07ef0003c1f84000f07d50003c1f2c000f09970003c1f04000f07b50003c1eac000f0a570003c2644000f07290003c053c000f002b0003c16d4000f01490003c00ec000f003d0003c0a04000f02270003c1b2c000f06350003c2a3c000f07110003c1c54000f071d0003c1c9c000f098f0003c2854000f07a70003c1ec4000f07bd0003c2654000f07c90003c1f4c000f07e30003c08a4000f07d90003c27ac000f02210003c088c000f05fb0003c16fc000f014d0003c1c8c000f07dd0003c1fb4000f07f50003c1ffc000f080d0003c2014000f07cd0003c003c000f08370003c001c00d3083f0034c1c6c00d307c50034c018c00d30069004fc11b4013f0895004fc278c013f07fd004fc2754013f042b004fc10b4013f01dd004fc201c013f009f0050c164c01430a550050c13440143058b0050c12541609000f80768003e0cfa000f833d8003e0eb2000f83d08003e0d82000f83f28003e0d8e000f85078003e1382000f84158003e1366000f84058003e1006000f83fc8003e0fde000f83f08003e0faa000f83e58003e132e000f83e08003e0f6a000f83d58003e14ae000f84c88003e0e52000f80a78003e0d72000f80158003e0502000f82fd8003e0b7e000f80a68003e0c6a000f85478003e0e22000f838a8003e0e3a000f83938003e131e000f850a8003e0f4e000f83d88003e0f7a000f84ca8003e0f92000f83e98003e0fba000f83f68003e0282000f800780286109a00a183628028600ca00a180eb8028603ba09d48028c03b400a3067d0028c19ec00a307590028c1e8400a306c10028c1f9400a306c70028c283c00a309c10028c20ac00a309b30028c202c00a308030028c1fe400a307ef0028c1f8400a307d50028c1f2c00a309970028c1f0400a307b50028c1eac00a30a570028c264400a307290028c053c00a306b90028c00ac00a302810028c17ec00a305bf0028c053400a306350028c2a3c00a307110028c1c5400a3071d0028c1c9c00a3098f0028c285400a307a70028c1ec400a307bd0028c265400a307c90028c1f4c00a307dd0028c1fb400a307f50028c1ffc00a3080d0028c001400a301410028c213c00a3084d0028c033400a300690028c019400a300a30028c222c00a306090028c275400a309a30028c075c00a306170028c003c100d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x82b0052c26cc014b080b0052c200c014b06a90052c1f94014b07750052c19cc014b06750052c1d64014b06330052c2a3c014b07110052c1c54014b071d0052c1c9c014b098f0052c1cbc014b07390052c1d24014b075d0052c1da4014b077b0052c1e24014b06150052c268c014b09a50052c2794014b07950052c1e6c014b07a50052c1ec4014b07bd0052c2654014b07c90052c1f4c014b07dd0052c1fb4014b07fb0052c1fc4014b060b0052c0d24014b05c50052c1fe4014b07ef0052c1f84014b07d50052c1f2c014b09970052c1f04014b06210052c1acc014b01d30052c2a6c014b00e90052c1e34014b077f0052c1dac014b075f0052c1d2c014b073b0052c1cc4014b09910052c1ca4014b07210052c1c64014b07d70052c1cf4014b07cd0052c1d34014b078f0052c027c014b08e10052c1264014b03c30052c1cdc014b05550052c2604014b09830052c0294017304fd005cc1f3c01730a47005cc02e4019b0aef0066c0d8c019b05e50066c11bc019b04810066c1214019b09010066c0afc019b06a70066c1f14019b06410066c1354019b07130066c095c019b01e50066c01ec019b001b0066c28a4019b0a9903a3402e601da00b98356802e60d6200b98507802e6138200b98415802e6136600b98405802e60c6600b98547802e60e2200b98354802e60ce600b982e6802e6071600b981be802e60a3a00b98320802e60f0a00b9826c802e6133e00b9803d802e60bde00b98512802e61452) (ReplayFast.packedGroup 0 0x52c03b4014b06ad0052c27e4014b04a90052c1ac4014b0a0f0052c2704014b))))
def a4 : List (Nat × Nat) := [(3,0x14105b02b80e204101b008003e011), (7,0x1a505b01a80cc036), (15,0x2aa007c02200f), (18,0x1a508802d80a0036018008002200e), (21,0xaa821c10c04400a0030014808002200e), (33,0x7f83b81d80eb06682ec15408b), (40,0x25607f82f81700b7053007c02e007), (52,0x1740ac01e80cc056025), (79,0x34a0f907883a415802c), (80,0x10007f83f41ec0f507883b81d00e006c83441700a905302440e0028), (81,0x2000ff07e83c41d60db06582ec16607c), (82,0x10007e83c41dc0e7072035815809903f81e00e006002080f806e02c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11d8307804760bca011d82e0804761206011d848080476065e011d819c804760ebe011d83d8804760caa011d8320804760e96011d83de804760e76011d84ca804760e62011d83e4804761322011d83e9804760e52011d83ee80476003e011d83f68047613aa011d80a6804760bf6011d80d2804760af6011d82ba804760a6a011d82ea80476157e011d85628047607e2011d8353804760d36011d84d68047603ce011d813b80476023a01a7834e8069e01a601a780278018a034b061700d2c268c034b060b00d2c19d4034b063300d2c25c4034b098700d2c2b14034b034900d2c27ec034b038f00d2c1714034b04e100d2c25fc06c5014d82af805360c06014d8441805360b16014d82c2805360a7e014d829d8053613ee014d81e480536079a014d82ba80536094a014d84b880536131609fa8052c12a4014b06030052c2394014b08e10052c17c4014b06070052c19d4014b00a500a6c0ab4029b02a100a6c1acc029b06b700a6c074c029b04c100a6c157c029b04d900a6c1354029b051700a6c147c029b033b00a6c15d4029b061300a6c1754029b0a9b00a6c0fc4029b027303074029601da00a58254802960c0600a58472802960be200a5830380296127200a58441802960d5200a583f2802960d6200a5850780296138200a5841580296136600a5840580296100600a583fc802960fde00a583f0802960faa00a583e580296132e00a583e0802960f6a00a583ba802960ce600a5833a802960eb200a5831980296151e00a58388802960e2a00a5838e802960e4e00a584c7802960e5e00a5839c802960e9200a583ae802960ed200a583bd802960f1200a5830a80296014a014d8310805361346014d814e80536029a01a583058069613ca01a5835b80696090201a5823780696090a01a583ca80696098201a582af806960d4601a58353806960c8201a583cd8069609aa01a5803d806960f4a01a5819780696004601a583d8806960caa01a583de80696132a01a583e4806960fa601a583ee806960fda01a584ea8069602a201a580d78069603ce01a580cc806960a2601a585558069612ea057a80ccc1954033306b700ccc162c0333058500ccc17f4033305d700ccc0ec40333069d00ccc013c0333006300ccc069c034900a5830a80296134600a58305802960c4200a582548029611ca00a582f8802960c0e00a5833a802960d6600a580e980296013e00a5854d802960c1e00a580cc802960aa600a582aa802960a6a00a58052806f6098201bd82af806f60a7e01bd8555806f604e609f68052c181c014b06150052c268c014b060b0052c1acc014b06210052c074c014b0a9b0052c183c014b01990052c1adc014b01310052406660c0601998472806660cea01998319806660786019981dd806660692019984fb8066612e2019984ba806660aca057a8052c1adc014b06150052c1884014b06b30052c074c014b0a9b0052c268c014b009f0052c2a14014b06030052c2394014b08e10052c24e4014b06750052c154c014b05550052c14d4014b05fd0052c0294033309fb00ccc281c0333056300ccc13c4033309ad00ccc15d4033305d501f84063601da018d8197806360caa018d819d806360c26018d848180636120a018d84728063611c2018d82f8806360c0e018d849c806360cea018d80a6806360d66018d80c68066609b2019984f38066612b60199835b806660542019980908066605320199830a806660d5e0199835a806661346019980e980666013e0199854d806660aa6019982aa806660a6a019982fe80666014a019984fd80666140e0199827880666135a019982ba806660baa03f08052c1abc014b097d00524063601da018d848280636029a018d835980636065e018d832a806360676018d84818063611ca018d8470806360c0e018d833a806360c66018d8264806360952018d84ab8063612aa018d835a806360532018d815480636022e018d835b806360c2a018d83578063607da018d84d1806360c12018d830580636013e018d82a9806360aaa018d84ba806360a7e018d829d806361556018d81a48063613fa018d834e8063613f6018d82c2806360a66018d82978063606fa018d808d80636131a018d8207806360ba6018d81ea806360c4609f480a6c17c4029b060700a6c0a74029b02a500a6c1adc029b06b500a6c1304029b04a9026c4042601da01098354804260fca0109835880426141e010984e0804261056010984d980426101601098401804260ff2010983f7804260fc2010983ea804260f96010984cb804260f82010983da804260cea010983cc804260f560109803f80426134a0109830e804260c1a010983078042613c2010981cb804260d3e0109851381e8200ff07b5003fc1ea400ff079f003fc03a400ff0795003fc27940c39007b83da801ee0f52007b83ce801ee0f22007b83c1801ee0ede007b83b0801ee0e9e007b8397801ee00fe007b803d80426019a01098396804260e660109839d804260e82010983a5804260e6e010983af8042611d6010983b5804260efe010983c6804260f3e01098074804260f2a010984f281872019b07b50066c1ea4019b08e10066c2394019b07370066c1cf4019b074b0066c1d7c019b076b0066c1dfc019b078d0066c1e7c019b00e90066c1e54019b09e5030e402e60b6a00b982f1802e604ae00b980c6802e6045e00b9801d802e602fa01728052c03b4014b06150052c268c014b060b0052c18cc014b09a50052c19d4014b03490052c1aa4014b07e50052c1ac4014b0a0f0052c2704014b082b0052c26cc014b080b0052c200c014b07f90052c1fbc014b07e10052c1f54014b07cb0052c265c014b07c10052c1ed4014b07750052c19cc014b07590052c2a3c014b07110052c1c54014b071d0052c1c9c014b098f0052c1cbc014b07390052c1d24014b075d0052c1da4014b077b0052c1e24014b09e50052c1e54014b079b0052c1eac014b06b30052c027c014b06ad0052c1264014b03c30052c029401730555005cc15040f41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa5833a802960eb200a583ba802960c0600a582548029601ce00a58052804760932011d848480476120a011d8483804760d66011d808280476053a011d8156804760d6e011d830a804760982011d82af804760c42011d84d18047609a6011d808480476019a011d830580476150a011d82f28047608de011d823d80476090a011d83c6804760d4e011d8352804760c82011d83bf804760036011d803d804760ed6011d83af804760e96011d839d804760e62011d84c8804760e52011d812b80476023a01a582c5806960b0a01a582eb80696076201a585828069612ca01a584c18069612f601a581a4806960b8a01a581b1806960b9a01a5828e80696007a01a582ba80696029201a582ea80512023b0603008ec144c023b0aab008ec25d40af500e780768039e095200e783018039e11ca00e784708039e0be200e783038039e110600e783ba8039e0ce600e7833a8039e0eb200e783198039e151e00e783888039e0e2a00e7838e8039e0e4e00e784c78039e0e5e00e7839c8039e0e9200e783ae8039e0ed200e783bd8039e0f1200e783588039e141e00e784e08039e105600e784d98039e101600e783548039e0fca00e7830b8039e0d5e00e783108039e134600e7807380476055a011d8150804760212011d83058047613ca011d8542804760d66011d835b804760f1a011d83ca804760932011d80e9804760982011d82af804760efe011d83cd804761536011d826c8047609aa011d83b5804760f4a) (ReplayFast.packedGroup 2 0xa580768029611ca00a582f8802960c0e00a5849c802960d5200a583f2802960d6200a5850780296138200a5841580296136600a5840580296100600a583fc802960fde00a583f0802960faa00a583e580296132e00a583e0802960c6600a58547802960e2200a5838a802960e3a00a5839380296131e00a58397802960ce6))))
def a5 : List (Nat × Nat) := [(61,0x64c2be88b44461c00510104042011), (63,0x64c30787001680a2), (82,0x7e83841b60ac04c820408202c), (92,0x2aa14ac0fe05e027812408c0300178080022008), (102,0x326164445a2230e0028813201c), (132,0x307870015802c), (166,0x10007f83f41f20ee06f03701b60b4059829414407e), (198,0xe106d83401580a104c820408202c), (204,0x4001f40ee06f035815809e03f01780b005702300b004000e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe785558039e13f600e783098039e0b1600e782a38039e153600e784fb8183a013700ed004dc026c01cf06b50073c181c01cf06750073c039c0203053d0080c14ec020309f90080c12b402030a1b0080c157c020309fb0080c13e40203053502bd4039e01da00e782ff8039e0c0a00e784758039e0c0e00e783ba8039e0ce600e7833a8039e0eb200e783198039e151e00e783888039e0e2a00e7838e8039e0e4e00e784c78039e0e5e00e7839c8039e0e9200e783ae8039e0ed200e783bd8039e0f1200e783588039e141e00e784e08039e105600e784d98039e101600e783548039e0fca00e782c38039e0b0600e782b08039e0abe00e782fd8039e0a1200e785558039e0a1600e7834f8039e13f200e783538039e09f200e782718039e0a6a00e7834d8039e023200e782ad8039e0ab200e782f48039e091a00e782488039e128e00e782e88039e0d5a00e783518039e056200e780448039e031200e7830a8039e0c4200e784d18039e021200e783048039e0c1600e784f28039e150a00e783c68039e068200e783ca8039e0efe00e783478039e0f3600e783b58039e01ae00e783d28039e0ebe00e783d88039e0e9600e783de8039e0e7600e784ca8039e0e6200e783e48039e132200e783e98039e0e5200e783ee8039e0fda00e7808f8039e01ce0101851f804060bda0101848a804061222010180f68040603ee0101853080406064e01008073c1a6c01cf06a70073c18cc01cf0a8f0073c1c4401cf05d50073c243c01cf09130073c051401cf014f0073c298401cf032700804026e01da009b83028026e0d6a009b83038026e0cea009b84f38026e0d5a009b81588026e055e009b830a8026e0d5e009b83598026e0c42009b84d18026e03a6009b804f8026e0c16009b854d8026e0c1e009b804d8039e014a00e782aa8039e0ab200e784a08039e0a6a00e784fc8039e155600e782af81622014b00ed0052c23ac014b053d0052c14fc014b053b0052c15f4014b09f90052c27dc014b04ad0052c0f94014b05770052c15d4014b05350052c13c413f5009b80768026e0d66009b84758026e0d6a009b833a8026e013600a5829e802960a7e00a582a6802960afa00a584fc8029613ee00a582568029607ca0576804dc1814013708eb004dc1ad401370675004dc026c014b05890052c2aac014b09710052c25d4014b057b0052c24640af1009b80768026e0d66009b833a8026e0c66009b84ad8026e0ac2009b84fc8026e13ee009b84a08026e0772009b82ad8026e0a6a03488027c03b4009f05f10027c181c009f08830027c1aa4009f07e50027c1ac4009f0a0f0027c2704009f082b0027c26cc009f080b0027c200c009f07f90027c1fbc009f07e10027c1f54009f07cb0027c265c009f07c10027c1dd4009f06730027c19d4009f07590027c18cc009f0a8f0027c1c44009f07150027c1c74009f07270027c263c009f072f0027c1ce4009f07490027c1d74009f07690027c1dec009f07890027c2384009f08e50027c0294009f06b50027c0a64009f02a90027c0a94009f01170027c1adc009f06150027c1abc009f06b30027c1304009f06210027c268c009f04990027c027c009f01090027c0334009f06090027c182c009f09e50027c2a14009f078d0027c1e54009f077f0027c1e6c009f076b0027c1e94009f075f0027c1ec4009f074b0027c1ef4009f073b0027c1cf4009f09950027c1cc4009f07330027c1f24009f09910027c1f4c009f07290027c1f74009f07ed0027c2754009f00e70027c17b4009f04a70027c255c009f09550027c1a94009f011d0027c1344009f05e50027c1204009f046f0027c1214009f06a30027c1a9c009f06410027c095c009f007b0027c006c009f004f004dc1744013703c3004dc0eec013708fd004dc1a3c0137069d004dc03840137002b004dc052401370145004dc175c0137011b004dc0c9c0ca9004f80768013e0c66004f85478013e0e22004f83208013e04ae004f83598013e0d6e004f83588013e0cea004f83398013e0aa6004f82aa8013e12ea004f829f8013e0a76004f84fe8013e1556004f81a48013e13f6004f834e8013e115e004f82c28013e0b8a004f84548013e1526004f82eb8013e0402004f84518013e009e009b832a8026e0816009b834d8026e01ba009b804d80636045a018d801e8063601a200c48027c16fc009f01e70027c013c031b0a9900c6c018c031b014100c6c01bc031b0057002f4047601da011d830380476014a011d835a80476054a011d808b804760532011d835b804760552011d8357804760982011d830a804761346011d835980476013e011d83ba804760cea011d8339804760eb2011d831980476151e011d8388804760e2a011d838e804760e4e011d84c7804760e5e011d8354804760fca011d835880476141e011d84e0804761056011d84d9804761016011d8401804760ff2011d83f7804760fc2011d83ea804760f96011d84cb804760f82011d831080476019a011d8084804760f1a011d83bf804760ed6011d83af804760e96011d839d804760e62011d84c8804760e52011d8441804760e72011d83a4804760eba011d83b4804760ef6011d83c48047611ca011d84f2804760f2a011d83cd804760f4a011d83d8804760f7a011d84ca804760f92011d83e9804760fba011d83f68047613aa011d807380476099a018c8073c03b401cf06b30073c126401cf08e10073c17c401cf06a90073c1f9401cf06b10073c283c01cf09c10073c20ac01cf09b30073c202c01cf08030073c1fe401cf07ef0073c1f8401cf07d50073c1f2c01cf09970073c1f0401cf07b50073c1ea401cf06730073c19d401cf07590073c136401cf04d50073c179401cf04810073c11bc01cf047b0073c121401cf05c10073c240c01cf032f0073c1a8c01cf06a70073c1a9401cf06410073c155401cf06550073c00b401cf01d10073c006c01cf053f0073c079c01cf069d0073c046c01cf004f0073c2a6401cf00630073c050401cf006f0073c015c00bd) (ReplayFast.packedGroup 3 0x10183ac804060eea01018309804060d4201018084804061536010183c6804060c1e010183bf8040613ee010183b5804060732010181ce804060ebe010183a5804060e7601018398804060e66010184c8804060e5a01018394804060e420101838c804060202011783598045e09ba05588080c229c020308eb0080c2384020306070080c19d4020306330080c0abc020302ad0080c1ab4020306150080c268c0203060b0080c0d24020305c50080c137c020304db0080c250c020304390080c10c4020304d90080c1c4c020306a30080c1474020304850080c0024020302c701b14039e0c3600e783028039e11d600e782568039e0abe00e782bd8039e0aee00e782788039e09f200e781f58039e07ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaab0080c27ec020305450080c160c0203058b0080c15840203069f0080c0404022f03fd008bc1a74022f0a27008bc2a6c022f0611008bc1884022f0411008bc1854022f02b1008bc147c022f04d30356404060c36010184758040611c201018303804060c6601018547804060e220101838a804060e3a0101839380406131e01018339804060cea) (ReplayFast.packedGroup 0 0x203061b0080c1814020306070080c19d4020304f10080c13e40203))))
def a6 : List (Nat × Nat) := [(39,0x3841b60ac04c820408202c), (77,0x1fe0f907882f815809d04081f008202c), (82,0x4001fe0fd07c83dc1e20df059828813a07c), (115,0x2000ff07e83d01e20de06d828813a07c), (128,0x7f83f41e80f107683781b80d7056027410202c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52d0011c067c004705fb0011c13f4004706410011c1a9400470023007bc061c01ef0165007bc018c01ef017f00ba4005e0caa001783538005e0c66001785478005e0e22001782f28005e08f6001782408005e090a001783528005e0d46001783208005e02ca001780068005e04ae001780318005e00d6001780bf8005e0082001780bc8005e002e00f780a98050201e700ed0079c1ab401e706a90079c1f9401e706b10079c283c01e709c10079c20ac01e709b30079c202c01e708030079c1fe401e707ef0079c1f8401e707d50079c1f2c01e709970079c1f0401e707b50079c1ea401e706730079c19d401e707590079c18cc01e704d90079c135401e705e50079c11ec01e704810079c11bc01e704850079c170401e702710079c1a9401e706a30079c1a9c01e706410079c195401e7002d0079c059401e7000d0079c078401e700470079c018c01e7006b0079c05fc01e700410079c05e401e700170079c054c0281007b8076801ee0d5a007b8246801ee0d52007b83f2801ee0d62007b8507801ee1382007b8415801ee1366007b8405801ee1006007b83fc801ee0fde007b83f0801ee0faa007b83e5801ee132e007b83e0801ee0f6a007b83d4801ee0ce6007b833a801ee0eb2007b8319801ee0bfa007b82a1801ee1292007b834e801ee09b2007b826a801ee01f6007b82f2801ee08f6007b8240801ee08de007b8242801ee0b82007b8138801ee0d4a007b8351801ee0d4e007b8320801ee0caa007b8016801ee02ca007b8006801ee03c2007b8023801ee00c6007b8035801ee01ee007b80bf801ee0082007b8079801ee02f2007b800b801ee109601408036c03b400db06ad0036c1ac400db0a0f0036c270400db082b0036c26cc00db080b0036c220400db06a90036c1f9400db07750036c19cc00db06750036c1d6400db06330036c2a3c00db07110036c1c5400db071d0036c1c9c00db098f0036c1cbc00db07390036c1d2400db075d0036c1da400db077b0036c1e2400db06130036c042400db078d0036c1dfc00db076b0036c1d7c00db074b0036c1cec00db07330036c271c00db079b0036c1e9400db07b10036c1ef400db09950036c1f2400db07d30036c1f7400db07ed0036c275400db08e10036c1cb400db06a10036c23ac00db06070036c200c00db07f90036c1fbc00db07e10036c1f5400db07cb0036c265c00db07c10036c1ed400db07a90036c279c00db007b0036c14f400db05490036c251400db06b30036c1a7400db01050036c0a9400db06b50036c12cc00db04d90036c135400db04810036c11bc00db04850036c170400db02710036c1a8c00db06a70036c190400db06550036c00b400db01bb0036c003400db011b0036c011c00db01e30036c014c00db006d0031401ee01da007b8356801ee13ce007b8302801ee1272007b8303801ee0cea007b803d8040615560101808b804060b06010182c5804061312010181ed804060c0201018506804060966010182b68040200f706a1003dc23ac00f70607003dc047400f70509003dc142c00f706a7003dc1a6c00f7007b00a2c1acc028b048d00a2c138c028b055b00a2c14d4028b097500a2c1ad4028b060b00a2c0aa4028b061504d1401ee01da007b8339801ee0cea007b83ac801ee0eea007b8309801ee0212007b83c6801ee0efe007b83b5801ee0ebe007b83a5801ee0e76007b8398801ee1322007b8394801ee0c66007b8547801ee0e22007b838a801ee0e3a007b8393801ee131e007b8399801ee0e5e007b839e801ee0d42007b8303801ee0d52007b83f2801ee0d62007b8507801ee1382007b8415801ee1366007b8405801ee1006007b83fc801ee0fde007b83f0801ee0faa007b83e5801ee132e007b83e0801ee020a007b8156801ee054a007b830a801ee0d6a007b84d1801ee0966007b827c801ee0c12007b8305801ee0682007b84ba801ee0d1e007b82bd801ee0ae2007b806b801ee0ac2007b82ea801ee1226007b834f801ee14ea007b808c801ee0bca007b8242801ee0c82007b803d80516005e014580158051602920144808ec03b4023b0613008ec266c023b060f008ec259c023b09e7008ec1814023b06a1008ec24e4023b0607008ec19d4023b0583008ec162c023b0601008ec0f6c023b0a0d008ec27dc023b04f9008ec1024023b0399008ec1a6c023b011d00a7c1acc029f02ad00a7c1854029f09a300a7c1824029f060b00a7c0d04029f096d00a7c1a3c029f053300a7c14c4029f00d700a7c12140721011d82ff80476091a011d827181552022f00ed008bc1ab4022f09e7008bc1814022f06a1008bc23ac022f0607008bc19d4022f0633008bc2aac022f0583008bc162c022f03db008bc045c023b055d008ec1ad4023b02a9008ec0a94023b0615008ec1acc023b09a3008ec1234023b060b008ec027c023b0555008ec0d24023b035902984045e01da011783008045e0d5a011783198045e151e011783888045e0ce60117833a8045e0eb2011783ba8045e0c26011780848045e0f1a011783bf8045e0ed6011783af8045e0e960117839d8045e0e62011784c88045e0e52011783908045e0e32011784708045e0e2a0117838e8045e0e4e011784c78045e0e66011783968045e0d420117849c8045e11d6011783038045e0d52011783f28045e0d62011785078045e1382011784158045e1366011784058045e1006011783fc8045e0fde011783f08045e0faa011783e58045e132e011783e08045e141a011784fd8045e0966011784538045e022e011d835980476020a011d8156804760c2a011d84d1804760c16011d81a48047609be011d8299804760a62011d82f2804760902011d823780476090a011d82e68047606a6011d8351804760d4e011d83208047609b6011d80dd80476001a011d812b8047600f6011d84a1804760872011d801d8047609aa011d83898047600aa011d81388047600a6011d802281952022f05ff008bc074c022f04dd008bc1234022f0a9b008bc1554022f060f008bc0e6413ed) (ReplayFast.packedGroup 3 0x73b000bc1ccc002f09c7000bc1e6c002f07a5000bc1ec4002f07bd000bc2654002f07c9000bc1f4c002f07dd000bc1fb4002f09d5000bc1cc4002f0991000bc1ca4002f08e1000bc1cb4002f06a1000bc23ac002f0607000bc200c002f07f9000bc1fbc002f07e1000bc1f54002f07cb000bc265c002f07c1000bc1ed4002f06ad000bc01b4002f06b7000bc0a84002f029d000bc0a64002f0131000bc1854002f06b3000bc1ad4002f09a3000bc1234002f04b3000bc182c002f009f000bc01ec002f0555000bc156c002f0535000bc0d24002f0359000bc0ee4002f069d000bc03cc002f05ef000bc130c002f0a29000bc1a9c002f0655000bc01d4002f0047000bc005c004704cf0011c14bc0047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9c1000bc20ac002f09b3000bc202c002f0881000bc1aa4002f07e5000bc1dd4002f0673000bc19d4002f0759000bc18cc002f0a8f000bc1c44002f0715000bc1c74002f0727000bc263c002f072f000bc1ce4002f0749000bc1d74002f0769000bc1dec002f0789000bc184c002f0109000bc1e34002f077f000bc1dac002f075f000bc1d2c002f) (ReplayFast.packedGroup 0 0xbc03b4002f06b1000bc283c002f))))
def a7 : List (Nat × Nat) := [(11,0x78835c1800ac04e82040c002c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed000bc1a84002f0139000bc04dc002f05d7000bc279c002f05f1000bc1aa4002f07e5000bc1dd4002f0673000bc19d4002f0759000bc18cc002f0a8f000bc1c44002f0715000bc1c74002f0727000bc263c002f072f000bc1ce4002f0749000bc1d74002f0769000bc1dec002f0789000bc1854002f09a3000bc2694002f09e5000bc1e54002f079b000bc1e94002f07b1000bc1ef4002f0995000bc1f24002f07d3000bc1f74002f07ed000bc1884002f0109000bc1e34002f077f000bc1dac002f075f000bc1d2c002f073b000bc1cc4002f0991000bc1ca4002f073d000bc1e3c002f06af000bc181c002f06b1000bc283c002f09c1000bc20ac002f09b3000bc202c002f0881000bc005c00b309d5002cc23d400b30737002cc123c00b30059002dc135400b704d1002dc17b400b704af002dc121400b7046f002dc1a9400b70641002dc1a9c00b7001b002dc095c00b700dd002dc1e1400b70403002dc102c00b7069f002dc195400b7005b0037c078c00df005f0037c01bc00c90059831980166151e00598388801660e2a0059838e801660e4e005984c7801660e5e00598339801660cea005983ac801660eea0059830a801660c4200598084801660f1a005983bf801660ed6005983af801660e960059839e801660e6e0059839d801660e62005984c8801660e520059839c801660e92005983ae801660ed2005983bd801660f1e005984d180166134a00598305801660c1200598357801660b9a0059813880166033e0059832a801660c820059800f8016600b20105806e8041601c2010583c2804160d1e01058285804160682010585778041608f601058237804160d4a01058353804160036010580e48041603c60105802f8041600de0064803dc03b400f70607003dc1ad400f70101003dc03ec00f706a1003dc1adc00f709e7003dc1dd400f70673003dc19d400f70759003dc18cc00f70a8f003dc1c4400f70715003dc1c7400f70727003dc263c00f7072f003dc1ce400f70749003dc1d7400f70769003dc1dec00f70615003dc188400f70109003dc1e3c00f709a3003dc182c00f70609003dc1abc00f70105003dc01ec022f019f008bc1904022f00dd008bc0384022f0785008bc1a3c022f050b008bc0d04022f0583008bc1614022f055f008bc1574022f09f9008bc151413f5007b8076801ee0d66007b835b801ee13ce007b82f8801ee0d62007b8507801ee1382007b8415801ee1366007b8405801ee1006007b8354801ee0fca007b83ba801ee0ce6007b833a801ee0eb2007b8319801ee151e007b8388801ee0e2a007b838e801ee0e4e007b84c7801ee0e5e007b839c801ee0e92007b83ae801ee0ed2007b83bd801ee0f12007b830a801ee1346007b84f2801ee0f2a007b83cd801ee0f4a007b83d8801ee0f7a007b84ca801ee0f92007b83e9801ee0fba007b83f6801ee0ff6007b8310801ee0212007b83c6801ee0efe007b83b5801ee0ebe007b83a5801ee0e76007b8399801ee0d5e007b8303801ee022e007b847a801ee0e5a007b803d8046e0966011b83f88046e09aa011b82698046e0366011b824081272022f00ed008bc1adc022f09e7008bc17c4022f0775008bc19cc022f0675008bc1d64022f0633008bc2a3c022f0711008bc1c54022f071d008bc1c9c022f098f008bc1cbc022f0739008bc1d24022f075d008bc1da4022f077b008bc1854022f0621008bc0424022f078f008bc268c022f060b008bc1824022f06af008bc181c022f004f008bc27e4022f048f008bc1344022f0485008bc1904022f00dd008bc0384022f0785008bc1a3c022f050b008bc0d04022f0583008bc1614022f0545008bc157413f501058076804160d6e010584f3804160d6a0105830a804160c4201058357804160c0e0105833a804160c66010580e98041601360105854d8041611ea0105830780416009e010584fb8041613f2010582b0804160a7a05868080c03b4020306b70080c1734020306330080c0404020b06a10082c26a4020b03fd0082c2904020b041d0082c0fac020b03b5047a404060d6e010183ba804060ce60101833a804060eb20101831980406151e01018388804060e2a0101838e804060e4e010184c7804060e5e0101839c804060e92010183ae804060ed2010183bd804060c2a01018310804060212010183c780406134601018305804060d5e010182e6804060202010583478041606920105806b8041612e2010584b6804160f0a01058285814c2020300ed0080c1adc020309e70080c1dd4020306730080c19d4020307590080c18cc02030a8f0080c1c44020307150080c1c74020307270080c263c0203072f0080c1ce4020307490080c1d74020307690080c1dec020306150080c1884020301090080c1e3c020309a30080c182c020306090080c1abc020305cd0080c0d0402030aab0080c2bbc020304850080c1904020300dd0080c1e14020304090080c0d2c020305850080c27740203037b0080c1574020305610080c2304020305c701b6403ee01da00fb82f8803ee0c2a00fb835a803ee0d6e00fb8303803ee0b9a00fb833a803ee0c6600fb809d803ee135200fb8159803ee056a00fb807b803ee0c1e00fb8011803ee13ee00fb81f08107a01ef09a3007bc279401ef060b007bc182401ef0621007bc19d401ef0633007bc19cc01ef099b007bc269c01ef0349007bc1714152500f38076803ce13de00f3820e803ce120a08f48013c03b4004f08f50013c0f04004f09050013c106c004f041d0013c1754004f03f701f7400860042002780138050200f700ed003dc18cc00f702ad003dc185400f706af003dc268c00f709a5003dc2a1400f70017047a401d60be20075832a801d6007200758095801d600ee00758023801d603da007580fa8018a00db05ff0036c074c00db0a9b0036c183c00db006d003ac138c00eb053502ad401b60046006d82ff801b61556006d82c4801b60ac2006d82ae801b613ee006d84fd801b6076e006d826e81552004703f70011c0ff413ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1784d18005e134a001784f28005e0f2a001783cd8005e0f4a001783d88005e0f7a001784ca8005e0f92001783e98005e0fba001783f68005e0ff6001783108005e0212001783c68005e0efe001783b58005e0ebe001783a58005e0e76001783988005e1322001783948005e0e66001783c78005e0c16001783578005e0c0e001782e68005e13ce001780808005e00f60017807d8005e0d420017809c8005e002e005984fc801660fe2005982af80166009e0059847a801660e5a005980738016612ea005981a48016615560059857780166090a0059823780166090200598320801660d4e005983518016604ae0059806e8016602a2005980d8801660f0a00598205801660caa005980f380662002f) (ReplayFast.packedGroup 2 0x5e01da0017835a8005e0d6e001783588005e141e001784e08005e1056001784d98005e1016001784018005e0d52001783f28005e0eea001783398005e0cea001783ac8005e0c66001785478005e0e220017838a8005e0e3a001783938005e131e001783978005e0e72001783a48005e0eba001783b48005e0ef6001783c48005e0c2a))))
def a8 : List (Nat × Nat) := [(11,0x7082b010207e03e01c006202c), (16,0x2aa00bc02200f), (17,0x1fe0c105f82d01660a2), (19,0x8003fc1f80f906c83041680b00560270108040), (54,0xe004001fe0fd07c83d81e20d806082d014407e), (58,0x5602780c205e02e01600a004f01b80bc058019), (121,0x10006c830417c0b805a02c0108040), (123,0x3e01b209202d015802c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e480bcc1a3402f308a103ac405c60f0e00d783bb801d60ed2001780b88005e002e00758461801d600ea00d7841b81c4a00eb0075006bc005c01af08c5038d4005e01ae001783ae8005e0eb6001783a58005e0e76001783988005e1322001783948005e002e075880b8c1d6c02e3074b00b8c1cec02e3073100b8c264402e3072900b8c1c8402e300d700b8c1d7402e3016100b8c2a3c02e307190388401d60eb6007583a5801d60e7600758398801d6132200758394801d601ae007583ae801d60e46007480b1c21f402c7087f00b1c03ec13a901618317805860c620758803ac01d402c3083900b0c1c5402c3071100b0c2a3c02c3063103ac4053e0c42014f80a28053e0276014f83c68053e0efa014f83b781d82029309e500a4c26940f29014584cc8051600920758809dc1884027709a3009dc269402770117009dc266400fd013983ab804e60ec6013783b8804d60f02013183c8804ae0f3a011d83d48046e0f6a011783e080416132e010583e58040e0faa005b83f08015e00b6005783f58015e00ae0103807d8040e136207f48080c200c01f7080b006ec040c01bb089f006ec26cc01bb082b006ec2704141d00d783a4802860e72009b839780226131e00898393801ee0e3a007b838a801ee0e22007b8547801ee117e007b803a801ee106e007b838f81c6a00eb0715003ac1c4400eb0a8f003ac22f400eb07170389401be0c1e006f848d801be0c1a006f843881d6200b70875002dc03b400b707e5002dc21f400b70a0f002dc270400b7082b002dc26cc00b7080b002dc200c00b707f903f74015e10ee005780768015e0fca0057843f8015e141e005784e08015e1056005784d98015e1016005784018015e0ff207ee8026c23bc009b0a8f0026c1c44009b07150026c1c74009b07270026c277c131d00498437801260c1200498438801260c1a061c800bc20e4002f083b00a04002601da0009800b800260d5a0009835a800260d6e000983ba800260ce60009833a800260eb20009831980026151e00098388800260e2a0009838e800260e4e000984c7800260e5e0009839c800260e92000983ae800260ed2000983bd800260c2a00098310800260212000983c7800261346000984d2800260c1600098357800260c0e000982e680026055e0009835980026013e000980e980026153600098307800260012004983c2801260a160049802c801260a620049804d8012609f2004982788012611ea004981a48012613f6004981e1801260a76004982ac801260ada05888004c03b4001306150004c268c001306af0004c005c001306ad0004c0abc001306b30004c027c001301350004c0224001306b50004c1adc001306b10004c283c001309c10004c20ac001309b30004c202c001306a90004c1f94001307750004c19cc001306750004c1d64001306330004c2a3c001307110004c1c540013071d0004c1c9c0013098f0004c1cbc001307390004c1d240013075d0004c1da40013077b0004c1e24001309a50004c2794001307950004c1e6c001307a50004c1ec4001307bd0004c2654001307c90004c1f4c001307dd0004c1fb4001307f50004c2014001306210004c04240013078d0004c1dfc0013076b0004c1d7c0013074b0004c1cec001307310004c26440013072b0004c182c001306090004c181c001305cd0004c0374001300d70004c1c940013068f0004c0d0400130aab0004c2bbc001305310004c1794001304830004c11cc0013047f0004c13c4001306a50004c27ec0013053b0004c01240013087b0004c2204001307fd0004c0024009b055f02c44012601da00498356801260d52004983f2801260eea00498339801260cea004983ac801260c6600498547801260e220049838a801260e3a0049839380126131e00498397801260e72004983a4801260eba004983b4801260ef6004983c4801260c2a004984d180126134a004984f2801260f2a004983cd801260f4a004983d8801260f7a004984ca801260f92004983e9801260fba004983f6801260d62004985078012613820049841580126136600498405801260d5e00498239801260d4e0049808f8012608fe0049835280126090600498351801260bca00498305801260c120049834780126068200498555801260c420049835a80126055e004983598012603a60049854d801260c1e0049804f801261006004983fd801260212004983c6801260efe004983b5801260ebe004983a5801260e7600498399801260c0e004984ea801260fe2004980e08012600720049847a801260e5a0049804d80126036e00498024801360d3a004d84fb80136080a00748024c1854009306210024c074c00930a9b0024c183c009303b90024c0e74009305590024c02840aa9003981e1800e6092605548004c03b4001306ad0004c1aa4001307e50004c1dd4001306730004c19d4001307590004c18cc00130a8f0004c1c44001307150004c1c74001307270004c263c0013072f0004c1ce4001307490004c1d74001307690004c1dec001307890004c268c001309a50004c2794001307950004c1e6c001307a50004c1ec4001307bd0004c2654001307c90004c1f4c001307dd0004c1fb4001306b10004c283c001309c10004c20ac001309b30004c202c001306a70004c047c001306a30004c1adc001308030004c1fec001306210004c04240013078d0004c1dfc0013076b0004c1d7c0013074b0004c1cec001307310004c2644001307290004c1ccc001307f90004c1fbc001307e10004c1f54001307cb0004c265c001307c10004c2854001307a30004c1ebc001307bb0004c264c001307c70004c1f44001309f90004c1fc40013055f0004c06a4001301510004c162c0013032b0004c1954001300390004c0024009300630024c043c0093004d0024c012400af0141002bc1cb400af005700664002602c6000980bf8002603ea000980bc8002603da000980b480026039a000980b8800260282000980668002602c20009800481cb200b30409002cc100c13ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfb04ea40a2601f608048132c03b40fc90233808e81e7a02e3079700b8408b601da04a280ffc03b4093901f580768127a03db00ed02504079e01da04ba80f1c03b4097d01dd8076827e203af07330044401ee0e56007a80e8c03b413d501cd80768126a039300ed04964070601da092a80dfc03ec13b101bd8076812f2037700ed025b406de01da04b880d8c03b4125101af80768279a035300ed047a4069e01da09aa80d2c03b413510199807682672031b00ed05004062601da0a0480bcc03b413fd016380b1805e60fba017983e9805e60f92017984ca805e60f7a017983d8805e60f4a0179852b805e2030f08b700c3c1864030f08bb00c3c18341535016380b18061e10f2018780768061e0fda) (ReplayFast.packedGroup 2 0x58f011d04e7404e602720744815bc1cf4013502b5807682682056700ed04f440abe01da0a028152c03b413f9029d84ed80222026f013703b240416020a07c2802bc015c0fc50299802d81f5a0207010303e640a36022e07b6808dc046c0f550101808081fea0517))))
def a9 : List (Nat × Nat) := [(4,0x5602040fc07c038010406202c), (11,0x5ce), (28,0x8003e41ec0e806b82a4132078), (36,0x380023), (38,0xb4c0b5), (43,0xd3a24f), (44,0x1fe0bf05a02cc15e0a2), (45,0x69f), (55,0x4441b3), (58,0x5e2), (61,0xad0211), (68,0x57c), (77,0x590), (80,0x5a4), (107,0x5f6), (110,0x705), (125,0x6f1), (128,0xd8e257), (129,0xcea249), (130,0xc96241), (139,0x64d), (141,0xc46237), (142,0x625), (149,0x611), (152,0x5fd), (154,0x5e9), (155,0xb7e223), (156,0xb2e21d), (157,0xc1e1f0), (162,0x4441c0), (164,0x4681a5), (167,0xb7a1f0), (176,0x444085), (177,0xafe073), (184,0xc40235), (188,0xf807a8390168074), (195,0x380073), (196,0xfc07c03d41c80b4), (198,0xfc07c03d4168074), (204,0xc105a0284122084), (210,0xe106082d0142084), (211,0xc105a028413e084), (212,0x5a0270130084), (215,0x3fc1c20df), (216,0xe40660314108044), (219,0x1f80dd06d033013805c), (221,0x1f80e006e833013805c), (222,0x1c00dd06d033013805c), (223,0x36381fc0be01f), (224,0xe40640314108044), (228,0xcc0640314108044), (230,0x1f00e006c8320130058), (232,0x3fc1be0cf), (235,0xb24219), (238,0x1b40d6), (241,0x1f80e006e836819805c), (243,0x1f80e006e836813805c), (246,0x1c00d906b0320130058), (250,0x1f00e006c8358130058), (255,0x1f00d906b0320130058), (278,0x1f00e006c8358190058), (281,0xc1e235), (306,0x4a8054), (324,0xdb625b), (325,0x1b1c0b4056), (326,0xc6e23b), (332,0xd1224d), (334,0xb5009c04c010404201f), (338,0xfc07a8390168074), (343,0xfc07c03d41c8074), (345,0x2000e106f03341920a0), (346,0x10007083781b60d006482d0140084), (347,0xb4c21d), (355,0x2bf88a4446034)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3430032c09c400cb04070032c0c3400cb024701914018e134a006383058018e09ca0063827580d2200bb060b002ec182400bb09d3002ec186c00bb0627030c4011e0b6a0047801d8011e10ce013e8022c018c008b00650022c0114008f005d00a04000e06860003832a8000e00e6000382dc8000e0d52000381328000e0eea000383398000e0cea000383ac8000e074e000383d28000e0f62000383de8000e132a000383e48000e0fa6000383ee8000e0fda000383fa8000e05120003849c8000e0ffa000384a58000e1292000384a08000e0bce000381a28000e0d4e000380168000e035e0003835b8000e0bde000382da8000e0c66000380c98000e044a000380698000e0d36000380238000e00060067801d8019e01c6006780728019e0d1e006783088019e0d42006780338024e0212009385298024e0f1a009383bf8024e0ed6009383af8024e0e960093839d8024e009a009383988024e034a009380d48024e1322009383948024e012600f780bf803de00c600f78032803de008a00f7802e80502012706b70049c1a9c012705f10049c05d40127016d0049c0594012708970049c0504012706a50049c0a0c01270a7b0049c12c4012706070049c1a8c0127047502674000e0ce6000383538000e0d6e0003832a8000e0cea000383ac8000e005a000380698000e0d36000381128000e0326000380398000e0016000384318000e0006009380068024e0d1e009380338024e14a6009380318024e02fe009380ba8024e02e6009380b68024e112e009385388024e1162027e8033c175c00cf01210033c04b400cf06a10033c1a7400cf03b30033c0d2c0751004783538011e044a0047832a8011e0ce60047833a8011e0eb2004783ba8011e0262004783b78011e0ec2004783a78011e00d6004780be8011e02ea004780b98011e02da0047844c8011e00ce004780328011e008e009384248024e0242009380948024e0d3a009380a08024e152a009383088024e0d3e009383948024e012600f784d6803de132200f7854d803de137600f7830d803de0c3200f7807b80fb613a206168069c089401a701930069c01cc01a705b50069c037c01a7012f0069c034c07db003b01f6c01ac07db017d01f6c019407db089900ba4034e0b9600d380398034e0b6a00d384318034e000600d380068034e00c600d380358034e01a603ed80bf80fb6007a03ed806280fb6018e03ed80b980fb6116603ed8427829c200ab0047002ac01cc00ab003b002ac015400a503e5825380f96096203e580ee80f96091e01a881edc165c07b701af026940f66026203d983b780f660ec203d983a780f660e6203d9853580f660e7603d9842d80f660e9603d983ca80f660ebe03d9811980f660ed603d983c681dfa07ab067301eac19d407ab075901eac1dd407ab013101eac1dbc07ab076101eac1d3c07ab063301eac06a407ab029d01eac013407ab061101eac1d2c07ab010901eac1d7c07ab078d01eac1dfc0ed5003581e0800d60572030e8018c00d40063003100a040796003e01e580388019203c301e500f0c0784051502bd815e80f56034a03d5853680f5605a603d581d880f56092e01a881e2c178c078b017501e2c05cc078b016d01e2c2234051503a7803a80e9e0f1203a783cc80e9e0f3603a783c680e9e0efe03a783b580e9e0ebe03a783a580e9e0e7603a7802680e9e056e03a780eb80e9e0f2a03a784e380e9e10b6073681c7c1b04071f038f0132400ce107a0033801980502074b082301d2c2064074b0a1701d2c2a24074b081301d2c259c074b089b040740e8e12fa0a0881cac180c0af1033582e980f62065f05f10197c2574065f0957026940cb6118e032d846480cb60c56032d819e80cb6090a032d81c680be2063709a7018dc266c101d031382e880c4e0c26031381e280c4e1562061c817ac234405eb08d3017ac233c05eb0343017ac0b8405eb0725017ac190c05eb0645017ac193405eb007b017ac264405eb0029017ac0c9c05eb031b017ac0c4c05eb01dd017ac179c05eb0549017ac122405eb03a7017ac123c05eb039500d440bce0c7602f3832580bce0cce02f3817080bce05ba09bc8115c172c045700ad0115c08ac019102f182f180bc6045202f180c7805ca005303350014c0cb40053032f0014c184c005102ed82d980bb605e202ed817a80bca05cf02e70176c0bb4137902eb849c80bae0c0a02eb82b580bae135a02eb85828160205cb08fb0172c16dc05cb06050172c069c05cb09a50172c268c05cb06170172c142c05cb03810172c165405cb05830172c0ddc05cb03a50172c235411f102778263809de098a01dc8123c0bac048f02e504de407560c0601d582e980756048e01d580c680756072a01d5849380f62023b01d3008ec0fac023b0117008ec2a6c023b01a9008ec183c023b05b9008ec0e8c061d011780e98045e07c20117854d8045e13ee060e808ac0694022b054f008ac1264022b054b008ac1084022b01a9008ac186c022b03df008ac2a6c022b09f7030740336100e00cd80d28033609aa00cd82b780336096600cd80d4803360b7200cd81de80336061e00cd81ad8106a00ff0117003f4026e022e009b80668026a01f700fb013b403a6022e00e88016c04740059005b802d804520223005b00884051e01f601d4808fc0474028d0113807d8047a0113011300444043e01f6010e8076c03b414f903cb80768291a0793011d053740f1e14ee008881e1c03ec151503bb8076829ca077300ed053f40ec601da0a8281ccc047414a10391807682a02071f0a4d004440e2e01da0a4881c2c03b414c5037d8076828f206f700ed051740db601da0a3281acc03b4146103538076828d2068b00ed051240d0e01da0a28819dc285401110339807682882066f00ed051640cce01da0a188198c03b41445032b8076828aa061300ed051d40c06143a0088806ec0374101900d783c58035a00eb077b003a4005e0eda0016816ac275c01110135809a81dca0257012b03c9402860e9a00a08098c04c40f05) (ReplayFast.packedGroup 3 0xe1841980386138a00e1811780386045200e1841a803860b2a06ae8069c1aa401a702650069c1dd401a706730069c19d401a707590069c0e9c01a707a50069c1ec401a707bd0069c265401a707c90069c1f4c01a707dd0069c1fb401a701130069c178c01a706b10069c283c01a707f50069c1ffc01a708090069c0e9401a708290069c20b401a7082f0069c20cc01a709c50069c05cc01a702f10069c08bc01a706af0069c16541069005380298034e0296013c8049c0c44012703150049c26f40127030b00ee4002e0016009380708024e00a6009380a5804fa00e702fd0039c29b400e702dd04de4019e0cea006783198019e0c820067855b8019e137a006781658019e05ba02fc8032c16fc00cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe181d3803860f4a00e183d8803860f7a00e184ca803860f9200e183e9803860fba00e183f6803860fea00e183ff80386101200e181d280386105200e1841680386105e) (ReplayFast.packedGroup 0 0xe1835880386141e00e183548038604ca00e183ba803860ce600e1833a803860eb2))))
def a10 : List (Nat × Nat) := [(1,0x70837c1ae0ac03880b0032011), (5,0x60026010005802080f8070029010006402c011), (11,0xbc8229), (20,0x2bf838414209f), (22,0x22304f013c02200f), (24,0x2aa013c03e00f), (25,0x55402780bc01e009), (26,0xf906c030414009904b024410e018), (34,0xaa811e04f01780b603e010007c03200e), (35,0xa00440180080028010407c030010006402200e), (41,0x60026010005802080f0070030010006402c008), (42,0x4c02400b005001c00dc06001f00c804401c008), (45,0x15fc19804c), (46,0x6941e2071), (49,0x6941e20e906482b0144084), (50,0x70835c16e0b4057828813e084), (51,0xd005802b01520a004f8274058010), (57,0xd0058028814009f0488230108010), (58,0xbf022d), (63,0x30787001680a2), (68,0x188844621f), (73,0x14409f04e826c12e084), (77,0x45a2230e0028813201c), (80,0xb7421f), (102,0x4c010007e83d41bc0d806082d01520a504b02100c0040), (105,0x5382020c105601840a004f02300bc05800e), (107,0xc1822f), (110,0xdde261), (112,0x4041820ac037813c05e02c), (116,0x30786cc1680a2), (118,0x32018a0a3), (125,0x6c72aa14ac25c0ae037014009e04101800bc04001f), (135,0x1a6c4aa11e06702780c203e010007c03400e), (136,0x14e06603200dc05e02d814009e00e), (137,0x36381840be04f), (138,0x1c008003e41ee0e106c830417c0b605a0288108040), (139,0xe003f41f20c105e82d81680a2), (142,0x1c007e83e41ee0d806082f41700b40510280110084), (143,0x2bf888c43e084), (149,0xbf622f), (152,0xbce22d), (154,0xba6229), (163,0x36381fc0c205f), (234,0xfa07c03d417c0bb05b82680fa079), (240,0x36381fc0be04f), (242,0x55408f02780bc03e00f8074034011), (277,0x9701ac09e03001780b404c00e), (291,0xaf051027c11e084), (315,0x3fc1be09f), (350,0x100070834019a0c906082d01600910438210090010), (362,0x1888452223), (370,0x7f83781ac0c105f02bc14209f04b823810802e), (371,0xcf051027c11e084), (373,0x1b307f83e01dc0e606f036c17c0bb), (374,0x19c0ae050823c114086), (376,0xa701c40c205e027811805e00e), (377,0x1c00a2047818003c010), (378,0x38417c09f047821c10807e01d00d803c010), (384,0xb5009c04c008403e011), (388,0x8003fc1dc0be050027c11c01e), (393,0x6c81f00c005c82d015a098), (397,0x9903801b2), (405,0x10007083781a00c105f027c11c01e), (406,0xf1070830410a010), (407,0x2000e106d834014009b), (408,0x8003fc1dc0de05f02dc13607e), (409,0x10007083781b60d006082d0130084), (410,0x1f40be05e02ec16409a), (411,0x8003841a00c105f027c11c01e), (412,0x37c19e09f), (413,0xc40223), (417,0x3841be09f), (418,0x3841be0cf), (425,0x3660df067830017e0ae), (428,0x2000ee07083781a00cf05002380c004e), (438,0x8003841bc0d0050026c12e060), (445,0x7703781a00cf04d825c11c04e), (446,0x4001fe0ee06f032c18e0be), (450,0x1a00cd05a02c0140091044821c108010), (453,0x1fa0e106e8364168084), (455,0x5b01680ac036), (456,0x2000e106e034019a0c9050023011204c), (458,0x2000fd07d03d01d80bc), (460,0x2bf828812208a04480d0050022), (465,0x1fc0f807b83bc16c076), (466,0xe80703), (467,0x188845a223), (472,0x2000e106c034019a0c90500234110048), (476,0x3631a1c19804c), (477,0x2ac100070834014007602f015c08c016), (481,0x6c70a701b80bc050027813401c007), (482,0x6c70a701dc0dc05e028013c01c00b), (483,0x188845e223), (484,0x15fc45e223), (485,0x76833018a084), (490,0x15809c04c00b004201f), (492,0x57f116888c168018), (493,0x3fc1c20dc0680304140060), (498,0x1c20dd06c8334168084)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x381328000e0eea000383398000e0cea000383ac8000e074e000383d28000e0f62000383de8000e132a000383e48000e0fa6000383ee8000e0fda0003835b8000e03c2000382f18000e02ea000382ef8000e02e60003806f8000e0d5a000382da8000e0fea000381448000e0c66000382dc8000e035200038001800460516001183fe80046049e001180ac80046111e001182558004602820011842880046014e0011832a8004606860011818a80046094a0011830080046050a0011814380046007a00118008800fa014f05cb0053c04bc1489000383568000e0d52000381328000e0eea000383398000e0cea000383ac8000e074e000383d28000e0f62000383de8000e132a000383e48000e0fa6000383ee8000e0fda000380808000e10f6000380b68000e02ca000383f88000e0282000383528000e000600a780a98029e096200a783518029e091600a7823a8135a00e306730038c19d400e307590038c1dd400e301090038c1e3400e3077f0038c1dac00e3075f0038c1d2c00e3073b0038c1cc400e309910038c1ca400e306a90038c099400e303a70038c1e9400e307b10038c1ef400e309950038c1f2400e307d30038c1f7400e307ed0038c1adc00e301e10038c1ab400e305b50038c178c00e301010038c026c00e300710053c21a4014f06550053c0d0c014f00a7006cc05d401b30173006cc176c01b300d3006cc05b401b30897006cc21ec01b30141006cc1fc401b30843006cc123c01b30305006cc00fc01b30489006cc0a1c01b305fd01424034e0d5a00d383548034e04ca00d383ba8034e0ce600d3833a8034e0eb200d381d38034e0f4a00d383d88034e0f7a00d384ca8034e0f9200d383e98034e0fba00d383f68034e0fea00d381448034e051600d383fe8034e02b200d380a88034e028200d383518034e02d200d3824b8034e0d4a00d3823a8034e094e04d68053c185c014f09a30053c2794014f06090053c1abc014f05b50053c19cc014f06b10053c05f4014f02430053c00fc014f02370053c08e4014f00a70069c082c01a702070069c085c01a708a30069c08041525004183548010604ca004183ba801060ce60041833a801060eb2004181d3801060f4a004183d8801060f7a004184ca801060f92004183e9801060fba004183f6801060226004180208034e01a600d9806c80396010a00e5803e803960c2200e5808480396013600e583c6803960e5a00e583bf8039603ae00e583b5803960e7600e583af81d2a01b30041006cc1aa401b30265006cc1dd401b30673006cc19d401b30759006cc0e9c01b307a5006cc1ec401b307bd006cc265401b307c9006cc1f4c01b307dd006cc1fb401b30113006cc17c401b3002f006cc038401b30607006cc1fd401b30289006cc040401b301e9006cc07ac01b309af006cc090c01b3028f006cc036401cb028b0072c06ac01cb08870072c1acc01cb059b0072c169401cb05910072c1ad401cb06af0072c1adc01cb00df0072c08e401cb02750142403660c0e00d9844980366038600d9835a803660b1e00d982cf803660b3600d9835b803660d5e00d9835980366050a00d9806f8036604b602368069c17c401a706070069c1aa401a702650069c1dd401a706730069c19d401a707590069c0e9c01a707a50069c1ec401a707bd0069c265401a707c90069c1f4c01a707dd0069c1fb401a700810069c07a401a701eb0069c06b401a701b90069c0a2c01a706b30069c070c01a7059b035a401060d5200418132801060eea00418339801060cea004183ac80106074e004183d2801060f62004183de80106132a004183e4801060fa6004183ee801060fda00418089801060be200418017801060b6a00418070801060bc6004180f88010603f60041813e8010601a6004180ba801060bb60041807b801060b72004180408010601ca00418090801060e62004184c8801060e52004180a08010602da004180b48010610a200418145801060d4a0041801e80106008200d982f380366035a00d980a88036601b20129806f804a60b5a01298351804a60d1e01298357804a609d60129823b804a60b4a012980fa810fa024308590090c215c024301310090c1dbc024307610090c1d3c0243073b0090c1d040243074b0090c1cdc0243075f0090c23ac0243076b0090c1e540243077f0090c08cc0f1900f78017803de03f600f78069803de04fa00f780f8803de04ce00f78354803de04ca00f783ba803de0ce600f7833a803de0eb200f781d3803de0f4a00f783d8803de0f7a00f784ca803de0f9200f783e9803de0fba00f783f6803de022600f7807b80486010a0121803e804860c220121804d80486021201218396804860f1a012180eb804860efe0121839d804860ed6012183af81d2a01ef0775007bc19cc01ef0675007bc1d6401ef00e3007bc264401ef0729007bc00bc01ef00e1007bc178c01ef0175007bc16d401ef0607007bc1aa401ef0265007bc0e9c01ef07a5007bc1ec401ef07bd007bc265401ef07c9007bc1f4c01ef07dd007bc1fb401ef06b1007bc039401ef0141007bc05b401ef0851007bc05bc01ef03c5007bc0a2c01ef003d007bc010401ef0157007bc054401ef0885007bc036401ef00df007bc16b401ef0a91007bc185401ef06af007bc07f401ef09a3007bc169401ef08a3007bc182401ef06b3007bc22ac01ef08af013140396005e00e582da803960c0e00e583548039604ca00e583ba803960ce600e5833a803960eb200e581d3803960f4a00e583d8803960f7a00e584ca803960f9200e583e9803960fba00e583f6803960fea00e583ff80396101200e5835880396141e00e584e080396105600e580ac8039602b600e5842180396051600e5801d80396112e00e584488039602d600e5806c8039601be00e580fc803960d1e00e5830a803960d5e00e5840980396134600e582cf803960c1200e58305803960d6a00e581a080396101e00e5845680396115e027a8071c04c401c7076f0071c1d8401c7074f0071c26ec07b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x383e98000e0fba000383f68000e0d6e000380f08000e0d5e0003806f8000e0d5a000380178000e0b6a000382f18000e0202000380ba8000e02e6000382ed8000e0006001183968004600e200118008801ae0516006b83f8801ae1132006b8136801ae02da006b8247801ae0282006b8424801ae1086006b801d801ae00d600a781438029e139a00a781428029e0caa00a782fe8029e068600a7818281222002306a90008c0994002307750008c19cc002306750008c1d64002303a70008c1e94002307b10008c1ef4002309950008c1f24002307d30008c1f74002307ed0008c0784002306ad0008c21ec002301590008c223c002300d30008c0504002303430008c029c0ca9000380178000e0d52) (ReplayFast.packedGroup 2 0x383398000e0cea000383ac8000e0eea000380848000e0f1a000383bf8000e0ed6000383af8000e0e960003839d8000e0e62000384c88000e0e52000380eb8000e0c2e000384d18000e134a000383548000e04ca000381d38000e0f4a000383d88000e0f7a000384ca8000e0f92))))
def a11 : List (Nat × Nat) := [(1,0xe005381fc0f0056028010007d03c81b80c005002780bc058011), (32,0x10106082b00c205002780bc058011), (113,0x2bf88b4446018)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e50061c174c0187061d0061c183c018709f70061c0494018706710061c0c0c018704230061c0fcc0187070f0061c16a40187070b0061c1854018705230061c1754018708e10061c0fbc018705c90061c030c025300bf0094c0304025305c30094c048c025305c50094c0d8c0253012d0094c0b04025302bf0094c0ca4025303270094c1934025307130094c0b9c025305ef0094c068c0253084b0094c1bec025301290178404b61332012d8558804b61346012d830e804b60c2e012d8307804b60b2a012d8291804b613ee012d8338804b606c6012d8181804b60752012d815f804b6137a012d818c804b611b6012d80ee804b6129203228094c283c025301830094c090c025301290096c2ac4025b09a30096c185c025b05950096c1694025b05230096c1c34025b07070096c0d8c025b02650096c16b4025b02bf0096c0b14025b0a690096c26f4025b06ef0096c2644025b05af0096c06d4025b020d0096c1ca4025b01410096c054c02bd01298303804a60ca601298348804a60d3201298181804a6075a012981d4804a60a7e012982ca804a614260129834a804a60c2e0129811b804a60472012984d1804a6041601298103804a6042e01298304804a61526012981008228a024305d50090c1074024303f30090c1a5c024303ef0090c249406cd010982d7804260bc6010980b4804261602010980bd805d201ef01a7007bc16fc01ef05f1007bc0d0c01ef04d1007bc134c01ef05ed007bc0e2c01ef03e5007bc03dc021308e10084c23fc021301b70084c255c064d00f782f8803de034e00f781a1803de09a600f78268803de0b7e00f780d4803de066600f78488803de03ba00f784a380c9a01cb05b50072c0dfc14f100e180c580386006200e1806c8038602ea00e180b68050201b3018b053d4034e11ca00d3824b8034e07ca00d3822c8034e08ba00d382148026a010702dd0041c0b841379007982df801e6064600798193801e611b600798170826f200ef060b003bc182400ef060f003bc183400ef0573003bc15d400ef0975003bc14e400ef062300bc401c607f6007181fa827da00cf03eb0033c12d4063d004d82f8801360ce6004d833a801360eb2004d83ba801360262004d83b7801360ec2004d83a7801360c66004d80f78013603d2004d80e580136039e004d82e0801360d4a004d8040801360c82004d80268019e0e96006783af8019e0ed6006783bf8019e0f1a0067809d8019e02120067830b8019e0c22006783098019e08fe006781c68019e00f2006780418019e0caa006780428019e136e006781698019e137a0067839b8019e05c2006783a08019e05f6006780eb8019e0572072c8026c073c009b00810026c1904009b01cb0026c1a94009b06a90026c0994009b07750026c19cc009b06750026c1d64009b03a70026c1e94009b07b10026c1ef4009b09950026c1f24009b07d30026c1f74009b07ed0026c1fd4009b02890026c070c009b07fd0026c1704009b05ed0026c180c009b06330026c1cec009b004d0033c0adc00cf01d70033c1cdc00cf08e10033c0b4c00cf072d0033c020c00cf00770033c1a8400cf06550033c0c5400cf00850033c185c00cf09a30033c182c00cf00710033c0d2400cf03870033c019c01a704790069c026c01a700a70069c26f401a705af0069c0b7401a7044b0069c0b2401a704570069c17e401a7098d02824029e070e00a7815d82ad2013705d900e04021608fe008581c6801ca00e301cf0038c020400e306410038c072c00e306a50038c1aa400e302650038c1dd400e306730038c19d400e307590038c0e9c00e307a50038c1ec400e307bd0038c265400e307c90038c1f4c00e307dd0038c1fb400e307f50038c0a2400e301c30038c1ff400e305c10038c17b400e306330038c25dc00e309710038c01c4010b047f0042c0b6c010b06170042c115c010b06210042c268c010b013b0042c2584010b09590042c112c010b009b0042c266c010b09a50042c1e34010b09bd0042c183c010b01a90042c1dfc010b031f0042c1dac010b075f0042c1d2c010b073b0042c075c010b072d0042c020c010b00770042c1a84010b06550042c0f7c010b02e10042c27dc010b03fb0192402060ce60081833a802060eb2008183ba80206010a008180408029e0c2200a780848029e013600a783c68029e0e5a00a783bf8029e03ae00a783b58029e0e7600a783af81d2a00e301cb0038c1a9400e305ed0038c19cc00e306750038c1d6400e307750038c18cc00e304550038c117c00e305b10038c236400e300710053c16d4014f00850053c0204014f02d90053c1844014f08e10053c0424014f072d0053c1e34014f01d70053c1dfc014f073b0053c1dac014f075f03a5401c60c660071833a801c6039600718352801c60bda0071822a801c608be0071846c801c6137a007182e0801c60ce6007183ac801c60eea00718098801c60ede007183b0801c60e9e00718320801c600e200a7815b8029e0e8200a783a58029e03ae00a783af8029e0ed600a783bf8029e0f1a00a7809d8029e021200a7830a8029e0c2e00a783088029e0c2600a781c68029e00f200a780418029e0c4a00a7832a8029e0e5a00a7855b8029e11ca03468038c17b400e301cb0038c073c00e306a50038c1cdc00e302d3022a401ae05f6006b8533801ae0882006b8469826f2008309670020c2594008305a10020c165c008305a70508400be0332002f82e2800be0586002f817d800be05f2002f8533800be05a6002f84de800be0352002f8468800be077a03628008c25940023096702874000e0006001180c980046032200118357800460b5206ac8001c0384000706070001c19cc000706b10001c0104000706ad0001c2b2c0007033f0001c16a4000705a10001c165c000705a70001c1844000706170001c1abc000706b50001c1acc000709a30001c037c000706090001c2794000700030008c090c002302370008c08e40023020f0008c082c002302070008c085c002308a30008c08041525) (ReplayFast.packedGroup 4 0xc383ed8030e030e00c385078030e009200c384cc8030e024e00c380918030e024a00c382e98030e134600c3830e8030e0c2a00c3830b8030e0c1a00c383078030e0b5200c382ca8030e0b4a00c380868030e142600c384fb8030e0e1600c3841a8030e0e1e00c383388030e0e0e00c383868030e0f2a00c384e28030e060600c381328030e106600c381d48030e0fd200c385348030e105e00c384c88030e105a00c383948030e105200c381d28030e101200c383ff8030e0fea00c383fb8030e0fda00c383ee8030e0fa600c383e48030e132a00c383de8030e0f6200c383d28030e05aa00c383cd8030e0f1200c383bc8030e0ed600c383af8030e0e9600c3839d8030e056e00c380eb8030e0e6e00c380e78030e0186012f83b3804be012e012f80a0804be0b5e012f8094804be03ba012f83f8804be0356012f8096804be0bde012f819c804be12ba012f837d804be0652012f80c7804be0106012f80f7804be0c9a012f80f8804be00fa002a8096c19c4025b070b0096c238c025b08e10096c0c8c025b00790096c0b9c025b064d0096c1bec025b01a30096c01f4025b00130096c0764025b01eb0096c07cc00bd0129849c804a61292012984dc80c9a018708e30061c2a3c018707110061c0464018706110061c061c01870a0f0061c0124018701270061c175c0187041d0061c268c018706170061c1654018707070061c099401870a690061c2644018707290061c1c84018707190061c26640187))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbf82ea802fe083a00bf81f9802fe0c0e00bf805f80306018200c382e18030e0c2200c380a28030e067600c383d18030e0f5e00c383dd8030e132600c383e38030e0fa2) (ReplayFast.packedGroup 0 0xbf8471802fe11ca00bf8470802fe0bae00bf808c802fe0846))))
def a12 : List (Nat × Nat) := [(1,0x4041820ac02780bc058011), (8,0x1fc0ef072833815c06e), (23,0x74034019a0c906082d01600a90510244108010), (32,0x2020f0072838418202c), (38,0x16005602000fa06102f01600a002c), (51,0x7e83341820a004e826811801c), (53,0x7403401920c405802881400910440210090010), (56,0x1820bf05a02cc14409f), (59,0x1b30d283f41f40ec06e02f016807c), (60,0x6f02f81440a004f8258122084), (64,0x1580610160084038011), (65,0xa204f824411e084), (66,0x1e20cd060828814009f0488230108010), (77,0x72032018a084), (83,0x30415209f048823010e010), (95,0x3480c105c02c014009901f80ec05e027), (105,0xe106c834019a0ca04c823010804c), (108,0xa701c40dc05e027812403e007), (112,0xaa814e06701c40dc05e02d813c09201f), (114,0x3401820af051028012208c), (123,0x8003841a00c105f02d013e084), (132,0xdc05e028013c09a02a00d004401c00b), (144,0x1820be05e82e81700b0056029814009c04401f0080028), (148,0x1ee0d705f02e814009f04e025811401e), (150,0x1fc0e006f02f81440a004c825810007e03881700ae03c00f007403400b)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd82ed802f6129a00bd84c0824c2017708c1005dc0ce4017705bf005dc2374017708df005dc0c8401770463005dc253c017705db005dc26041261007d82df801f604ee007d820080c9200c305cf0030c061c00c306130030c184400c308bb0030c22e400c3083f0030c210400c300f10030c04cc01e9003d8302800f60c06003d82b0800f60b0a003d828a815e2007707a5001dc0a340077011b001dc18340077060f001dc278400770397001dc1eb400770a2703d04004e01be001380c78004e03e2001380fd8004e007a0013801d8004e05e2001380098018610860140802fc07a400bf01eb002fc26bc00bf086d002fc05f400790019808c800660c22001980a2800661332001984728006600fe001983c6800660efa001983b7800660ec2001982e9800660c3a001983078006613ee0019830680066021a001980838006601820019805b80066024e00198092800660bae0019847180066151e001983888006611c2001984d1800660c2e0019830a80066017e00198061800660bde001980e880066035e0019813b800660cc600198332800660e8e00198333800660cba001980c78006604ca0019805080066023e00198044800660ea2001981da800660b2a001983af800661322001983d280066056e0019820e800660842001983b5800660e520019803d800660f620019839b800660b9a001981c68006606ea001983bf800660e4a001983de800660eea0019812b8006600fa001984ca800660032005f801e8017e0f92005f80f88017e00c2005f805e8017e02fa005f83e98017e00be00bb805d804be05e2012f83ee804be038a012f811a804be0fda012f80f4804be110a028a8061c1844018701450061c0cec018707a30061c1ebc018709990061c2394018709f70061c238c018708e10061c185c018706150061c030c025f07b90097c1974025f06e10097c0414025f07bf0097c0c0c025f03230097c0994025f07b10097c2654025f03270097c01e4025f05b30097c0b9c025f08db0097c1e94025f07c90097c2434025f06470097c1b7c025f09bd0097c295c025f079b0097c1f4c025f05eb0097c037c025f01930097c16ac025f08cb0097c2644025f07890097c1f74025f07290097c1de4025f07ed0097c0504025f076b0097c1fd4025f028b0097c1d7c025f07ff0097c1d2c025f00dd0097c0adc025f07370097c004c025f012d0097c181c025f05930097c1634025f08070097c1b9c025f007d0097c0764025f01cf0097c07ac025f01f3002f404b60dc2012d8132804b60c22012d80a2804b60676012d83d1804b60f5e012d83dc804b60f7e012d84ca804b60f92012d83e9804b60fba012d83f6804b60fea012d83ff804b601ba012d82f5804b60516012d830a804b60c8e012d80c9804b612c6012d82dc804b60c2e012d8198804b60b0e012d828b804b60736012d829f804b6065e012d8187804b60dca012d8403804b60bd2012d8155804b600fa012d80ec804b603d2012d80f8800f2018708e50061c2384018706170061c1854018703b50061c16540187041d0061c1084018703750061c1464018703ef0061c1614018705830061c157c0187054900ee402fe023200bf8308802fe028a00bf819d802fe0f4600bf83d7802fe0f7600bf84c9802fe0f8e00bf83e8802fe0fb600bf84cc802fe11ca00bf82e9802fe0c3a00bf8307802fe13ee00bf8306802fe021a00bf8083802fe030e00bf8507802fe018200bf8024802fe016e00bf8093802fe024a00bf82eb802fe11c600bf8547802fe0e2200bf838a802fe11c200bf84d1802fe0c2e00bf830a802fe106a00bf8338802fe0dd200bf8383802fe138a00bf8181802fe076a00bf8132802fe106600bf83f4802fe14d200bf8417802fe132200bf8416802fe0e5200bf8414802fe0e4600bf81d2802fe101200bf83ff802fe0fea00bf83fb802fe0fda00bf83ee802fe0fa600bf83e4802fe132a00bf83de802fe0f6200bf83d2802fe074e00bf83cd802fe017e00c383c48030e064600c381938030e0ef200c381738030e11b600c384868030e0ed600c3837d8030e0e3600c3849c8030e0ebe00c381148030e0fe200c383a58030e0e7600c3815b8030e03ae00c3839b8030e025a00c3820e8030e0a5600c3807b8030e0e1600c380ec8030a025b06170096c1854025b06070096c16a4025b059f0096c1c2c025b012d0097c073c0e1d00bf8308802fe0c3a00bf8307802fe0ba600bf8472802fe13ee00bf8093802fe0dd200bf81da802fe028a00bf8044802fe024a00bf83a3802fe060600bf8306802fe021a00bf8083802fe016e00bf82eb802fe11c200bf8060802fe0f3600bf83c4802fe0ef200bf83b5802fe0ebe00bf83a5802fe056e00bf839b802fe0e7600bf80eb802fe14ae00bf84c8802fe00f600bf8394802fe074e00bf8471802fe151e00bf8388802fe134600bf830b802fe0c2a00bf82f7802fe068600bf819c802fe0e1600bf837d802fe045200bf8061802fe0c0e00bf81c9802fe0b3e00bf8294802fe084600bf805f804be07de012f8387804be039e012f8097804f60e4a013d8041804f600e6013d8194804f6059a013d84ae82432025f018f0097c08a4025f05cb0097c095c025f00df0097c01f4025f00c90097c07dc03d500c3830a8030e0e1600c380c78030e0c2200c380a28030e067600c383d18030e0f5e00c383dd8030e132600c383e38030e0fa200c383ed8030e11c200c3839b8030e10ba00c381328030e0fd200c380c38030e141e00c3841a8030e138a00c384198030e105e00c384168030e105200c381d28030e101200c383ff8030e0fee00c383f98030e100200c383748030e11c600c385478030e0e2200c3830b8030e083a00c382108030e0b9a00c381c68030e06ea00c381c48030e0c9a00c383ba8030e0d3200c3812b8030e00fa00c3800c8030e005600c380f88030e00c200c3805e8030e02fa00c3802f8030e017600c384d78030e046a01e88060c2664018301490060c1e540183061d0060c284c0c1d) (ReplayFast.packedGroup 3 0x14581bb8051611a604da809fc20c4027f026f013c404f60ce2013d80d7816120267050d0099c04bc026704fb0099c27ec026709850099c0d4402670b070099c11241379012582ff80492025f02ef0097c0ba41379012582748049613e2012582ac80496128a012582fe8281a023305fd008cc281c02330949008cc253408c9010d81a68043607f20376807ac23bc01eb0161007ac03d4021b07950086c1d3c021b02330086c1d84021b078d0086c1df40edd010783ec8041e0d0e0107802b8041e0eb2010783e98041e14ae010783e48041e0f4a010784ca8041e0f7a07b08078c19dc01e100f58474803d611c6025e8078c1e1401e306790078c0f240eb100bf81c0802fe07f20378805ac171c0169))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x165811c80596102601658107805960412016584328059603f2016581358059604f20165813d8059610d60165843980596151a01658125805960492015f84e88057e0c22015f83148184a02af019b05324054e0ce2015382c18054e0b12015383008054e12b60a0c80a5c13ec029704f304fd405160b96014582f980516069e014582a38051613ba) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16583fa805960ffe0165806e805961012016585078059613820165841580596100e016580e580596028e016580ab8059603360165840780596047e016580f78059603d6) (ReplayFast.packedGroup 0 0x165814980596052a0165814880596052e0165810c805960c06))))))
def a13 : List (Nat × Nat) := [(9,0x2aa0584120071030817809e02f010007402200e), (12,0x3480a004c80fc07602f), (29,0x188c3660b5), (30,0x2000ff07e83d01e20de05f02f0176071), (47,0x12d09582c00e004802000dc06102f014009e030010007402200e), (48,0x13603980dc012007), (62,0x1fe0c1050027c13408e), (90,0x4a80d402e01600ac04400a), (93,0x1ee0ee067832017c0ab04f823811604e), (94,0x7b832018e086), (95,0x7883b81820b705782a811c02e), (96,0x11a070016803b), (97,0x8d43e20ff06f02f81740b305002640fc04001e00bc03c01a), (120,0x15fc15c02e), (122,0x15fc10a034), (131,0x2bf833814404e), (134,0x77030416e0b0057823810e02e), (140,0xfe07b83b81cc0d006782d811c04e), (146,0x10007f03e41e80f107302e016c0a9), (150,0x3e210007f83781b60c005f02dc1660a004d826412c09004401f809e040018007401c00c), (151,0xcf057828811e084), (153,0x1e20ed075034019e0cd057829c144084), (158,0x8003e81dc0e105f02780fc01e), (159,0x27c0be03f010007f036017007803b), (162,0xff07703a01ce0be05b82c015e084), (165,0xf1076839819a0a2), (169,0x2000fc07b03b81d40be05d02780fc01e), (171,0x17004001c40dc0650308134060029), (175,0x7a83c40ea071), (178,0x6c70bf83901c007f03e81c80e206e02a0134060029)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bd0000c121c000308130000c175c0003057f0000c1964000305510000c10dc000305e30000c07e40003000102314012e0ce2004b83368012e0a76004b832d8012e0cae004b80bd8012e134a004b83058012e0c12004b83288012e018e004b80648012e0bae004b80918012e0b86004b82c18012e0cb2004b84bc8012e076e004b81d58012e0ab2004b84f98012e0c4602a48000c195c000302210000c012c000305f30000c18b400030a8f0000c1c440003064f0000c1944000307590000c1d1c0003011f0000c2644000307290000c1c84000307190000c01ec000305b30000c059c0003016d0000c1184000307250000c136c000300df0000c0034000300cb0000c170c000308d10000c033c000307130000c05540001016782d98059e0bca016783278059e0ca2016783ac8059e0e8e016780448059e0f4a016783d88059e0f7a016784ca8059e0f92016783e98059e00ae016783ec8059e1486016780a88059e08fa016783308059e02ce018380bb8060e042a02128075c19c401d706070075c185c01d709a30075c05ec01d709a50075c188401d706690075c19ac01d70a0f0075c199401d702650075c193c01d706510075c1d6401d707470075c022401d707a50075c1ec401d707bd0075c265401d707c90075c1f4c01d707dd0075c1fb401d707f50075c1ffc01d708090075c0e9401d708290075c20b401d7082f0075c270c01d701050075c2b1401d700eb00c1c060c031709fb00c5c062c031f055f00c7c20c4031f02a900c7c0a8c031f065d00c7c19b4031f03ff00c7c14ec0b05018b83388062e0c0e018b83278062e0ca2018b83ac8062e0e8e018b80448062e0f4a018b83d88062e020a018b82c58062e0b0a018b829d8062e07fe018b83368062e055a07b880c1c24e40307060700c1c25a40307056700c1c162c0307058500c1c0ffc0307040900c1c0164030707b900c1c2c140307060f00c1c0aa403070a9b00c1c074c106100eb8328803ae0c2e00eb84d1803ae02f600eb8338803ae158a00eb8303803ae134a00eb8334803ae0cd600eb8507803ae0cca00eb8132803ae0c9e00eb83ac803ae0e8e00eb8044803ae0f4a00eb83d8803ae0f7a00eb84ca803ae0f9200eb83e9803ae0fba00eb83f6803ae0fea00eb83ff803ae101200eb81d2803ae105200eb8416803ae105e00eb84e1803ae01ba00eb80d7803ae12ba00eb84ad803ae100e00eb8158803ae055600eb8153803ae0cba00eb8336803ae106200eb81ff803ae03a600eb82c4803ae0c3e00eb829d803ae0a7e00eb8306803ae0c1e00eb84fd803ae0cb200eb80758060e13ee018381b582aca02ff05d900d8405f609ca017d8236805f60f9e017d827d805f6084e017d8220805f61196017d84de805f60892017d846b8116a02f7060900bdc182c02f70aa700bdc0d0402f7065500bdc02340ca501758215805d6085e017580ee805d6089e09bc80b6c0b7c02db02e304de405ae067a016b80cf805ae0c26016b801d818720117024f0045c06cc04c1008782e08021e151a008780458021a02cb064f00b2c194402cb075900b2c1d1c02cb008900b2c1e9402cb07b100b2c1ef402cb099500b2c040c02cb021900b2c0a5c02cb029300b2c05a402cb07c500b2c0a5402cb029100b2c180c02cb060500b2c199402cb026500b2c1f2402cb07d300b2c1f7402cb07ed00b2c1fd402cb07ff00b2c202402cb081100b2c037402cb028900b2c19ac02cb0a0f00b2c270402cb082b00b2c18b402cb023f00b2c299402cb023900b2c05ac02cb05f500b2c083c02cb020900b2c19b402cb016500b6c259402db096700b6c05b402eb081700bac206c02eb082700bac208402eb026b00bac05d402f7080700bdc072c02f7014700bdc09e402f701eb00bdc07bc02f7086b00bdc21cc02f7086500bdc092402f7024b0546405d60c06017582f0805d60be201758240805d60b460175824a805d60ab6017582a9805d60bfa017581d7805d6140e0175849c805d612920175852e805d60ffa0175826c805d6038e0175848a806da02cb021900b2c0a5c02cb029300b2c05a402cb05e100b2c1fd402cb07ff00b2c202402cb0a0f00b2c270402cb082b00b2c209402cb016500bac203c02eb048100bac168c02eb049500bac204c02eb055b00bac207c02eb081700bac260402eb044300bac17640361016d8336805b60c06016d8302805b60cca016d8132805b60c9e016d8328805b60eb2016d83a3805b60112016d83d2805b60f62016d83de805b6132a016d83e4805b60fa6016d83ee805b60fda016d83fa805b60ffe016d8404805b61022016d8335805b6141e016d84e0805b61056016d84b2805b612ce016d840b805b61036016d8413805b61042016d8135805b604f6016d80e3805b60396016d8145805b60cce016d82f3805b60b46016d824a805b60ab6016d82a9805b60bfa016d81d78281a02d7021900b5c0a5c02d7029300b5c08fc02d7020f00b5c19b402d7020900b5c17d402d7023900b5c299402d7064f00b5c194402d7075900b5c1d1c02d7008900b5c1e9402d707b100b5c1ef402d7099500b5c040c02d7016900b5c1f1402d7029500b5c180c02d7066500b5c099402d707c900b5c1f4c02d707dd00b5c1fb402d707f500b5c1ffc02d7080900b5c204402d7066b00b5c283c02d709c100b5c20ac02d7062d00b5c057c02d7016b00b6c259402db096700b6c25cc02db081700b6c206c02db082700b6c208402db026b00b6c09ec02db05ed00b6c071c02db01cb00b6c0a2c02db066700b6c179c02db048100b6c168c02db049500b6c267c02db043d00b6c136402db05db00b6c233402db03450497405ae02be016b810c805ae052e016b8149805ae02d2016b8301805ae0bc2016b83fa805ae0ffe016b8404805ae141e016b84e0805ae1056016b8412805ae02ca016b8407805ae054a016b8240805ae0b46016b824a805ae1026016b8491805ae0aaa016b840f805ae102e016b84c0805ae0886016b82ec806c202d3019700b4c0844047d) (ReplayFast.packedGroup 4 0x66d0000c199c000301a50000c15ac000305670000c2954000304d50000c27ec000305e50000c1114000304990000c17cc0003053b0000c197c0003009b0000c06a40003072d0000c0004003b0655000ec0d24003b0505000ec086c003b00d5000ec1384003b03bf000ec0884003b001d0025c16d4009704710025c0e1c009707d90025c059c0097041d0025c106c009701510025c15fc009709170025c0bfc009702bb0025c0d5400970933026d400760cae001d8327800760ca2001d83ac800760e8e001d8044800760f4a001d83d8800760f7a001d84ca800760f92001d814c800760c5a001d808f800761322001d803d800760e52001d8392800760042001d8006800760096001d806880076007e001d82d880076003a00c9822b81f3a0003062d0000c185c000309a30000c2694000304990000c06a4000305bd0000c1d1c0003014f0000c1d440003073b0000c075c0003072d0000c11140003065f0000c19440003017b0000c27ec0003053b0000c17cc000305e50000c1974000301a50000c18040003060b0000c1824000306690000c1994000302650000c193c000307590000c0224000307a50000c1ec4000307bd0000c2654000307c90000c1f4c000307dd0000c1fb4000307f50000c1ffc000308090000c19ac00030a0f0000c27040003082b0000c2ac4000303e70000c194c0003031f0000c023c0003036f0000c0b5c000302cf0000c0b440003080f0000c107c00030a410000c106c0003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ed0000c17ac0003028b0000c24e4000306070000c185c0003014f0000c1d440003073b0000c075c000309a30000c05ec000309a50000c182c000306690000c1fd4000307ff0000c2024000300570000c19ac00030a0f0000c27040003082b0000c18b4000306030000c0aa4000302970000c0a8c000302a70000c087c0003065d0000c19c40003) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6010000c195c000306650000c09940003064f0000c1944000307590000c1d1c000300890000c1e94000307b10000c1ef4000309950000c1f24000307d30000c1f740003) (ReplayFast.packedGroup 0 0x309550000c256c000309630000c257c0003))))))
def a14 : List (Nat × Nat) := [(0,0xfb078036c15c09e04081f405401e), (67,0x30015006802100f0070030010), (69,0x17807c02000fe079034015c070019), (117,0x3c01b60af04f02040fc01e), (178,0x5fc13c07f03e81c40dc05002680c005201e), (180,0x17004001c40dc06c0268124060029), (181,0xc461a40708284122084), (182,0xcf051024411e084), (186,0x19e0cb064831c144084), (189,0xd2839413c01e), (190,0x9301e20e5067832418c0a20478210098048), (191,0x72033018a084)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x890059c1e94016707b10059c1ef4016709950059c1f24016707d30059c1f74016707ed0059c17ac0167028b0059c015c0167062d0059c2a3c016707110059c1c540167011f0059c2644016707290059c1c8c016704f70059c1404016708210059c1984016702210059c22d4016700b30064c05040193071b0064c025c0193031d0064c0f5c019300990064c175c0193044f0064c1f64019301590064c00dc019301850064c03140193018100bb402b60cd600ad8507802b60cca00ad8132802b60c9e00ad8328802b60eb200ad83a3802b6011200ad83d2802b60f6200ad83de802b6132a00ad83e4802b60fa600ad83ee802b60fda00ad83fa802b60ffe00ad8404802b6074a00ad8414802b6105a00ad8417802b6138600ad8418802b607c600ad8303802b60c2e00ad84d1802b6134a00ad8305802b60cd200ad8316802b6053e00ad8150802b6053600ad8333802b60cba00ad8336802b6095200ad80d2802b603a600ad82ba802b60c3e00ad81b8802b606e600ad8307802b6083600ad820f802b6079a00ad81e0802b6035200ad82de80c7a015705d30055c19ac01570a0f0055c1994015702650055c193c015706510055c1d64015707470055c0224015707a50055c1ec4015707bd0055c2654015707c90055c1f4c015707dd0055c1fb4015707f50055c1ffc015708090055c0e94015708290055c20b40157082f0055c270c0157004b0055c20c4015705c70055c0004015706570055c17ac015706070055c185c015709a30055c05ec015709a50055c182c015706690055c015c0157062d0055c2a3c015707110055c1c540157011f0055c2644015707290055c1c8c0157007b0055c27040157082b0055c1954015703490055c0354015700ad0055c02ac0193021b0064c05040193071b0064c17cc019302230064c02740193031d0064c27ec019304510064c0264019306710064c0a7c019302a10064c0a6c019306670064c19740193066d0064c12a4019301a50064c0f84019303bf0064c1294019305750064c106c019303d70064c17bc019303450064c13d4019303870064c175c019307d90064c1984019307250064c064c019300370064c0f0c019301810062402660ba6009982f5802660c9e00998328802660eb2009983a3802660112009983d2802660f6200998082802661566009983dc8026605620099833380266035e0099825481292009705c70025c0004009706070025c185c009709a30025c05ec009709a50025c182c009706090025c1884009706690025c18b4009706510025c180c009702a90025c0a5c009702a30025c0a9c0097021f0025c1974009706710025c19b4009706670025c0694009701af0025c2a1c009706590025c00740097065b0025c0fdc009705870025c0454009704d50025c12ac009709570025c06a4009703d30025c0f5c009703c10025c27d4009703dd0025c1074009703490025c0d74009705530025c188c0549001d832b800760cca001d8132800760c9e001d8328800760eb2001d83a3800760112001d83d2800760f62001d83de80076132a001d83e4800760fa6001d83ee800760fda001d82f5800760516001d830b800761346001d80bd800760c42001d8334800760fea001d83ff800761012001d831680076151e001d8388800760e2a001d808f800761322001d8394800760e46001d833580076141e001d84e0800761056001d8057800760152001d805880076016e001d8513800760282001d838d800760caa001d818d800760132001d8558800761026001d8329800761032001d80fc8007601b6001d8413800760be6001d8104800760446001d812c8007602ba001d8410800760406001d822880076040a001d812280076018a001d811d800760b66001d801b800760bca001d833180076157e04668000c195c000306070000c185c000309a30000c2694000306690000c19ac00030a0f0000c1994000302650000c193c000306510000c1d64000307470000c0224000307a50000c1ec4000307bd0000c2654000307c90000c1f4c000307dd0000c1fb4000307f50000c1ffc000308090000c0e94000308290000c20b40003082f0000c270c0003062d0000c2a3c000307110000c1c540003011f0000c2644000307290000c1c8c000309630000c256c000309550000c0004003b001d0025c20c4009702a90025c0a5c009702a30025c0a9c0097065d0025c19c40097066d0025c199c009701a50025c15ac009704d50025c196c009704990025c02bc009700a90025c06a40097071b0025c1954009705bd0025c0b3c009703e7018f4007602f6001d8305800760c12001d83328007604ca001d8327800760ca2001d83ac800760e8e001d8044800760f4a001d83d8800760f7a001d84ca800760f92001d83e9800760fba001d83f6800760fea001d83ff800761012001d833580076141e001d84e0800761056001d82b1800760aca001d84fd800760cb6001d82f9800760152001d8058800760caa001d80fc800761562001d8409800760ca6001d80478203a000309550000c256c000309630000c195c000306070000c1d1c000306170000c053c000307510000c1cec000301d70000c268c000309a50000c19a40003066b0000c283c000306650000c09940003064f0000c1944000307590000c0224000307a50000c1ec4000307bd0000c2654000307c90000c1f4c000307dd0000c1fb4000307f50000c1ffc000308090000c0e94000308290000c20b40003082f0000c270c0003062d0000c047c000309910000c01ec000307290000c0004003b0831000ec157c003b0565000ec19c4003b065b000ec089c003b029f000ec0a84003b029b000ec049c003b0667000ec1974003b066d000ec0694003b01d3000ec2954003b04d5000ec187c003b05e5000ec1114003b0499000ec183c003b065f000ec06a4003b072d000ec27dc003b05bd000ec0fac003b0a41000ec0c7c003b05cd000ec16c4003b02f7000ec1c94003b0021000ec0034003b00c7000ec0344007d) (ReplayFast.packedGroup 3 0xab8507802ae0cca00ab8132802ae0c9e00ab8328802ae0eb200ab83a3802ae011200ab83d2802ae0f6200ab83de802ae132a00ab83e4802ae0fa600ab83ee802ae0fda00ab83fa802ae0ffe00ab8404802ae074a00ab8414802ae105a00ab8417802ae138600ab8025802ae106200ab82e3802ae000200ab8303802ae0c2e00ab84d1802ae02f600ab8305802ae0c1200ab8334802ae138200ab8415802ae015600b38558802ce07c600b38329802ce011e00b38407802ce102600b3840c802ce104e00b38056802ce0ce200b38059803260aea00c984a98032612ae00988059c195c016700db0059c0f8c016705d30059c171c016706650059c09940167064f0059c1944016707590059c1d1c0167))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ed001bc17ac006f028b001bc0574006f0657001bc19a4006f0223001bc17cc006f0617001bc268c006f017b001bc2694006f0057001bc18b4006f0abf001bc1f64006f00370059c0314016701810059c0814016702030059c2224016702f10059c05cc016706670059c1794016701930059c06bc016704a90059c134c0167019f031f402ae0cd6) (ReplayFast.packedGroup 1 0x6f0665001bc0994006f064f001bc1944006f0759001bc1d1c006f0089001bc1e94006f07b1001bc1ef4006f0995001bc1f24006f07d3001bc1f74006f))))
def a15 : List (Nat × Nat) := [(0,0x3ec1e00db057027810201e), (14,0x3fc1e00de06d82b813c06c01d80dc05601e), (27,0x4001fe0fd07803bc1b60ae04f01a00ce03e018009803c007), (37,0x78036c15c09e04081f405601e), (76,0x7f83f41f40db06502ec15409e04d02040e201e), (85,0x78036c1760ae04f020405601e), (86,0x1f40f006d82ec15a09e04081fc0f801e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x580e98001615360005801d80016034a0005830780016046200058302800160932000581e08001608420005820d800160bae000584f680016012e0005820680016079e000580028006e0a42001b82938006e0a56001b82ba8006e0aaa001b852e8006e095201dc8002c181c000b06050002c0a6c000b02310002c0a5c000b02a10002c1974000b06110002c19ac000b0a0f0002c1994000b02650002c193c000b06510002c1d64000b07470002c0224000b07a50002c1ec4000b07bd0002c2654000b07c90002c1f4c000b07dd0002c1fb4000b07f50002c1ffc000b08090002c0e94000b08290002c20b4000b082f0002c270c000b08310002c19b4000b01d30002c2a6c000b008d0002c18b4000b003b0002c0694000b03c10002c1084000b041b0002c025c000b06590002c183c000b09ed0002c195c000b05cd0002c175c000b04990002c16e4000b05f10002c015c000b0a8f0002c1c44000b07150002c047c000b09910002c1ca4000b07230002c01ec000b09c10002c20ac000b06170002c268c000b060b0002c05ec000b0005000dc2ac400370387000dc0d740037035b000dc195400370725000dc15540037030f000dc024400370021000dc17f4003705b7000dc254400370813000dc281c003701dd000dc23dc00370819000dc25a4003704a9000dc00dc003708c1000dc209c00370821000dc1354003700cb000dc1c6c00370345000dc0604003707d9000dc05bc04790005830b800161346000580bd800160c1600058150800160cba00058316800160c9e00058328800160eb2000583a380016011200058308800160cd600058507800160cca00058132800160f4a000583d8800160f7a000584ca800160f92000583e9800160fba000583f6800160fea000583ff800161012000581d28001610520005841680016105e000584e180016052e00058418800160536000583368001603a60005854d800160076000580d2800160c0e0005804680016078200058210800160c1e00058302800160bae000584f68001604620005820d80016012e0005820680016079e0005832c800160cae000582e68001601d2000583c6800160efa000583b7800160ec2000583a880016056e00058470800160e6e0005824c800160b7200058547800160e220005808f80016132200058394800160e420005838c8001600f6000583298001606920005804a80016015a000581b8800160706000580ee800160aea0005839280016095e00058010800160cc20005806280016033a0005800d8001601a20005801f800160b5a00058002802be061e00af818381c4a012f0651004bc193c012f0759004bc1d1c012f0089004bc00ec012f060f004bc27b4012f0657004bc1734012f05d7004bc03a4012f078d004bc1df4012f076f004bc1d84012f0751004bc0adc012f08e1004bc1cdc012f066d004bc0f04012f0499004bc16e4012f062d004bc0694012f066b004bc283c012f0665004bc0994012f07a5004bc1ec4012f07bd004bc2654012f07c9004bc1f4c012f07dd004bc1fb4012f07f5004bc1ffc012f0809004bc0e94012f0829004bc20b4012f082f004bc270c012f0831004bc047c012f0991004bc01ec012f0729004bc26b4012f039f004bc0e84012f065b004bc0c3c012f0555004bc155c012f05ad004bc149c012f0361004bc25ac012f0617004bc194c012f09a3004bc182c012f0349004bc0dc4012f0383004bc1c94012f0021004bc02c4012f04af004bc1984012f019d004bc006c012f003f004bc0344012f00c7004bc0314012f00af004bc025c028100b182fa802c60be200b1826a802c6099e00b182ba802c6087600b18300802c612b600b18276802c612d20a0a8046c1974011b062d0046c193c011b06510046c1d64011b07470046c0224011b06110046c19ac011b0a0f0046c1994011b02650046c1e94011b07b10046c1ef4011b09950046c1f24011b07d30046c1f74011b07ed0046c1fd4011b07ff0046c2024011b03a50046c20a4011b082d0046c20bc011b09c30046c20c4011b066d0046c074c011b0a9b0046c00ec011b01a50046c0fa4011b03eb0046c045c011b06550046c06a4011b04990046c02ac011b06530046c02c4011b06170046c268c011b06090046c02340c1500b181db802c60c2200b180e9802c6153600b18307802c60be200b18058802ce0a8600b381d0802ce03ba00b3820e802ce095200b382958133a016305f10058c1554016305570058c14940163056f0267402ae0c2200ab808b802ae076e00ab80e9802ae153600ab8307802ae0b8a00ab8055802c60c1600b184d1802c60c2e00b181c4802c609d200b1820e802c6073a03648055c1714015703eb0055c06a4015705b90055c1844015701170055c0edc015703e10055c074c01570a9b0055c183c015700ab0058c15540163035f0058c0d5c0163035d0058c0c3c0163039f0090402ae0c2200ab808b802ae076e00ab80e9802ae153600ab8307802ae074200ab808e802ae06b6041c8054c13840153054102aa4012e12d2004b82fb8012e0a2204ee801bc0004006f0657001bc181c006f0617001bc268c006f017b001bc182c006f0609001bc19a4006f066b001bc283c006f0665001bc0994006f064f001bc1944006f0759001bc1d1c006f0089001bc1e94006f07b1001bc1ef4006f0995001bc1f24006f07d3001bc1f74006f07ed001bc1fd4006f07ff001bc2024006f03a5001bc20a4006f082d001bc20bc006f09c3001bc18b4006f0a8f001bc1c44006f0715001bc047c006f0991001bc1ca4006f0723001bc2704006f082b001bc171c006f004b001bc20c4006f00ab001bc196c006f00af001bc02a4006f00b1001bc02dc006f0141001bc1c6c006f0655001bc2ac4006f0653001bc036c006f008f001bc025c006f080f001bc204c006f0819001bc07e4006f0827001bc0824006f0821001bc13dc006f0451001bc13bc006f00370059c19c40167029f0059c0a84016706670059c1974016704a90059c0fa40ae9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3cd004bc17f4012f0949004bc0c7c012f0a07004bc114c012f09690281402560b7a009583088025603a60095854d802560c1e009585208025608360095820f8025613ee009581df80256079e009581e6802560692009582ba8025606e6031e800dc14ac0037051f000dc29040037041f000dc15d4003703cf04fb400160c0e000581508001605360005814b80016011a0005832e800160c5a00058327800160ca2000583ac800160e8e00058044800160c220005833580016141e000583328001604ca000583d2800160f62000583de80016132a000583e4800160fa6000583ee800160fda000583fa800160ffe0005840480016074a0005841480016105a0005841780016138600058418800160cda) (ReplayFast.packedGroup 2 0x25e0c2e009784d18025e0c160097804a8025e0b7a009783088025e03a60097854d8025e0c1e009784fb8025e012e00ad82ba802b607a200ad81e7802b6063e00ad8210802b606de00ad81b480d22012f09f7004bc185c012f09a3004bc182c012f05bd004bc17e4012f0371004bc0d24012f03bf004bc0d74012f0421004bc1554012f))))
def a16 : List (Nat × Nat) := [(2,0x38413c09904081fc0e201e), (13,0x2000fd07883701a20c105e02d01660a205001f00e2040), (27,0x3c01b60ae04f020405601e), (37,0x1fc0fa07803b01d60ce06502b815406e), (70,0x10007082f413c07c03c01c408001e), (74,0x8003f41f20e406e03041780b405802941440a004e82100f8040), (75,0x10007f03f41f20f0072037c1b80d806883041780b605a028814009d04201f00f0040), (84,0x8003e41ce0d805c02dc152078), (85,0x4001fa0f906c030417a0b405602a41440a004201f00f0040)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8f81328023e0f4a008f83d88023e0f7a008f84ca8023e0f92008f83e98023e0fba008f83f68023e0fea008f83ff8023e1012008f81d28023e1052008f84168023e105e008f84e18023e1062008f80e98023e1536008f801d8023e000a008f80d48023e0036008f82468023e03ba008f832e8023e034a008f80008023e0a560a54800dc19ac00370a0f000dc199400370265000dc193c00370651000dc1d6400370747000dc0224003707a5000dc1ec4003707bd000dc2654003707c9000dc1f4c003707dd000dc1fb4003707f5000dc1ffc00370809000dc0e9400370829000dc20b40037082f000dc270c00370831000dc12cc003705bd000dc02340037065d000dc18b400370611000dc19b4003701d3000dc2a6c0037003b000dc06940037060f000dc17c400370057000dc27040037082b000dc20940037011f000dc26440037007b000dc1ca4003704d5000dc133c003705ef000dc0d14003705e5000dc1f640037001b0047c185c011f09a30047c1824011f060b0047c05ec011f00950047c1734011f00970047c26b4011f03b70047c1084011f05d70047c27b4011f03a10047c195c011f05550047c0d74011f06530047c0d24011f008f004ec0dc4013b036f004ec0e0c013b080f004ec15d4013b031f004ec1c94013b0813004ec1804013b095b004ec16ec013b090b004ec00b4013b081f004ec282c013b05af004ec25a4013b0141004ec205c013b009d0056c056c015b00c50056c060402e5) (ReplayFast.packedGroup 3 0x78d0006c1df4001b076f0006c1d84001b07510006c1cec001b01d70006c1cb4001b008d0006c1974001b01a50006c183c001b0a8f0006c1c44001b07150006c047c001b09910006c1ca4001b07230006c01ec001b05d70006c27b4001b06570006c023c001b05750006c15dc001b05210006c25bc001b06170006c00dc001b09a30006c182c001b03710006c1954001b03490006c0e1c001b07250006c0084001b01a10006c0034002b00c7000ac0344002b003f000ac16c4002b0015004bc0c7c012f0317038d4023e0536008f83368023e0c0e008f83028023e0542008f81188023e052e008f83168023e0c9e008f83288023e0eb2008f83a38023e0112008f83088023e0cd6008f85078023e0cca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6650006c0994001b07a50006c1ec4001b07bd0006c2654001b07c90006c1f4c001b07dd0006c1fb4001b07f50006c1ffc001b08090006c0e94001b08290006c20b4001b082f0006c270c001b08310006c074c001b0a9b0006c00ec001b00050006c06a4001b001b0006c1234001b01dd0006c1254001b065f0006c12cc001b05bd0006c03a4001b) (ReplayFast.packedGroup 1 0x1b06070006c1814001b02a10006c08c4001b02970006c18b4001b064f0006c1944001b07590006c1d1c001b00890006c1844001b066b0006c283c001b))))
def a17 : List (Nat × Nat) := [(6,0x3e41c20bf058827810207f03c01c406001e), (13,0x8003f81c20d804f02740f807803881b808001e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1442 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1442 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1442 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1442 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1442 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1442 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1442 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1442 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1442 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1442 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1442 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1442 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1442 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1442 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1442 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1442 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1442 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1442 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1442 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1442 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1442 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1442 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1442 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1442 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1442 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1442 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1442 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1442 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1442 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1442 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1442 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1442 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1442 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1442 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1442 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1442 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1442 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1442 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1442 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1442 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1442 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1442 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1442 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1442 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1442 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1442 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1442 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1442 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1442 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1442 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1442 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 7, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1442 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3271) : outRef i%2≠0 → outRef i/2<1442 ∧ newAt (outRef i/2)=i := by
  by_cases he0_26 : i<1664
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
    · by_cases he13_19 : i<1216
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
      · by_cases he19_22 : i<1408
        · by_cases he19_20 : i<1280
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
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases he26_39 : i<2496
    · by_cases he26_32 : i<2048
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
      · by_cases he32_35 : i<2240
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
    · by_cases he39_45 : i<2880
      · by_cases he39_42 : i<2688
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
      · by_cases he45_48 : i<3072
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3271 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3271 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3271 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3271 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3271 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3271 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3271 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3271 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3271 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3271 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3271 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3271 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3271 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3271 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3271 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3271 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3271 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3271 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3271 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3271 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3271 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3271 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 34, newAt (1408+i.val)<3271 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1442) : newAt i<3271 → wantedMask (newAt i)=get4 s18 i := by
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
        · have h := newPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
